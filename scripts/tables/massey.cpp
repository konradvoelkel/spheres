// Products and threefold Massey products in the C-motivic Ext at 2, from a resolution that `cmot` has stored.
//   g++ -O3 -march=native -std=c++20 -pthread -o massey scripts/tables/massey.cpp && ./massey C.bin TOP THREADS
// `scripts/stems/massey.py` runs it. A class x is written "s t w n e1 ... en": filtration, degree, weight and the generators e of its cocycle
// (numbered in their filtration; its value on e is tau^(weight(e) - w)). One command a line, one answer a line:
//   P x y     x y, as the generators of the degree of x y on which the cocycle is not zero. y is lifted to a chain map.
//   M a b c   "ab" or "bc" if that product is not zero, else "ok" and a cocycle of <a, b, c>.
// With b~, c~ the chain maps that lift b and c, u and v cochains with d u = a b~ and d v = b c~, and H with d H + H d = b~ c~ and augmentation v in the
// lowest filtration, the cocycle is a H + u c~. The signs do not matter at 2. Each system is solved by elimination in order of weight; a solution that
// would need a negative power of tau stops the program.
#include <memory>
#include <mutex>

#include "cmot_resolution.hpp"

struct Class { int s = 0, t = 0, weight = 0; vector<char> on; }; // on[e]: the cocycle on the generator e of C_s

Complex C;
int threads;

vector<Vector> differential_of(int s) { // the differentials of the generators of C_s as vectors in C_(s-1)
  vector<Vector> out;
  for (auto& g : C[s]) {
    out.emplace_back();
    for (auto& [j, terms] : g.d) for (auto k : terms) out.back().push_back({j, g.t - C[s - 1][j].t, k});
  }
  return out;
}

// d: C_s -> C_(s-1) in degree t, eliminated once: the rows hold the image and, after it, the preimage
struct Elimination {
  Layout from, to; int a, all; vector<vector<u64>> pivot; vector<int> weight_at;
  Elimination(int s, int t) : from(C, s, t), to(C, s - 1, t), a((to.dim + 63) / 64), all(a + (from.dim + 63) / 64), pivot(to.dim), weight_at(from.dim) {
    vector<std::array<int, 4>> order; // weight, position, generator, operation
    for (size_t g = 0; g < from.start.size(); g++)
      for (int k = 0; k < size(t - C[s][g].t); k++) order.push_back({C[s][g].weight + op_weight[t - C[s][g].t][k], from.start[g] + k, int(g), k});
    std::sort(order.begin(), order.end());
    auto d = differential_of(s);
    vector<u64> v;
    for (auto [w, place, g, k] : order) {
      weight_at[place] = w; v.assign(all, 0);
      act(t - C[s][g].t, k, d[g], to, v.data());
      v[a + (place >> 6)] |= u64(1) << (place & 63);
      int h = reduce(v.data()); if (h >= 0) pivot[h] = v;
    }
  }
  int reduce(u64* v) const {
    int h; while ((h = high(v, a)) >= 0 && !pivot[h].empty()) { const u64* p = pivot[h].data(); for (int i = 0; i < all; i++) v[i] ^= p[i]; }
    return h;
  }
};

const Elimination& elimination(int s, int t) {
  static std::mutex lock;
  static std::unordered_map<int, std::pair<std::unique_ptr<std::once_flag>, std::unique_ptr<Elimination>>> cache;
  std::once_flag* once; std::unique_ptr<Elimination>* e;
  {
    std::lock_guard<std::mutex> hold(lock);
    auto& entry = cache[s * 4096 + t];
    if (!entry.first) entry.first = std::make_unique<std::once_flag>();
    once = entry.first.get(); e = &entry.second;
  }
  std::call_once(*once, [&] { *e = std::make_unique<Elimination>(s, t); });
  return **e;
}

// y in C_s of degree t and weight `weight` with d y = z; z is in the layout of C_(s-1)
Vector solve(int s, int t, int weight, vector<u64>& z) {
  Vector y;
  if (high(z.data(), int(z.size())) < 0) return y;
  const Elimination& e = elimination(s, t);
  z.resize(e.all);
  if (e.reduce(z.data()) >= 0) fail("there is no solution of d y = z", s, t);
  for (size_t g = 0; g < e.from.start.size(); g++)
    for (int k = 0; k < size(t - C[s][g].t); k++) {
      int p = e.from.start[g] + k;
      if (z[e.a + (p >> 6)] >> (p & 63) & 1) {
        if (e.weight_at[p] > weight) fail("a solution needs a negative power of tau", s, t);
        y.push_back({int(g), t - C[s][g].t, k});
      }
    }
  return y;
}

using Wanted = vector<vector<char>>; // by filtration and generator

Wanted nothing() { Wanted w(C.size()); for (size_t s = 0; s < C.size(); s++) w[s].resize(C[s].size()); return w; }

// with every generator its differential, down to the filtration `low`
void close(Wanted& need, int low, int degree) {
  for (int s = int(C.size()) - 1; s > low; s--)
    for (size_t e = 0; e < need[s].size(); e++)
      if (need[s][e]) for (auto& b : C[s][e].d) if (C[s - 1][b.first].t >= degree) need[s - 1][b.first] = 1;
}

template <class Job> void parallel(size_t n, const Job& job) {
  std::atomic<size_t> next = 0; vector<std::thread> pool;
  for (int i = 0; i < threads && size_t(i) < n; i++) pool.emplace_back([&] { for (size_t k; (k = next++) < n;) job(k); });
  for (auto& p : pool) p.join();
}

using Map = vector<std::unordered_map<int, Vector>>; // by filtration of the source: generator -> value

const Vector* value(const Map& f, int s, int e) { auto it = f[s].find(e); return it == f[s].end() ? nullptr : &it->second; }

// add f(z), f a module map that lowers the degree by `degree`; z in C_s
void apply(const Map& f, int s, const Vector& z, const Layout& to, u64* out) {
  for (auto [g, d, k] : z) if (const Vector* v = value(f, s, g)) act(d, k, *v, to, out);
}

// the chain map C_s -> C_(s - x.s) that lifts x, on the wanted generators (closed under d)
Map lift(const Class& x, Wanted need) {
  Map f(C.size());
  close(need, x.s, x.t);
  for (size_t e = 0; e < C[x.s].size(); e++) if (x.on[e] && need[x.s][e]) f[x.s][int(e)] = {{0, 0, 0}};
  for (int s0 = x.s + 1; s0 < int(C.size()); s0++) {
    vector<int> work;
    for (size_t e = 0; e < C[s0].size(); e++) if (need[s0][e] && C[s0][e].t >= x.t) work.push_back(int(e));
    if (work.empty()) continue;
    int s = s0 - x.s; auto d = differential_of(s0);
    vector<Vector> out(work.size());
    parallel(work.size(), [&](size_t n) {
      int e = work[n], t = C[s0][e].t - x.t;
      Layout to(C, s - 1, t); vector<u64> z((to.dim + 63) / 64);
      apply(f, s0 - 1, d[e], to, z.data());
      out[n] = solve(s, t, C[s0][e].weight - x.weight, z);
    });
    for (size_t n = 0; n < work.size(); n++) if (!out[n].empty()) f[s0][work[n]] = std::move(out[n]);
  }
  return f;
}

// is x(z) not zero, x a cocycle and z in C_(x.s) of degree x.t
bool evaluate(const vector<char>& on, const Vector& z) {
  bool v = false;
  for (auto [g, d, k] : z) if (d == 0) v ^= bool(on[g]);
  return v;
}

vector<int> generators_in(int s, int t, int weight) { // those on which a cocycle of this degree and weight can be nonzero
  vector<int> out;
  for (size_t e = 0; e < C[s].size(); e++) if (C[s][e].t == t && C[s][e].weight >= weight) out.push_back(int(e));
  return out;
}

Wanted only(int s, const vector<int>& es) { Wanted w = nothing(); for (int e : es) w[s][e] = 1; return w; }

vector<int> product(const Class& x, const Class& y) {
  int s = x.s + y.s, t = x.t + y.t;
  auto es = generators_in(s, t, x.weight + y.weight);
  Map f = lift(y, only(s, es));
  vector<int> out;
  for (int e : es) if (const Vector* v = value(f, s, e)) if (evaluate(x.on, *v)) out.push_back(e);
  return out;
}

// u on C_(s-1) with d u = z, z a cochain on C_s of degree t, weight `weight`; false if z is no coboundary. Free unknowns are 0.
template <class Value> bool cobound(int s, int t, int weight, const Value& z, vector<char>& u) {
  vector<int> rows; // the generators of C_s of degree t
  for (size_t e = 0; e < C[s].size(); e++) if (C[s][e].t == t) rows.push_back(int(e));
  vector<int> unknowns = s ? generators_in(s - 1, t, weight) : vector<int>{};
  std::unordered_map<int, int> column;
  for (size_t i = 0; i < unknowns.size(); i++) column[unknowns[i]] = int(i);
  int words = int(unknowns.size() + 64) / 64; // one more bit for the right side
  int right = int(unknowns.size());
  vector<vector<u64>> pivot(unknowns.size());
  for (int h : rows) {
    vector<u64> r(words);
    if (s)
      for (auto& [j, terms] : C[s][h].d)
        if (C[s - 1][j].t == t && column.count(j)) for (auto k : terms) { (void)k; r[column[j] >> 6] ^= u64(1) << (column[j] & 63); }
    if (z(h)) r[right >> 6] ^= u64(1) << (right & 63);
    bool placed = false;
    for (int i = 0; i < right; i++) {
      if (!(r[i >> 6] >> (i & 63) & 1)) continue;
      if (pivot[i].empty()) { pivot[i] = r; placed = true; break; }
      for (int w = 0; w < words; w++) r[w] ^= pivot[i][w];
    }
    if (!placed && (r[right >> 6] >> (right & 63) & 1)) return false;
  }
  vector<char> x(unknowns.size());
  for (int i = right - 1; i >= 0; i--) {
    if (pivot[i].empty()) continue;
    char v = pivot[i][right >> 6] >> (right & 63) & 1;
    for (int j = i + 1; j < right; j++) if (pivot[i][j >> 6] >> (j & 63) & 1) v ^= x[j];
    x[i] = v;
  }
  u.assign(s ? C[s - 1].size() : 0, 0);
  for (int i = 0; i < right; i++) u[unknowns[i]] = x[i];
  return true;
}

// u with d u = a b~; false if a b is not zero
bool bound(const Class& a, const Class& b, vector<char>& u) {
  int s = a.s + b.s, t = a.t + b.t;
  vector<int> rows;
  for (size_t e = 0; e < C[s].size(); e++) if (C[s][e].t == t) rows.push_back(int(e));
  Map f = lift(b, only(s, rows));
  return cobound(s, t, a.weight + b.weight, [&](int h) { const Vector* v = value(f, s, h); return v && evaluate(a.on, *v); }, u);
}

// H with d H + H d = F, F a chain map that lowers filtration by n0 + 1, degree and weight by `degree` and `weight`, and with augmentation v on C_n0.
// `add` adds F(e), e in C_n, to z, the layout `to`. On the wanted generators, which are closed under d.
template <class F> Map homotopy(int n0, int degree, int weight, const vector<char>& v, const Wanted& need, int last, const F& add) {
  Map H(C.size());
  for (size_t e = 0; e < C[n0].size(); e++) if (need[n0][e] && C[n0][e].t == degree && v[e]) H[n0][int(e)] = {{0, 0, 0}};
  for (int n = n0 + 1; n <= last; n++) {
    vector<int> work;
    for (size_t e = 0; e < C[n].size(); e++) if (need[n][e] && C[n][e].t >= degree) work.push_back(int(e));
    if (work.empty()) continue;
    int s = n - n0; auto d = differential_of(n);
    vector<Vector> out(work.size());
    parallel(work.size(), [&](size_t i) {
      int e = work[i], t = C[n][e].t - degree;
      Layout to(C, s - 1, t); vector<u64> z((to.dim + 63) / 64);
      add(n, e, to, z.data());
      apply(H, n - 1, d[e], to, z.data());
      out[i] = solve(s, t, C[n][e].weight - weight, z);
    });
    for (size_t i = 0; i < work.size(); i++) if (!out[i].empty()) H[n][work[i]] = std::move(out[i]);
  }
  return H;
}

void massey(const Class& a, const Class& b, const Class& c) {
  vector<char> u, v;
  if (!bound(a, b, u)) { std::printf("ab\n"); return; }
  if (!bound(b, c, v)) { std::printf("bc\n"); return; }
  int S = a.s + b.s + c.s - 1, T = a.t + b.t + c.t, n0 = b.s + c.s - 1;
  auto es = generators_in(S, T, a.weight + b.weight + c.weight);
  Wanted need = only(S, es);
  close(need, n0, b.t + c.t);
  Map lc = lift(c, need);
  Wanted used = nothing(); // where b~ is needed
  for (int n = n0 + 1; n <= S; n++)
    for (size_t e = 0; e < need[n].size(); e++)
      if (need[n][e]) if (const Vector* z = value(lc, n, int(e))) for (auto& term : *z) used[n - c.s][term[0]] = 1;
  Map lb = lift(b, used);
  Map H = homotopy(n0, b.t + c.t, b.weight + c.weight, v, need, S, [&](int n, int e, const Layout& to, u64* z) {
    if (const Vector* w = value(lc, n, e)) apply(lb, n - c.s, *w, to, z);
  });
  std::printf("ok");
  for (int e : es) {
    bool value_at = false;
    if (const Vector* z = value(H, S, e)) value_at ^= evaluate(a.on, *z);
    if (const Vector* z = value(lc, S, e)) value_at ^= evaluate(u, *z);
    if (value_at) std::printf(" %d", e);
  }
  std::printf("\n");
}

// the fourfold product <a, b, c, d> for one choice of u, v, w with d u = a b~, d v = b c~, d w = c d~: with p, q and K such that d p = a H_bc + u c~,
// d q = b H_cd + v d~ and d K + K d = b~ H_cd + H_bc d~ (augmentation q), the cocycle is a K + u H_cd + p d~. Prints "abc" or "bcd" if that triple
// product is not zero.
void fourfold(const Class& a, const Class& b, const Class& c, const Class& d, const vector<char>& u, const vector<char>& v, const vector<char>& w) {
  int S = a.s + b.s + c.s + d.s - 2, T = a.t + b.t + c.t + d.t;
  auto es = generators_in(S, T, a.weight + b.weight + c.weight + d.weight);
  Wanted all = nothing();
  for (int s = 0; s <= S + 1 && s < int(C.size()); s++) for (size_t e = 0; e < C[s].size(); e++) all[s][e] = C[s][e].t <= T;
  Map lb = lift(b, all), lc = lift(c, all), ld = lift(d, all);
  Map bc = homotopy(b.s + c.s - 1, b.t + c.t, b.weight + c.weight, v, all, S, [&](int n, int e, const Layout& to, u64* z) {
    if (const Vector* x = value(lc, n, e)) apply(lb, n - c.s, *x, to, z);
  });
  Map cd = homotopy(c.s + d.s - 1, c.t + d.t, c.weight + d.weight, w, all, S, [&](int n, int e, const Layout& to, u64* z) {
    if (const Vector* x = value(ld, n, e)) apply(lc, n - d.s, *x, to, z);
  });
  auto at = [&](const Map& f, int s, int e, const vector<char>& on) { const Vector* x = value(f, s, e); return x && evaluate(on, *x); };
  vector<char> p, q;
  int s1 = a.s + b.s + c.s - 1, s2 = b.s + c.s + d.s - 1;
  if (!cobound(s1, a.t + b.t + c.t, a.weight + b.weight + c.weight, [&](int g) { return at(bc, s1, g, a.on) != at(lc, s1, g, u); }, p)) {
    std::printf("abc\n"); return;
  }
  // <b, c, d> = b H_cd + v d~
  if (!cobound(s2, b.t + c.t + d.t, b.weight + c.weight + d.weight, [&](int g) { return at(cd, s2, g, b.on) != at(ld, s2, g, v); }, q)) {
    std::printf("bcd\n"); return;
  }
  Map K = homotopy(b.s + c.s + d.s - 2, b.t + c.t + d.t, b.weight + c.weight + d.weight, q, all, S, [&](int n, int e, const Layout& to, u64* z) {
    if (const Vector* x = value(cd, n, e)) apply(lb, n - c.s - d.s + 1, *x, to, z);
    if (const Vector* x = value(ld, n, e)) apply(bc, n - d.s, *x, to, z);
  });
  std::printf("ok");
  for (int e : es) if ((at(K, S, e, a.on) != at(cd, S, e, u)) != at(ld, S, e, p)) std::printf(" %d", e);
  std::printf("\n");
}

Class parse(std::istringstream& in) {
  Class x; int n = -1;
  in >> x.s >> x.t >> x.weight >> n;
  if (!in || x.s < 0 || x.t > top || x.s >= int(C.size())) fail("a class is not read, or lies beyond TOP", x.s, x.t);
  x.on.assign(C[x.s].size(), 0);
  for (int e; n--;) {
    in >> e;
    if (!in || e < 0 || e >= int(C[x.s].size()) || C[x.s][e].t != x.t) fail("no such generator", x.s, x.t);
    x.on[e] = 1;
  }
  return x;
}

int main(int argc, char** argv) {
  if (argc != 4) fail("usage: massey C.bin TOP THREADS");
  top = std::atoi(argv[2]); threads = std::atoi(argv[3]);
  if (top > 254) fail("the exponents are bytes");
  make_operations();
  C = read(argv[1]);
  for (std::string line; std::getline(std::cin, line);) {
    std::istringstream in(line); std::string command; in >> command;
    if (command == "P") {
      Class x = parse(in), y = parse(in);
      if (x.t + y.t > top) fail("the product lies beyond TOP");
      std::printf("ok");
      for (int e : product(x, y)) std::printf(" %d", e);
      std::printf("\n");
    } else if (command == "M") {
      Class a = parse(in), b = parse(in), c = parse(in);
      if (a.t + b.t + c.t > top) fail("the bracket lies beyond TOP");
      massey(a, b, c);
    } else if (command == "B") { // u with d u = x y~: "no" if x y is not zero, else "ok" and the generators of its degree where u is 1
      Class x = parse(in), y = parse(in); vector<char> u;
      if (x.t + y.t > top) fail("the product lies beyond TOP");
      if (!bound(x, y, u)) std::printf("no");
      else { std::printf("ok"); for (size_t e = 0; e < u.size(); e++) if (u[e]) std::printf(" %zu", e); }
      std::printf("\n");
    } else if (command == "F") { // F a b c d n e1..en n e1..en n e1..en
      Class a = parse(in), b = parse(in), c = parse(in), d = parse(in);
      if (a.t + b.t + c.t + d.t > top) fail("the bracket lies beyond TOP");
      auto cochain = [&](int s) {
        vector<char> x(C[s].size()); int n = -1; in >> n;
        for (int e; n-- > 0;) { in >> e; if (!in || e < 0 || e >= int(x.size())) fail("no such generator", s); x[e] = 1; }
        return x;
      };
      auto u = cochain(a.s + b.s - 1), v = cochain(b.s + c.s - 1), w = cochain(c.s + d.s - 1);
      fourfold(a, b, c, d, u, v, w);
    } else fail("unknown command");
    std::fflush(stdout);
  }
}
