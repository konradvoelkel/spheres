// The chain map from a resolution D over A(2) to a resolution C over A, both C-motivic at 2 and lifting the identity of F2[tau]. It gives Ext_A -> Ext_A(2).
// With `=` for C.bin and lines "s t w e e' ..." on the standard input, one for each class x of Ext over A(2) in the filtration s, the degree t and the weight w
// whose cocycle is the sum of the generators e, e', ...: the lift of x to D -> D, which gives the product with x. A line "x" goes before each answer.
//   g++ -O3 -march=native -std=c++20 -pthread -o unit_map_mmf scripts/tables/unit_map_mmf.cpp && ./unit_map_mmf C.bin D.bin TOP STEM THREADS > map.txt
// `ext_mmf.py` runs it. C.bin is a save file of `cmot` (its format: the head of ext_certificate_cmot.py), D.bin is written by `ext_mmf.py` in the same format.
// A generator e of D in the degree (s, t) goes to some y in C with d y = f(d e). y is found by elimination with the basis of C in order of weight, so no
// negative power of tau is needed, and the program stops if there is no y or if y has a larger weight than e: both would contradict that C is exact.
// Output: "s e g ..." for each generator e of D (numbered in its filtration) with stem <= STEM: the generators g of C of the same t whose multiple by a
// power of tau is a term of f(e). The value on e of a cocycle x of C is the sum of its values on these g.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <iostream>
#include <sstream>
#include <string>
#include <sys/mman.h>
#include <sys/stat.h>
#include <thread>
#include <unistd.h>
#include <unordered_map>
#include <vector>
using u64 = std::uint64_t;
using Op = std::array<std::uint8_t, 8>; // the exponents of xi_1, xi_2, ...
using std::vector;

[[noreturn]] void fail(const char* text, int s = -1, int t = -1) { std::fprintf(stderr, "%s (s = %d, t = %d)\n", text, s, t); std::exit(1); }

int top;
vector<vector<Op>> ops; // the Milnor basis by degree, in the order of cmot
vector<vector<int>> op_weight;
std::unordered_map<u64, int> op_index;

void make_operations() {
  ops.resize(top + 1); op_weight.resize(top + 1);
  ops[0].push_back(Op{});
  for (int d = 1; d <= top; d++)
    for (int i = 0; (2 << i) - 1 <= d; i++)
      for (Op r : ops[d - (2 << i) + 1]) {
        bool longer = false;
        for (int k = i + 1; k < 8; k++) longer |= r[k] != 0;
        if (longer) break;
        r[i]++; ops[d].push_back(r);
      }
  for (int d = 0; d <= top; d++)
    for (size_t n = 0; n < ops[d].size(); n++) {
      op_index[std::bit_cast<u64>(ops[d][n])] = int(n);
      int w = 0;
      for (int i = 0; i < 8; i++) w += (ops[d][n][i] / 2) * ((2 << i) - 1) + (ops[d][n][i] % 2) * ((1 << i) - 1);
      op_weight[d].push_back(w);
    }
}

// Sq(R) Sq(S) by Milnor's matrices; `sink` gets the index of each term, in the basis of the sum of the degrees
template <class F> struct Product {
  const Op& r; Op left; int diagonal[17] = {}; F& sink; int m = 0, n = 0;
  Product(const Op& a, const Op& b, F& f) : r(a), left(b), sink(f) {
    for (int i = 0; i < 8; i++) { if (a[i]) m = i + 1; if (b[i]) n = i + 1; }
    row(0, 0, m ? r[0] : 0);
  }
  void row(int i, int j, int rest) {
    if (i == m) {
      Op out{};
      for (int k = 0; k < 16; k++) {
        int x = k < n ? left[k] : 0;
        if (diagonal[k] & x) return;
        x |= diagonal[k];
        if (x) { if (k >= 8) fail("an operation is too long"); out[k] = std::uint8_t(x); }
      }
      sink(op_index.find(std::bit_cast<u64>(out))->second);
      return;
    }
    if (j == n) {
      if (diagonal[i] & rest) return;
      diagonal[i] |= rest; row(i + 1, 0, i + 1 < m ? r[i + 1] : 0); diagonal[i] &= ~rest;
      return;
    }
    for (int x = 0; x <= left[j] && (x << (j + 1)) <= rest; x++) {
      if (diagonal[i + j + 1] & x) continue;
      diagonal[i + j + 1] |= x; left[j] -= x;
      row(i, j + 1, rest - (x << (j + 1)));
      left[j] += x; diagonal[i + j + 1] &= ~x;
    }
  }
};

struct Generator { int t, weight; vector<std::pair<int, vector<std::uint16_t>>> d; };
using Complex = vector<vector<Generator>>;

Complex read(const char* path) {
  int fd = open(path, O_RDONLY); struct stat st;
  if (fd < 0 || fstat(fd, &st)) fail("cannot read a resolution");
  auto* data = static_cast<const char*>(mmap(nullptr, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0));
  if (data == MAP_FAILED) fail("cannot map a resolution");
  off_t at = 0; int last = -1; Complex out(2 * top + 8);
  auto word = [&] { std::uint32_t x; std::memcpy(&x, data + at, 4); at += 4; return x; };
  vector<std::pair<int, Generator>> pending;
  while (at < st.st_size && last < top) {
    std::uint32_t s = word(), t = word();
    if (s == 0xffffffff) {
      if (t == s) { pending.clear(); continue; }
      last = int(t); vector<std::pair<int, Generator>> rest;
      for (auto& g : pending) if (g.second.t > last) rest.push_back(std::move(g)); else if (g.second.t <= top) out[g.first].push_back(std::move(g.second));
      pending = std::move(rest);
      continue;
    }
    Generator g; g.t = int(t); g.weight = int(word());
    for (auto blocks = word(); blocks--;) {
      int target = int(word()); auto m = word(), n = word();
      vector<std::uint16_t> terms(m + n); std::memcpy(terms.data(), data + at, 2 * (m + n)); at += 2 * off_t(m + n);
      g.d.emplace_back(target, std::move(terms));
    }
    pending.emplace_back(int(s), std::move(g));
  }
  if (last < top) fail("a resolution ends too early", 0, last);
  munmap(const_cast<char*>(data), st.st_size); close(fd);
  return out;
}

bool small = false; // C is over A(2): only Sq(r1, r2, r3) with r1 < 8, r2 < 4, r3 < 2
bool allowed(const Op& r) { return !small || (r[0] < 8 && r[1] < 4 && r[2] < 2 && !(r[3] | r[4] | r[5] | r[6] | r[7])); }
int size(int d) { return small && d > 23 ? 0 : int(ops[d].size()); }

struct Layout { // the basis of C_s in degree t: operation times generator
  vector<int> start; int dim = 0;
  Layout(const Complex& c, int s, int t) { for (auto& g : c[s]) { if (g.t > t) break; start.push_back(dim); dim += size(t - g.t); } }
};
using Vector = vector<std::array<int, 3>>; // the terms: generator, degree of the operation, its index

// add (operation a of degree da) * v, v in C_s of degree t, to a vector in the layout of C_s in degree t + da
void act(int da, int a, const Vector& v, const Layout& to, u64* out) {
  for (auto [g, d, b] : v) {
    int base = to.start[g];
    auto sink = [&](int k) { out[(base + k) >> 6] ^= u64(1) << ((base + k) & 63); };
    Product<decltype(sink)>(ops[da][a], ops[d][b], sink);
  }
}
int high(const u64* v, int words) { while (words--) if (v[words]) return 64 * words + 63 - std::countl_zero(v[words]); return -1; }

struct Class { int s = 0, t = 0, weight = 0; vector<int> cocycle = {0}; };

// f: D -> C lowers filtration, degree and weight by those of x, and D_s -> C_0 is x
void lift(const Complex& c, const Complex& d, const Class& x, int stem, int threads) {
  vector<vector<Vector>> f(d.size()); vector<vector<char>> need(d.size());
  for (size_t s = 0; s < d.size(); s++) { f[s].resize(d[s].size()); need[s].resize(d[s].size()); }
  for (int s = int(d.size()) - 1; s >= x.s; s--)
    for (size_t e = 0; e < d[s].size(); e++) {
      if (d[s][e].t - s <= stem) need[s][e] = 1;
      if (need[s][e] && s > x.s) for (auto& b : d[s][e].d) need[s - 1][b.first] = 1;
    }
  for (int e : x.cocycle) f[x.s][e] = {{0, 0, 0}};
  for (int s0 = x.s + 1; s0 < int(d.size()); s0++) {
    int s = s0 - x.s; // the filtration in C
    vector<vector<int>> at(top + 1); vector<int> work;
    for (size_t e = 0; e < d[s0].size(); e++) if (need[s0][e] && d[s0][e].t >= x.t) at[d[s0][e].t - x.t].push_back(int(e));
    for (int t = top; t >= 0; t--) if (!at[t].empty()) work.push_back(t);
    vector<vector<Vector>> dc; // the differentials of the generators of C_s as vectors in C_(s-1)
    for (auto& g : c[s]) {
      dc.emplace_back(1);
      for (auto& [j, terms] : g.d) for (auto k : terms) dc.back()[0].push_back({j, g.t - c[s - 1][j].t, k});
    }
    std::atomic<size_t> next = 0; vector<std::thread> pool;
    auto job = [&] {
      for (size_t n; (n = next++) < work.size();) {
        int t = work[n]; Layout from(c, s, t), to(c, s - 1, t);
        int a = (to.dim + 63) / 64, all = a + (from.dim + 63) / 64;
        struct Want { int e; vector<u64> v; }; vector<Want> want; int most = -1;
        for (int e : at[t]) {
          Want w{e, vector<u64>(all)};
          for (auto& [j, terms] : d[s0][e].d) if (d[s0 - 1][j].t >= x.t) for (auto k : terms) act(t + x.t - d[s0 - 1][j].t, k, f[s0 - 1][j], to, w.v.data());
          if (high(w.v.data(), a) < 0) continue; // f(e) = 0 will do
          most = std::max(most, d[s0][e].weight - x.weight); want.push_back(std::move(w));
        }
        if (want.empty()) continue;
        vector<std::array<int, 4>> order; // weight, position, generator, operation
        for (size_t g = 0; g < from.start.size(); g++)
          for (int k = 0; k < size(t - c[s][g].t); k++) {
            if (!allowed(ops[t - c[s][g].t][k])) continue;
            int w = c[s][g].weight + op_weight[t - c[s][g].t][k];
            if (w <= most) order.push_back({w, from.start[g] + k, int(g), k});
          }
        std::sort(order.begin(), order.end());
        vector<vector<u64>> pivot(to.dim); vector<int> weight_at(from.dim, 1 << 30);
        auto reduce = [&](u64* v) {
          int h; while ((h = high(v, a)) >= 0 && !pivot[h].empty()) { const u64* p = pivot[h].data(); for (int i = 0; i < all; i++) v[i] ^= p[i]; }
          return h;
        };
        vector<u64> v;
        for (auto [w, place, g, k] : order) {
          weight_at[place] = w; v.assign(all, 0);
          act(t - c[s][g].t, k, dc[g][0], to, v.data());
          v[a + (place >> 6)] |= u64(1) << (place & 63);
          int h = reduce(v.data()); if (h >= 0) pivot[h] = v;
        }
        for (auto& [e, z] : want) {
          if (reduce(z.data()) >= 0) fail("there is no lift: C is not exact, or f is no chain map", s, t);
          Vector y;
          for (size_t g = 0; g < from.start.size(); g++)
            for (int k = 0; k < size(t - c[s][g].t); k++) {
              int p = from.start[g] + k;
              if (z[a + (p >> 6)] >> (p & 63) & 1) {
                if (weight_at[p] > d[s0][e].weight - x.weight) fail("a lift needs a negative power of tau", s, t);
                y.push_back({int(g), t - c[s][g].t, k});
              }
            }
          f[s0][e] = std::move(y);
        }
      }
    };
    for (int i = 0; i < threads; i++) pool.emplace_back(job);
    for (auto& p : pool) p.join();
  }
  for (size_t s = x.s; s < d.size(); s++)
    for (size_t e = 0; e < d[s].size(); e++) {
      if (d[s][e].t < x.t || d[s][e].t - int(s) > stem) continue;
      std::printf("%zu %zu", s, e);
      for (auto [g, k, i] : f[s][e]) if (k == 0) std::printf(" %d", g);
      std::printf("\n");
    }
}

int main(int argc, char** argv) {
  if (argc != 6) fail("usage: unit_map_mmf C.bin|= D.bin TOP STEM THREADS");
  top = std::atoi(argv[3]); int stem = std::atoi(argv[4]), threads = std::atoi(argv[5]);
  if (top > 254) fail("the exponents are bytes");
  make_operations(); small = argv[1][0] == '=';
  Complex d = read(argv[2]);
  if (!small) return lift(read(argv[1]), d, Class{}, stem, threads), 0;
  for (std::string line; std::getline(std::cin, line);) {
    std::istringstream in(line); Class x; x.cocycle.clear();
    in >> x.s >> x.t >> x.weight;
    for (int e; in >> e;) x.cocycle.push_back(e);
    std::printf("x\n"); lift(d, d, x, stem, threads);
  }
}
