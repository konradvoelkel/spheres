// The chain map from a resolution D over A(2) to a resolution C over A, both C-motivic at 2 and lifting the identity of F2[tau]. It gives Ext_A -> Ext_A(2).
// With `=` for C.bin and lines "s t w e e' ..." on the standard input, one for each class x of Ext over A(2) in the filtration s, the degree t and the weight w
// whose cocycle is the sum of the generators e, e', ...: the lift of x to D -> D, which gives the product with x. A line "x" goes before each answer.
//   g++ -O3 -march=native -std=c++20 -pthread -o unit_map_mmf scripts/tables/unit_map_mmf.cpp && ./unit_map_mmf C.bin D.bin TOP STEM THREADS > map.txt
// `ext_mmf.py` runs it. C.bin is a save file of `cmot` (its format: the head of ext_certificate_cmot.py), D.bin is written by `ext_mmf.py` in the same format.
// A generator e of D in the degree (s, t) goes to some y in C with d y = f(d e). y is found by elimination with the basis of C in order of weight, so no
// negative power of tau is needed, and the program stops if there is no y or if y has a larger weight than e: both would contradict that C is exact.
// Output: "s e g ..." for each generator e of D (numbered in its filtration) with stem <= STEM: the generators g of C of the same t whose multiple by a
// power of tau is a term of f(e). The value on e of a cocycle x of C is the sum of its values on these g.
#include "cmot_resolution.hpp"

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
