// massey_classical.cpp: minimal resolution of F2 over the mod 2 Steenrod algebra (Milnor basis), chain maps, products and
// threefold Massey products in Ext_A(F2,F2), classical, not C-motivic (that is massey.cpp).  Our own code.
//
// usage: massey_classical T S [queries-file]
//   resolves through internal degree t <= T and homological degree s <= S,
//   writes ext.txt (generators: s t index), then answers the queries (one per line):
//     prod  s1 t1 v1  s2 t2 v2            -> product, as a vector over the generators of (s1+s2, t1+t2)
//     massey s1 t1 v1  s2 t2 v2  s3 t3 v3 -> <a,b,c> representative and the indeterminacy subspace
//   a vector v is a string of 0/1 over the generators of that bidegree (in the order of ext.txt), e.g. 1 or 01.
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64;
typedef array<int, 7> Mil;   // Sq(r1,...,r7)

int T, S;
// ---------------- Milnor basis ----------------
vector<vector<Mil>> mb;            // mb[d] = basis of A_d
unordered_map<u64, int> midx;      // packed Mil -> index in its degree
static const int W[7] = {1, 3, 7, 15, 31, 63, 127};
u64 pack(const Mil& r) { u64 k = 0; for (int i = 0; i < 7; i++) k = k * 256 + r[i]; return k; }
int mdeg(const Mil& r) { int d = 0; for (int i = 0; i < 7; i++) d += r[i] * W[i]; return d; }
void gen_basis(int i, int rem, Mil& cur) {
  if (i < 0) { int d = T - rem; midx[pack(cur)] = mb[d].size(); mb[d].push_back(cur); return; }
  for (int r = 0; r * W[i] <= rem; r++) { cur[i] = r; gen_basis(i - 1, rem - r * W[i], cur); }
  cur[i] = 0;
}
// Milnor product Sq(R) Sq(S) -> list of result indices (each with coefficient 1, after cancellation)
struct MP {
  int m, n; int R[8], Sv[8]; int x[8][8]; int colrem[8]; int diag[16];
  vector<Mil> out;
  void rowrec(int i, int j, int rrem) {
    // assigning x[i][j] for j>=1, row i (1..m); rrem = r_i - sum_{j'<j} 2^j' x
    if (j > n) {
      int x0 = rrem; // x[i][0]
      if (x0 & diag[i]) return;
      diag[i] |= x0; x[i][0] = x0;
      if (i == m) finish(); else rowrec(i + 1, 1, R[i + 1]);
      diag[i] &= ~x0; return;
    }
    int maxv = min(colrem[j], rrem >> j);
    for (int v = 0; v <= maxv; v++) {
      if (v & diag[i + j]) continue;
      diag[i + j] |= v; colrem[j] -= v; x[i][j] = v;
      rowrec(i, j + 1, rrem - (v << j));
      diag[i + j] &= ~v; colrem[j] += v;
    }
  }
  void finish() {
    for (int j = 1; j <= n; j++) if (colrem[j] & diag[j]) return;
    Mil t{};
    for (int k = 1; k <= m + n; k++) {
      int s = 0;
      for (int i = 0; i <= m && i <= k; i++) { int j = k - i; if (j > n) continue; if (i == 0) s += colrem[j]; else s += x[i][j]; }
      if (k <= 7) t[k - 1] = s; else if (s) return; // out of range (cannot happen in range)
    }
    out.push_back(t);
  }
  vector<Mil> run(const Mil& a, const Mil& b) {
    m = 0; n = 0; for (int i = 0; i < 7; i++) { if (a[i]) m = i + 1; if (b[i]) n = i + 1; }
    for (int i = 1; i <= m; i++) R[i] = a[i - 1];
    for (int j = 1; j <= n; j++) { Sv[j] = b[j - 1]; colrem[j] = b[j - 1]; }
    memset(diag, 0, sizeof diag); out.clear();
    if (m == 0) { out.push_back(b); return out; }
    rowrec(1, 1, R[1]);
    // cancel duplicates mod 2
    sort(out.begin(), out.end());
    vector<Mil> res;
    for (size_t i = 0; i < out.size();) { size_t j = i; while (j < out.size() && out[j] == out[i]) j++; if ((j - i) & 1) res.push_back(out[i]); i = j; }
    return res;
  }
} mp;
// product of basis elements by (degree,index)
vector<int> mprod(int d1, int i1, int d2, int i2) {
  auto r = mp.run(mb[d1][i1], mb[d2][i2]);
  vector<int> v; v.reserve(r.size());
  for (auto& t : r) v.push_back(midx[pack(t)]);
  return v;
}
// cache for products: key (d1,i1,d2,i2)
struct PKey { int d1, i1, d2, i2; bool operator==(const PKey& o) const { return d1 == o.d1 && i1 == o.i1 && d2 == o.d2 && i2 == o.i2; } };
struct PH { size_t operator()(const PKey& k) const { return ((size_t)k.d1 * 1000003u + k.i1) * 1000033u + ((size_t)k.d2 * 1000037u + k.i2); } };

// ---------------- bit vectors ----------------
struct BV {
  vector<u64> w; int n = 0;
  BV() {}
  explicit BV(int n_) : w((n_ + 63) / 64, 0), n(n_) {}
  bool get(int i) const { return w[i >> 6] >> (i & 63) & 1; }
  void flip(int i) { w[i >> 6] ^= 1ULL << (i & 63); }
  void set1(int i) { w[i >> 6] |= 1ULL << (i & 63); }
  void xr(const BV& o) { for (size_t k = 0; k < w.size(); k++) w[k] ^= o.w[k]; }
  bool zero() const { for (auto x : w) if (x) return false; return true; }
  int lowest(int from = 0) const {
    for (size_t k = from >> 6; k < w.size(); k++) { u64 x = w[k]; if ((int)k == (from >> 6)) x &= ~0ULL << (from & 63); if (x) return k * 64 + __builtin_ctzll(x); }
    return -1;
  }
};

// ---------------- resolution ----------------
struct Gen { int t; vector<pair<int,int>> d; }; // d(g) as list of (generator j of P_{s-1}, milnor index in A_{t - t_j})
vector<vector<Gen>> gens;      // gens[s]
// offsets: off[s][t][j] = position of block of generator j of P_s in degree t ; dimP[s][t]
vector<vector<vector<int>>> off; vector<vector<int>> dimP;
// echelon forms of d_s at degree t, for lifting: pivot row = (image part over P_{s-1}(t), preimage part over P_s(t))
struct Ech { bool built = false; vector<int> pivcol; vector<BV> img, pre; vector<int> where; /* where[col] = row index or -1 */ };
vector<vector<Ech>> ech;       // ech[s][t], s>=1
int nthreads = 1; double tact=0;

void compute_offsets(int s, int t) {
  auto& o = off[s][t]; o.clear(); int p = 0;
  for (size_t j = 0; j < gens[s].size(); j++) { o.push_back(p); if (gens[s][j].t <= t) p += mb[t - gens[s][j].t].size(); }
  dimP[s][t] = p;
}
// theta * element: element given as list of (j, idx) in P_s at degree te (te = degree of element), theta in A_dt index it
// result added into BV over P_s(te+dt) coordinates
unordered_map<PKey, vector<int>, PH> pcache; size_t pcache_lim = 4000000;
inline const vector<int>& cprod(int d1, int i1, int d2, int i2, vector<int>& tmp) {
  PKey k{d1, i1, d2, i2};
  auto it = pcache.find(k); if (it != pcache.end()) return it->second;
  tmp = mprod(d1, i1, d2, i2);
  if (pcache.size() < pcache_lim) return pcache.emplace(k, tmp).first->second;
  return tmp;
}
void act(int s, int dt, int it, const vector<pair<int,int>>& el, int te, BV& out) {
  int t = te + dt; vector<int> tmp;
  for (auto& [j, i2] : el) {
    int d2 = te - gens[s][j].t;
    const vector<int>& r = cprod(dt, it, d2, i2, tmp);
    int base = off[s][t][j];
    for (int x : r) out.flip(base + x);
  }
}
vector<pair<int,int>> sparse(int s, int t, const BV& v) {
  vector<pair<int,int>> el; auto& o = off[s][t];
  for (int p = v.lowest(); p >= 0; p = v.lowest(p + 1)) {
    int j = upper_bound(o.begin(), o.end(), p) - o.begin() - 1;
    // skip generators with empty blocks (same offset): upper_bound gives the last one with o<=p; ensure block nonempty
    while (j >= 0 && (gens[s][j].t > t || p - o[j] >= (int)mb[t - gens[s][j].t].size())) j--;
    el.push_back({j, p - o[j]});
  }
  return el;
}

// build the semi-echelon form of d_s at degree t from the stored generators (all with t_g <= t);
// if kerout != null, also returns the kernel (only meaningful during resolution, when the generators of degree t are not yet added)
double tbuild = 0;
void build_ech(int s, int t, vector<BV>* kerout) {
  auto tb = chrono::steady_clock::now();
  compute_offsets(s, t); compute_offsets(s - 1, t);
  int nprev = dimP[s - 1][t], ncur = dimP[s][t];
  Ech& E = ech[s][t]; E = Ech(); E.where.assign(nprev, -1);
  for (size_t j = 0; j < gens[s].size(); j++) {
    int dt = t - gens[s][j].t; if (dt < 0) continue;
    for (int it = 0; it < (int)mb[dt].size(); it++) {
      BV v(nprev);
      if (dt == 0) { for (auto& [j2, i2] : gens[s][j].d) v.flip(off[s - 1][t][j2] + i2); }
      else { auto ta = chrono::steady_clock::now(); act(s - 1, dt, it, gens[s][j].d, gens[s][j].t, v); tact += chrono::duration<double>(chrono::steady_clock::now() - ta).count(); }
      BV pre(ncur); pre.set1(off[s][t][j] + it);
      int p = v.lowest();
      while (p >= 0 && E.where[p] >= 0) { int r = E.where[p]; v.xr(E.img[r]); pre.xr(E.pre[r]); p = v.lowest(p); }
      if (p < 0) { if (kerout) kerout->push_back(pre); }
      else { E.where[p] = E.img.size(); E.pivcol.push_back(p); E.img.push_back(v); E.pre.push_back(pre); }
    }
  }
  E.built = true;
  tbuild += chrono::duration<double>(chrono::steady_clock::now() - tb).count();
}
void free_ech(int s, int t) { ech[s][t] = Ech(); }

void resolve() {
  gens.assign(S + 1, {}); off.assign(S + 1, vector<vector<int>>(T + 1)); dimP.assign(S + 1, vector<int>(T + 1, 0));
  ech.assign(S + 1, vector<Ech>(T + 1));
  gens[0].push_back({0, {}});
  vector<BV> kerprev;
  for (int t = 0; t <= T; t++) {
    auto t0 = chrono::steady_clock::now();
    compute_offsets(0, t);
    kerprev.clear();
    if (t > 0) for (int i = 0; i < dimP[0][t]; i++) { BV v(dimP[0][t]); v.set1(i); kerprev.push_back(v); }
    for (int s = 1; s <= S; s++) {
      vector<BV> ker;
      build_ech(s, t, &ker);
      Ech& E = ech[s][t];
      int newg = 0;
      for (auto& kv : kerprev) {
        BV v = kv; int p = v.lowest();
        while (p >= 0 && E.where[p] >= 0) { int r = E.where[p]; v.xr(E.img[r]); p = v.lowest(p); }
        if (p < 0) continue;
        Gen g; g.t = t; g.d = sparse(s - 1, t, v);
        gens[s].push_back(g); newg++;
        E.where[p] = E.img.size(); E.pivcol.push_back(p); E.img.push_back(v); E.pre.push_back(BV(1));
      }
      if (newg) {
        compute_offsets(s, t); int n2 = dimP[s][t];
        for (auto& kv : ker) { BV q(n2); for (size_t k = 0; k < kv.w.size(); k++) q.w[k] = kv.w[k]; kv = q; }
      }
      free_ech(s, t);
      kerprev.swap(ker);
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    size_t ng = 0; for (int s = 0; s <= S; s++) ng += gens[s].size();
    fprintf(stderr, "t=%d %.2fs gens=%zu dimP[S/2]=%d act=%.1f build=%.1f cache=%zu\n", t, sec, ng, dimP[S / 2][t], tact, tbuild, pcache.size());
  }
  for (int s = 0; s <= S; s++) for (int t = 0; t <= T; t++) compute_offsets(s, t);
}
void save(const char* fn) {
  FILE* f = fopen(fn, "wb"); int hdr[2] = {T, S}; fwrite(hdr, 4, 2, f);
  for (int s = 0; s <= S; s++) { int n = gens[s].size(); fwrite(&n, 4, 1, f);
    for (auto& g : gens[s]) { int m = g.d.size(); fwrite(&g.t, 4, 1, f); fwrite(&m, 4, 1, f); fwrite(g.d.data(), 8, m, f); } }
  fclose(f);
}
bool load(const char* fn) {
  FILE* f = fopen(fn, "rb"); if (!f) return false; int hdr[2]; if (fread(hdr, 4, 2, f) != 2 || hdr[0] != T || hdr[1] != S) { fclose(f); return false; }
  gens.assign(S + 1, {}); off.assign(S + 1, vector<vector<int>>(T + 1)); dimP.assign(S + 1, vector<int>(T + 1, 0)); ech.assign(S + 1, vector<Ech>(T + 1));
  for (int s = 0; s <= S; s++) { int n; fread(&n, 4, 1, f); gens[s].resize(n);
    for (auto& g : gens[s]) { int m; fread(&g.t, 4, 1, f); fread(&m, 4, 1, f); g.d.resize(m); fread(g.d.data(), 8, m, f); } }
  fclose(f);
  for (int s = 0; s <= S; s++) for (int t = 0; t <= T; t++) compute_offsets(s, t);
  return true;
}
void ensure(int s, int t) { if (!ech[s][t].built) build_ech(s, t, nullptr); }
// solve d_s(y) = z for z in P_{s-1}(t); returns y over P_s(t)
BV lift(int s, int t, BV z) {
  ensure(s, t);
  Ech& E = ech[s][t]; BV y(dimP[s][t]);
  int p = z.lowest();
  while (p >= 0) {
    int r = E.where[p]; if (r < 0) { fprintf(stderr, "lift failed s=%d t=%d\n", s, t); exit(3); }
    z.xr(E.img[r]); y.xr(E.pre[r]); p = z.lowest(p);
  }
  return y;
}
// ---------------- classes, chain maps, products, Massey products ----------------
struct Cls { int s, t; vector<int> gi; };
bool operator<(const Cls& a, const Cls& b) { return tie(a.s, a.t, a.gi) < tie(b.s, b.t, b.gi); }
vector<int> gens_at(int s, int t) { vector<int> r; if (s > S) return r; for (size_t j = 0; j < gens[s].size(); j++) if (gens[s][j].t == t) r.push_back(j); return r; }
typedef vector<pair<int,int>> El;
struct CMap { Cls x; int kmax, tmax; vector<vector<El>> F; };
// one step of a chain map: F_k on generator j of P_{sx+k}
void cm_step(CMap& M, int k, int j) {
  int sg = M.x.s + k; int tg = gens[sg][j].t; int te = tg - M.x.t;
  if (k == 0) { if (te == 0 && find(M.x.gi.begin(), M.x.gi.end(), j) != M.x.gi.end()) M.F[0][j] = {{0, 0}}; return; }
  BV z(dimP[k - 1][te]);
  for (auto& [j2, i2] : gens[sg][j].d) {
    int d2 = tg - gens[sg - 1][j2].t; auto& el = M.F[k - 1][j2]; if (el.empty()) continue;
    act(k - 1, d2, i2, el, gens[sg - 1][j2].t - M.x.t, z);
  }
  if (z.zero()) return;
  M.F[k][j] = sparse(k, te, lift(k, te, z));
}
int evalc(const Cls& a, const El& el) {
  int c = 0;
  for (auto& [j, i] : el) if (gens[a.s][j].t == a.t && i == 0 && find(a.gi.begin(), a.gi.end(), j) != a.gi.end()) c ^= 1;
  return c;
}
vector<int> product(const Cls& a, const CMap& X) {
  vector<int> res; int s = a.s + X.x.s, t = a.t + X.x.t;
  for (int j : gens_at(s, t)) res.push_back(evalc(a, X.F[a.s][j]));
  return res;
}
struct Query { string line; int kind; Cls a, b, c; int ia = -1, ib = -1, ic = -1; vector<vector<El>> H; bool ok = true; };
Cls mkcls(int s, int t, const string& v) { Cls c{s, t, {}}; auto g = gens_at(s, t); for (size_t i = 0; i < v.size() && i < g.size(); i++) if (v[i] == '1') c.gi.push_back(g[i]); return c; }
string vs(const vector<int>& v) { string r; for (int x : v) r += char('0' + x); return r.empty() ? "-" : r; }

int main(int argc, char** argv) {
  T = atoi(argv[1]); S = atoi(argv[2]);
  if (getenv("PCACHE")) pcache_lim = atol(getenv("PCACHE"));
  mb.assign(T + 1, {}); Mil cur{}; gen_basis(6, T, cur);
  { vector<vector<Mil>> nb(T + 1); midx.clear();
    for (auto& v : mb) for (auto& r : v) { int d = mdeg(r); if (d <= T) { midx[pack(r)] = nb[d].size(); nb[d].push_back(r); } }
    mb = nb; }
  char fn[64]; sprintf(fn, "gens-%d-%d.bin", T, S);
  if (!load(fn)) { resolve(); save(fn); fprintf(stderr, "saved %s\n", fn); } else fprintf(stderr, "loaded %s\n", fn);
  FILE* f = fopen("ext.txt", "w");
  for (int s = 0; s <= S; s++) for (size_t j = 0; j < gens[s].size(); j++) fprintf(f, "%d %d %d\n", s, gens[s][j].t, (int)j);
  fclose(f);
  if (argc <= 3) return 0;
  // ---- parse queries
  vector<Query> Q; vector<CMap> maps; map<Cls, int> mapidx;
  auto need = [&](const Cls& x, int kmax, int tmax) {
    auto it = mapidx.find(x);
    if (it == mapidx.end()) { CMap M; M.x = x; M.kmax = kmax; M.tmax = tmax; maps.push_back(M); mapidx[x] = maps.size() - 1; return (int)maps.size() - 1; }
    CMap& M = maps[it->second]; M.kmax = max(M.kmax, kmax); M.tmax = max(M.tmax, tmax); return it->second;
  };
  { ifstream q(argv[3]); string line;
    while (getline(q, line)) {
      istringstream is(line); string cmd; is >> cmd; if (cmd.empty() || cmd[0] == '#') continue;
      Query qq; qq.line = line;
      if (cmd == "prod") { int s1, t1, s2, t2; string v1, v2; is >> s1 >> t1 >> v1 >> s2 >> t2 >> v2;
        qq.kind = 0; qq.a = mkcls(s1, t1, v1); qq.b = mkcls(s2, t2, v2);
        if (s1 + s2 > S || t1 + t2 > T) { fprintf(stderr, "out of range: %s\n", line.c_str()); continue; }
        qq.ib = need(qq.b, s1, t1 + t2); }
      else if (cmd == "massey") { int s1, t1, s2, t2, s3, t3; string v1, v2, v3; is >> s1 >> t1 >> v1 >> s2 >> t2 >> v2 >> s3 >> t3 >> v3;
        qq.kind = 1; qq.a = mkcls(s1, t1, v1); qq.b = mkcls(s2, t2, v2); qq.c = mkcls(s3, t3, v3);
        int tt = t1 + t2 + t3;
        if (s1 + s2 + s3 - 1 > S || tt > T) { fprintf(stderr, "out of range: %s\n", line.c_str()); continue; }
        qq.ic = need(qq.c, s1 + s2, tt); qq.ib = need(qq.b, s1, tt);
        if (!gens_at(s2 + s3 - 1, t2 + t3).empty()) qq.ia = need(qq.a, s2 + s3 - 1, tt); }
      else if (cmd == "hmat") { int i, tm = T; is >> i; if (!(is >> tm)) tm = T; qq.kind = 2; qq.a = mkcls(1, 1 << i, "1"); qq.ia = need(qq.a, S - 1, tm); }
      else continue;
      Q.push_back(qq);
    } }
  for (auto& M : maps) { M.F.assign(M.kmax + 1, {}); for (int k = 0; k <= M.kmax; k++) M.F[k].assign(M.x.s + k <= S ? gens[M.x.s + k].size() : 0, {}); }
  auto t0 = chrono::steady_clock::now();
  // ---- sweep 1: chain maps, te ascending, k ascending
  for (auto& M : maps) for (size_t j = 0; j < M.F[0].size(); j++) cm_step(M, 0, j);
  for (int te = 0; te <= T; te++) {
    for (int k = 1; k <= S; k++) {
      bool any = false;
      for (auto& M : maps) {
        if (k > M.kmax || M.x.s + k > S) continue;
        int sg = M.x.s + k;
        for (size_t j = 0; j < gens[sg].size(); j++) {
          int tg = gens[sg][j].t; if (tg - M.x.t != te || tg > M.tmax) continue;
          cm_step(M, k, j); any = true;
        }
      }
      if (ech[k][te].built) free_ech(k, te);
      (void)any;
    }
  }
  fprintf(stderr, "sweep1 %.1fs build=%.1f\n", chrono::duration<double>(chrono::steady_clock::now() - t0).count(), tbuild);
  // ---- check definedness
  for (auto& q : Q) if (q.kind == 1) {
    auto ab = product(q.a, maps[q.ib]), bc = product(q.b, maps[q.ic]);
    for (int x : ab) if (x) q.ok = false; for (int x : bc) if (x) q.ok = false;
    if (!q.ok) q.line += " : undefined ab=" + vs(ab) + " bc=" + vs(bc);
    else { q.H.assign(q.a.s, {}); for (int k = 0; k < q.a.s; k++) q.H[k].assign(gens[q.b.s + q.c.s + k].size(), {}); }
  }
  // ---- sweep 2: homotopies H_k : P_{m+k} -> P_{k+1}, at degree te = t_g - (tb+tc), te ascending
  for (int te = 0; te <= T; te++) {
    for (int k = 0; k + 1 <= S; k++) {
      for (auto& q : Q) {
        if (q.kind != 1 || !q.ok || k >= q.a.s) continue;
        int m = q.b.s + q.c.s, tbc = q.b.t + q.c.t, ttot = q.a.t + tbc, sg = m + k;
        CMap& Fc = maps[q.ic]; CMap& Gb = maps[q.ib];
        for (size_t j = 0; j < gens[sg].size(); j++) {
          int tg = gens[sg][j].t; if (tg - tbc != te || tg > ttot) continue;
          BV z(dimP[k][te]);
          auto& fe = Fc.F[k + q.b.s][j];
          for (auto& [j2, i2] : fe) {
            int d2 = (tg - q.c.t) - gens[k + q.b.s][j2].t; auto& ge = Gb.F[k][j2]; if (ge.empty()) continue;
            act(k, d2, i2, ge, gens[k + q.b.s][j2].t - q.b.t, z);
          }
          if (k > 0) for (auto& [j2, i2] : gens[sg][j].d) {
            int d2 = tg - gens[sg - 1][j2].t; auto& he = q.H[k - 1][j2]; if (he.empty()) continue;
            act(k, d2, i2, he, gens[sg - 1][j2].t - tbc, z);
          }
          if (z.zero()) continue;
          if (k == 0 && te == 0) { fprintf(stderr, "bc != 0 ?\n"); continue; }
          q.H[k][j] = sparse(k + 1, te, lift(k + 1, te, z));
        }
      }
      if (ech[k + 1][te].built) free_ech(k + 1, te);
    }
  }
  fprintf(stderr, "sweep2 %.1fs build=%.1f\n", chrono::duration<double>(chrono::steady_clock::now() - t0).count(), tbuild);
  // ---- output
  for (auto& q : Q) {
    if (q.kind == 2) { CMap& M = maps[q.ia];
      for (int s = 0; s + 1 <= S && s <= M.kmax; s++) for (size_t g = 0; g < gens[s + 1].size(); g++) {
        auto& el = M.F[s][g]; for (auto& [j, i] : el) if (i == 0 && gens[s][j].t == gens[s + 1][g].t - q.a.t)
          printf("H %d %d %d %d %d\n", q.a.t, s, gens[s][j].t, j, (int)g); }
      continue; }
    if (q.kind == 0) { printf("%s = %s\n", q.line.c_str(), vs(product(q.a, maps[q.ib])).c_str()); continue; }
    if (!q.ok) { printf("%s\n", q.line.c_str()); continue; }
    vector<int> res; int s = q.a.s + q.b.s + q.c.s - 1, tt = q.a.t + q.b.t + q.c.t;
    for (int j : gens_at(s, tt)) res.push_back(evalc(q.a, q.H[q.a.s - 1][j]));
    string ind;
    for (int j : gens_at(q.b.s + q.c.s - 1, q.b.t + q.c.t)) { Cls y{q.b.s + q.c.s - 1, q.b.t + q.c.t, {j}}; ind += " " + vs(product(y, maps[q.ia])); }
    for (int j : gens_at(q.a.s + q.b.s - 1, q.a.t + q.b.t)) { Cls y{q.a.s + q.b.s - 1, q.a.t + q.b.t, {j}}; ind += " " + vs(product(y, maps[q.ic])); }
    printf("%s = %s ; indet:%s\n", q.line.c_str(), vs(res).c_str(), ind.c_str());
  }
}
