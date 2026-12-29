// Shared by `unit_map_mmf.cpp` and `massey.cpp`: the Milnor basis in the order of `cmot`, products of operations, its save files (format: the head of
// scripts/ext_certificate_cmot.py) and vectors in a free module over the C-motivic Steenrod algebra at 2. The powers of tau are not written: in a given
// weight w a basis element of weight v occurs with tau^(w - v).
#pragma once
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

