// Upward-rounded upper envelope for the normalized two-tail function.
// Invoked by check.py. The last B^2+1 rows suffice: every predecessor
// of a cost h has cost in [h-B^2, h-1], including along the seed path.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using word = uint32_t;
using wide = uint64_t;
constexpr wide Q = wide(1) << 31;
static void require(bool ok) {
  if (!ok) throw runtime_error("bad input or certificate");
}

int main() {
  int B, a, H, left, right, k[4] = {};
  cin >> B >> a >> H >> left >> right >> k[1] >> k[2] >> k[3];
  require(cin && 3 <= B && B <= 12 && left >= B * B && left <= 10000 &&
          0 <= a && right > a && right <= 10000 && 0 < H && H < 20000);
  for (int x = 1; x <= 3; ++x) require(0 <= k[x] && k[x] <= H);
  require(1 + k[1] + 4 * k[2] + 9 * k[3] + B * B < H);
  const int pad = B * B, width = left + right + 1, stride = width + 2 * pad,
            ring = pad + 1;
  vector<vector<word>> weight(B + 1, vector<word>(2 * B + 1));
  for (int x = 1; x <= B; ++x) {
    wide sum = 0;
    for (auto& w : weight[x]) {
      cin >> w;
      sum += w;
    }
    require(cin && Q <= sum && sum <= Q + 2 * B + 1);
  }
  // The one-unit boundary bounds every out-of-window value through H.
  vector<vector<word>> dp(ring, vector<word>(stride, 1));
  vector<wide> scratch(width);
  auto ptr = [&](int h) { return dp[h % ring].data() + pad; };
  auto f = ptr(0);
  for (int i = 0; i < width; ++i) cin >> f[i];
  require(bool(cin));
  // Convolve one complete kernel, round once toward +infinity, then take
  // the pointwise max over allowed predecessors. Each row value is < 2Q,
  // so accumulator + Q-1 < (2Q)(Q+25)+Q < 2^64. Reject an out-of-range row.
  auto step = [&](int h, int x) {
    const auto src = ptr(h - x * x);
    auto dst = ptr(h);
    fill(scratch.begin(), scratch.end(), Q - 1);
    for (int y = -B; y <= B; ++y) {
      const wide w = weight[x][B + y];
      auto p = src - x * y;
      for (int i = 0; i < width; ++i) scratch[i] += w * p[i];
    }
    // Validate that the complete dot product fits the fixed-point grid
    // before the next row can use it; all accumulation above uses wide.
    wide top = 0;
    for (int i = 0; i < width; ++i) {
      auto v = scratch[i] >> 31;
      top = max(top, v);
      dst[i] = max(dst[i], word(v));
    }
    require(top < 2 * Q);
  };
  int h0 = 0;
  for (int x = 1; x <= 3; ++x)
    for (int i = 0; i < k[x] + int(x == 1); ++i) {
      h0 += x * x;
      fill(ptr(h0), ptr(h0) + width, 0);
      step(h0, x);
    }
  require(h0 + pad < H);
  word at_a = ptr(h0)[left + a], last = 0;
  for (int h = h0 + 1; h <= H; ++h) {
    auto d = ptr(h);
    fill(d, d + width, 0);
    for (int x = 1; x <= B && x * x <= h - h0; ++x) step(h, x);
    at_a = max(at_a, d[left + a]);
    if (h > H - pad) last = max(last, *max_element(d, d + width));
  }
  // Larger h cannot increase this bound: each exact kernel averages rows
  // among the preceding B^2 levels, on the whole integer line.
  cout << at_a << ' ' << last << '\n';
}
