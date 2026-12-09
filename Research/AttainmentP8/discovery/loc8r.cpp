// Discovery tool (NOT part of any proof; C++, untrusted code): RIGOROUS-MODE localization
// branch-and-bound for P8 (2026-12-01).  Same search as loc8.cpp (anchored node test, radial leaves,
// near-field cuts, lookahead split), but every EXCLUSION is justified by a sound argument evaluated
// with outward rounding, so that the count measures the size of a real LocHyp certificate:
//   W  fixed witness: a sample point p (a double = exact dyadic rational) with md2(p, box_m) > TUP for
//      all m, md2 lower-bounded with an a-priori rounding factor;
//   E  contraction: single-coverer / anchor disk bounds rounded outward; empty facility box;
//   N  anchor: facility box k misses the disk of radius TAU around anchor k;
//   G  linear Lagrangian leaf: the witness p(F) = p0 + A (F - F0) is AFFINE in F, so
//      |p(F) - F_m|^2 = C_m + G_m.s + |B_m s|^2 >= C_m + G_m.s exactly; the row data, the skip test
//      and the final bound are re-evaluated in interval arithmetic for the LP multipliers;
//   Q  radial leaf: sum_k nu_k (g_k(x0+d) - L^2) >= c0 + lin.d + 1/2 d^T H d - (1/6)|T|[|d|,|d|,|d|]
//      with g_k(x0), J_k, H_k enclosed by interval jets at x0 and the third-derivative tensor T enclosed
//      by interval third-order jets over the hull of x0 and the box; cubic term coupled pointwise
//      (diagonal or isotropic quadratic penalty); box minimum via a convexified QP whose PSD shift is
//      certified by floating-point Cholesky with Rump's margin; witness legitimacy by interval
//      mean-value forms.  A box is tried only if the float radial screen (loc8 kkt_radial/radial_lp)
//      succeeds; the multipliers come from that screen.
// Acceptance boxes are the exact Lean P8R.msBox images (rounded inward; loc8_export.py lean).
// Thresholds: TAU = fl(L + 1e-9) for W/E/N/G, L (double, >= R_hi >= R_MS) for Q.
// Rounding: up(x)/dn(x) step a computed value outward by at least one ulp (sound for one correctly
// rounded operation); simple expressions use a-priori relative error factors (documented inline).
//
// build:  g++ -O2 -march=native -std=c++17 -pthread -o loc8r loc8r.cpp
// usage:  ./loc8r run   CONSTS nthreads depth cap tlim split [opts]
//         ./loc8r sub   CONSTS boxes.txt nthreads cap tlim split [opts]
//         ./loc8r check CONSTS boxes.txt [opts]          (per box: rigorous and float outcomes)
//         ./loc8r front CONSTS depth OUTFILE [opts]      (root box, pre-order frontier trace, frontier boxes)
//         ./loc8r jettest CONSTS                          (interval-jet enclosure tests)
// opts:   anch nfcut=a,b out=FILE maxsub=N lookk=K wfrac=F float(=disable rigor) verify=P vk=K norlp nonf
//         trace=FILE (pre-order node outcomes) qdump=FILE (radial leaves: MS-frame box, multipliers)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <array>
#include <map>
#include <string>
#include <algorithm>
#include <thread>
#include <atomic>
#include <mutex>
#include <chrono>
#include <fstream>
#include <sstream>
#include <random>
using namespace std;

static const int P = 8, N = 16, NK = 14, NCON = 10;
typedef array<double, N> Vec;

// ------------------------------------------------------------------ outward rounding
// For x = fl(v) (one correctly rounded operation), dn(x) <= v <= up(x).
static inline double up(double x) { return x + (fabs(x) * 0x1p-52 + 0x1p-1060); }
static inline double dn(double x) { return x - (fabs(x) * 0x1p-52 + 0x1p-1060); }
struct I { double lo, hi; };
static inline I iv(double a) { return {a, a}; }
static inline I iv2(double a, double b) { return {a, b}; }
static inline bool isz(const I& a) { return a.lo == 0 && a.hi == 0; }
static inline I operator+(I a, I b) {
  if (isz(a)) return b;
  if (isz(b)) return a;
  return {dn(a.lo + b.lo), up(a.hi + b.hi)};
}
static inline I operator-(I a, I b) {
  if (isz(b)) return a;
  return {dn(a.lo - b.hi), up(a.hi - b.lo)};
}
static inline I operator-(I a) { return {-a.hi, -a.lo}; }
static inline I operator*(I a, I b) {
  if (isz(a) || isz(b)) return {0, 0};
  if (a.lo == 1 && a.hi == 1) return b;
  if (b.lo == 1 && b.hi == 1) return a;
  double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
  return {dn(min(min(p1, p2), min(p3, p4))), up(max(max(p1, p2), max(p3, p4)))};
}
static inline I operator*(double s, I a) { return iv(s) * a; }
static inline I sqr(I a) {
  if (a.lo >= 0) return {dn(a.lo * a.lo), up(a.hi * a.hi)};
  if (a.hi <= 0) return {dn(a.hi * a.hi), up(a.lo * a.lo)};
  double m = max(-a.lo, a.hi); return {0, up(m * m)};
}
static thread_local bool INV_FAIL = false;
static inline I inv(I b) {
  if (b.lo <= 0 && b.hi >= 0) { INV_FAIL = true; return {-1e300, 1e300}; }
  return {dn(1 / b.hi), up(1 / b.lo)};
}
static inline double mag(const I& a) { return max(fabs(a.lo), fabs(a.hi)); }
static inline double absmin(const I& a) { return a.lo > 0 ? a.lo : (a.hi < 0 ? -a.hi : 0.0); }

// ------------------------------------------------------------------ constants
static double Lthr, L2, TAU, TUP, TCOV;     // L2 = (L + 1e-9)^2 float threshold (float mode)
static I R2I;                                // [L^2] for the radial leaves
static double MS[N], ANCH[7][2];
struct Acc { Vec lo, hi, cen; int s; int perm[P]; };
static vector<Acc> ACC;
static double X0[N], JM[NK][N], HKm[NK][N][N], MUS[NK], HSM[N][N], AHM[N][N], KK[NK];
static vector<int> SK[NK];
static double KH_SUP, PADC, KCUBE, RADMAX, NFR;
static vector<double> NFCUT;
static bool OPT_NF = true, OPT_RLP = true, OPT_LAG = true, OPT_ANCH = false, OPT_RIG = true;
static double PVER = 0; static int KVER = 8;
static FILE* TRACEF = nullptr; static mutex TRACEM;   // pre-order node outcomes per subtree (trace=FILE)
static FILE* QDUMP = nullptr; static mutex QDUMPM;    // radial leaves: MS-frame box, acceptance image, candidate, variant (qdump=FILE)
static thread_local int LAST_CI = -1, LAST_VAR = -1;

static map<string, vector<double>> loadfile(const char* fn) {
  map<string, vector<double>> M; ifstream f(fn);
  if (!f) { fprintf(stderr, "cannot open %s\n", fn); exit(1); }
  string name; size_t n;
  while (f >> name >> n) { vector<double> v(n); for (auto& x : v) f >> x; M[name] = v; }
  return M;
}
static const vector<double>& need(map<string, vector<double>>& M, const string& k, size_t n) {
  if (!M.count(k) || M[k].size() != n) { fprintf(stderr, "bad section %s\n", k.c_str()); exit(1); }
  return M[k];
}
static void load_consts(const char* fn) {
  auto M = loadfile(fn);
  Lthr = need(M, "L", 1)[0]; L2 = (Lthr + 1e-9) * (Lthr + 1e-9);
  TAU = Lthr + 1e-9; TUP = up(TAU * TAU); TCOV = up(TUP * (1 + 0x1p-49));
  R2I = {dn(Lthr * Lthr), up(Lthr * Lthr)};
  auto& ms = need(M, "MS", 16); for (int i = 0; i < N; i++) MS[i] = ms[i];
  auto& an = need(M, "ANCH", 14); for (int k = 0; k < 7; k++) { ANCH[k][0] = an[2 * k]; ANCH[k][1] = an[2 * k + 1]; }
  int na = (int)need(M, "NACC", 1)[0];
  for (int a = 0; a < na; a++) {
    auto& v = need(M, "ACC" + to_string(a), 41); Acc e;
    for (int i = 0; i < N; i++) { e.lo[i] = v[i]; e.hi[i] = v[16 + i]; e.cen[i] = (e.lo[i] + e.hi[i]) / 2; }
    e.s = (int)v[32]; for (int k = 0; k < P; k++) e.perm[k] = (int)v[33 + k];
    ACC.push_back(e);
  }
  auto& x0 = need(M, "X0", 16); for (int i = 0; i < N; i++) X0[i] = x0[i];
  auto& J = need(M, "J", NK * N); for (int k = 0; k < NK; k++) for (int i = 0; i < N; i++) JM[k][i] = J[k * N + i];
  auto& H = need(M, "HK", NK * N * N);
  for (int k = 0; k < NK; k++) for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) HKm[k][i][j] = H[(k * N + i) * N + j];
  auto& mu = need(M, "MUS", NK); for (int k = 0; k < NK; k++) MUS[k] = mu[k];
  auto& hs = need(M, "HS", N * N);
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) { HSM[i][j] = hs[i * N + j]; AHM[i][j] = fabs(HSM[i][j]); }
  auto& kk = need(M, "KK", NK); for (int k = 0; k < NK; k++) KK[k] = kk[k];
  for (int k = 0; k < NK; k++) { auto& s = M["S" + to_string(k)]; for (double x : s) SK[k].push_back((int)x); }
  KH_SUP = need(M, "KH_SUP", 1)[0]; PADC = need(M, "PAD", 1)[0]; KCUBE = need(M, "KCUBE", 1)[0];
  RADMAX = need(M, "RADMAX", 1)[0]; NFR = need(M, "NFR", 1)[0];
}

// ------------------------------------------------------------------ dense simplex (float; only chooses multipliers)
static int lp_solve(int nx, const vector<double>& c, int mub, const vector<double>& Aub, const vector<double>& bub,
                    int meq, const vector<double>& Aeq, const vector<double>& beq, vector<double>& x) {
  const int m = mub + meq, n = nx + mub + meq, W = n + 1;
  vector<double> T((m + 1) * W, 0.0); vector<int> B(m);
  for (int r = 0; r < mub; r++) {
    for (int j = 0; j < nx; j++) T[r * W + j] = Aub[r * nx + j];
    T[r * W + nx + r] = 1; T[r * W + n] = bub[r]; B[r] = nx + r;
  }
  for (int e = 0; e < meq; e++) {
    int r = mub + e;
    for (int j = 0; j < nx; j++) T[r * W + j] = Aeq[e * nx + j];
    T[r * W + nx + mub + e] = 1; T[r * W + n] = beq[e]; B[r] = nx + mub + e;
  }
  const double EPS = 1e-11, PIV = 1e-9, FTOL = 1e-12;
  double* obj = &T[m * W];
  auto pivot = [&](int pr, int pc) {
    double pv = T[pr * W + pc];
    for (int j = 0; j < W; j++) T[pr * W + j] /= pv;
    for (int r = 0; r <= m; r++) {
      if (r == pr) continue;
      double f = T[r * W + pc];
      if (f == 0) continue;
      for (int j = 0; j < W; j++) T[r * W + j] -= f * T[pr * W + j];
      T[r * W + pc] = 0;
    }
    B[pr] = pc;
  };
  auto run = [&](int ncols) -> int {
    int degen = 0;
    for (int it = 0; it < 20000; it++) {
      int pc = -1; double best = -EPS; bool bland = degen > 30;
      for (int j = 0; j < ncols; j++) if (obj[j] < best) { pc = j; best = obj[j]; if (bland) break; }
      if (pc < 0) return 0;
      double tmax = 1e300;
      for (int r = 0; r < m; r++) { double a = T[r * W + pc]; if (a > PIV) tmax = min(tmax, (max(0.0, T[r * W + n]) + FTOL) / a); }
      if (tmax >= 1e300) return 3;
      int pr = -1; double ba = 0;
      for (int r = 0; r < m; r++) {
        double a = T[r * W + pc];
        if (a > PIV && max(0.0, T[r * W + n]) / a <= tmax && (pr < 0 || a > ba * (1 + 1e-12) || (a >= ba * (1 - 1e-12) && B[r] < B[pr]))) { pr = r; ba = a; }
      }
      double br = max(0.0, T[pr * W + n]) / ba;
      if (br <= 1e-15) degen++; else degen = 0;
      pivot(pr, pc);
      for (int r = 0; r < m; r++) if (T[r * W + n] < 0 && T[r * W + n] > -1e-9) T[r * W + n] = 0;
    }
    return 4;
  };
  if (meq > 0) {
    for (int j = 0; j < W; j++) obj[j] = 0;
    for (int e = 0; e < meq; e++) { int r = mub + e; for (int j = 0; j < W; j++) obj[j] -= T[r * W + j]; }
    for (int e = 0; e < meq; e++) obj[nx + mub + e] = 0;
    int st = run(nx + mub);
    if (st != 0) return st;
    if (-obj[n] > 1e-9) return 2;
    for (int r = 0; r < m; r++) if (B[r] >= nx + mub) {
      int pc = -1;
      for (int j = 0; j < nx + mub; j++) if (fabs(T[r * W + j]) > 1e-9) { pc = j; break; }
      if (pc >= 0) pivot(r, pc);
    }
  }
  for (int j = 0; j < W; j++) obj[j] = 0;
  for (int j = 0; j < nx; j++) obj[j] = c[j];
  for (int r = 0; r < m; r++) { int b = B[r]; double cb = b < nx ? c[b] : 0.0; if (cb != 0) for (int j = 0; j < W; j++) obj[j] -= cb * T[r * W + j]; }
  int st = run(nx + mub);
  if (st != 0) return st;
  x.assign(nx, 0.0);
  for (int r = 0; r < m; r++) if (B[r] < nx) x[B[r]] = max(0.0, T[r * W + n]);
  double viol = 0;
  for (int r = 0; r < mub; r++) { double s = 0; for (int j = 0; j < nx; j++) s += Aub[r * nx + j] * x[j]; viol = max(viol, s - bub[r]); }
  for (int e = 0; e < meq; e++) { double s = 0; for (int j = 0; j < nx; j++) s += Aeq[e * nx + j] * x[j]; viol = max(viol, fabs(s - beq[e])); }
  if (viol > 1e-8) return 5;
  return 0;
}

// ------------------------------------------------------------------ geometry and samples
struct Pt { double x, y; };
struct CTe { int kind, i, j, k, bd; };
static vector<CTe> CT;
static void build_ct() {
  int cc[4][2] = {{0, 0}, {1, 0}, {0, 1}, {1, 1}};
  for (auto& c : cc) CT.push_back({0, c[0], c[1], 0, 0});
  for (int i = 0; i < P; i++) for (int j = i + 1; j < P; j++) for (int yb = 0; yb < 2; yb++) CT.push_back({1, i, j, 0, yb});
  for (int i = 0; i < P; i++) for (int j = i + 1; j < P; j++) for (int xb = 0; xb < 2; xb++) CT.push_back({2, i, j, 0, xb});
  for (int i = 0; i < P; i++) for (int j = i + 1; j < P; j++) for (int k = j + 1; k < P; k++) CT.push_back({3, i, j, k, 0});
}
static bool vert(const CTe& e, const double* F, double& px, double& py) {
  if (e.kind == 0) { px = e.i; py = e.j; return true; }
  if (e.kind == 1) {
    double x1 = F[2 * e.i], y1 = F[2 * e.i + 1], x2 = F[2 * e.j], y2 = F[2 * e.j + 1], yb = e.bd;
    if (fabs(x2 - x1) < 1e-12) return false;
    px = ((x2 * x2 + (yb - y2) * (yb - y2)) - (x1 * x1 + (yb - y1) * (yb - y1))) / (2 * (x2 - x1)); py = yb; return true;
  }
  if (e.kind == 2) {
    double x1 = F[2 * e.i], y1 = F[2 * e.i + 1], x2 = F[2 * e.j], y2 = F[2 * e.j + 1], xb = e.bd;
    if (fabs(y2 - y1) < 1e-12) return false;
    px = xb; py = (((xb - x2) * (xb - x2) + y2 * y2) - ((xb - x1) * (xb - x1) + y1 * y1)) / (2 * (y2 - y1)); return true;
  }
  double xi = F[2 * e.i], yi = F[2 * e.i + 1], xj = F[2 * e.j], yj = F[2 * e.j + 1], xk = F[2 * e.k], yk = F[2 * e.k + 1];
  double a00 = 2 * (xj - xi), a01 = 2 * (yj - yi), a10 = 2 * (xk - xi), a11 = 2 * (yk - yi);
  double b0 = xj * xj + yj * yj - xi * xi - yi * yi, b1 = xk * xk + yk * yk - xi * xi - yi * yi;
  double det = a00 * a11 - a01 * a10;
  if (fabs(det) < 1e-12) return false;
  px = (b0 * a11 - a01 * b1) / det; py = (a00 * b1 - a10 * b0) / det; return true;
}
static double RING[128][2];
static void build_ring() {
  const double OFF[8] = {1e-5, 3e-5, 1e-4, 3e-4, 1e-3, 3e-3, 1e-2, 3e-2};
  for (int o = 0; o < 8; o++) for (int a = 0; a < 16; a++) {
    double an = a * M_PI / 8; RING[o * 16 + a][0] = OFF[o] * cos(an); RING[o * 16 + a][1] = OFF[o] * sin(an);
  }
}
static inline double clip01(double v) { return v < 0 ? 0 : (v > 1 ? 1 : v); }
static void samples(const Vec& lo, const Vec& hi, vector<Pt>& S) {
  double F[N]; for (int i = 0; i < N; i++) F[i] = (lo[i] + hi[i]) / 2;
  S.clear();
  for (int i = 0; i <= 20; i++) for (int j = 0; j <= 20; j++) S.push_back({i / 20.0, j / 20.0});
  double thr = Lthr - 0.03;
  for (auto& e : CT) {
    double px, py;
    if (!vert(e, F, px, py)) continue;
    if (e.kind != 0 && !(px >= -1e-12 && px <= 1 + 1e-12 && py >= -1e-12 && py <= 1 + 1e-12)) continue;
    double m = 1e300;
    for (int f = 0; f < P; f++) { double dx = px - F[2 * f], dy = py - F[2 * f + 1]; m = min(m, dx * dx + dy * dy); }
    if (sqrt(m) < thr) continue;
    S.push_back({clip01(px), clip01(py)});
    for (int r = 0; r < 128; r++) S.push_back({clip01(px + RING[r][0]), clip01(py + RING[r][1])});
  }
}
// md2 computed in round-to-nearest; the true value is >= md2 * (1 - 2^-50) (dx, dy: 1 rounding each,
// squares and sum: <= 4.5 u relative in total), hence "md2 > TCOV" implies true md2 > TUP.
static inline double md2(const Pt& p, const Vec& lo, const Vec& hi, int f) {
  double dx = max(0.0, max(lo[2 * f] - p.x, p.x - hi[2 * f])), dy = max(0.0, max(lo[2 * f + 1] - p.y, p.y - hi[2 * f + 1]));
  return dx * dx + dy * dy;
}

// ------------------------------------------------------------------ float contact evaluation (screens)
template <int n> struct D2 {
  double v, g[n], h[n][n];
  static D2 cst(double c) { D2 r; r.v = c; memset(r.g, 0, sizeof r.g); memset(r.h, 0, sizeof r.h); return r; }
  static D2 var(int i, double c) { D2 r = cst(c); r.g[i] = 1; return r; }
};
template <int n> D2<n> operator+(const D2<n>& a, const D2<n>& b) { D2<n> r; r.v = a.v + b.v; for (int i = 0; i < n; i++) { r.g[i] = a.g[i] + b.g[i]; for (int j = 0; j < n; j++) r.h[i][j] = a.h[i][j] + b.h[i][j]; } return r; }
template <int n> D2<n> operator-(const D2<n>& a, const D2<n>& b) { D2<n> r; r.v = a.v - b.v; for (int i = 0; i < n; i++) { r.g[i] = a.g[i] - b.g[i]; for (int j = 0; j < n; j++) r.h[i][j] = a.h[i][j] - b.h[i][j]; } return r; }
template <int n> D2<n> operator*(const D2<n>& a, const D2<n>& b) {
  D2<n> r; r.v = a.v * b.v;
  for (int i = 0; i < n; i++) { r.g[i] = a.v * b.g[i] + b.v * a.g[i]; for (int j = 0; j < n; j++) r.h[i][j] = a.v * b.h[i][j] + b.v * a.h[i][j] + a.g[i] * b.g[j] + b.g[i] * a.g[j]; }
  return r;
}
template <int n> D2<n> operator*(double s, const D2<n>& a) { D2<n> r; r.v = s * a.v; for (int i = 0; i < n; i++) { r.g[i] = s * a.g[i]; for (int j = 0; j < n; j++) r.h[i][j] = s * a.h[i][j]; } return r; }
template <int n> D2<n> operator/(const D2<n>& a, const D2<n>& b) {
  D2<n> r; double iv_ = 1 / b.v, iv2 = iv_ * iv_, iv3 = iv2 * iv_; D2<n> q; q.v = iv_;
  for (int i = 0; i < n; i++) { q.g[i] = -b.g[i] * iv2; for (int j = 0; j < n; j++) q.h[i][j] = -b.h[i][j] * iv2 + 2 * b.g[i] * b.g[j] * iv3; }
  r = a * q; return r;
}

// ------------------------------------------------------------------ interval jets (rigorous)
template <int n> struct J1 {
  I v, g[n];
  static J1 cst(double c) { J1 r; r.v = iv(c); for (int i = 0; i < n; i++) r.g[i] = iv(0); return r; }
  static J1 var(int i, I x) { J1 r = cst(0); r.v = x; r.g[i] = iv(1); return r; }
};
template <int n> J1<n> operator+(const J1<n>& a, const J1<n>& b) { J1<n> r; r.v = a.v + b.v; for (int i = 0; i < n; i++) r.g[i] = a.g[i] + b.g[i]; return r; }
template <int n> J1<n> operator-(const J1<n>& a, const J1<n>& b) { J1<n> r; r.v = a.v - b.v; for (int i = 0; i < n; i++) r.g[i] = a.g[i] - b.g[i]; return r; }
template <int n> J1<n> operator*(const J1<n>& a, const J1<n>& b) { J1<n> r; r.v = a.v * b.v; for (int i = 0; i < n; i++) r.g[i] = a.v * b.g[i] + b.v * a.g[i]; return r; }
template <int n> J1<n> operator*(double s, const J1<n>& a) { J1<n> r; r.v = s * a.v; for (int i = 0; i < n; i++) r.g[i] = s * a.g[i]; return r; }
template <int n> J1<n> operator/(const J1<n>& a, const J1<n>& b) {
  J1<n> q; I f0 = inv(b.v), f1 = -sqr(f0); q.v = f0;
  for (int i = 0; i < n; i++) q.g[i] = f1 * b.g[i];
  return a * q;
}
template <int n> struct J3 {
  I v, g[n], h[n][n], t[n][n][n];
  static J3 cst(double c) { J3 r; memset(&r, 0, sizeof r); r.v = iv(c); return r; }
  static J3 var(int i, I x) { J3 r = cst(0); r.v = x; r.g[i] = iv(1); return r; }
};
template <int n> J3<n> operator+(const J3<n>& a, const J3<n>& b) {
  J3<n> r; r.v = a.v + b.v;
  for (int i = 0; i < n; i++) { r.g[i] = a.g[i] + b.g[i]; for (int j = 0; j < n; j++) { r.h[i][j] = a.h[i][j] + b.h[i][j]; for (int l = 0; l < n; l++) r.t[i][j][l] = a.t[i][j][l] + b.t[i][j][l]; } }
  return r;
}
template <int n> J3<n> operator-(const J3<n>& a, const J3<n>& b) {
  J3<n> r; r.v = a.v - b.v;
  for (int i = 0; i < n; i++) { r.g[i] = a.g[i] - b.g[i]; for (int j = 0; j < n; j++) { r.h[i][j] = a.h[i][j] - b.h[i][j]; for (int l = 0; l < n; l++) r.t[i][j][l] = a.t[i][j][l] - b.t[i][j][l]; } }
  return r;
}
template <int n> J3<n> operator*(double s, const J3<n>& a) {
  J3<n> r; I S = iv(s); r.v = S * a.v;
  for (int i = 0; i < n; i++) { r.g[i] = S * a.g[i]; for (int j = 0; j < n; j++) { r.h[i][j] = S * a.h[i][j]; for (int l = 0; l < n; l++) r.t[i][j][l] = S * a.t[i][j][l]; } }
  return r;
}
template <int n> static inline void setsym(J3<n>& r, int i, int j, int l, I x) {
  r.t[i][j][l] = r.t[i][l][j] = r.t[j][i][l] = r.t[j][l][i] = r.t[l][i][j] = r.t[l][j][i] = x;
}
template <int n> J3<n> operator*(const J3<n>& a, const J3<n>& b) {
  J3<n> r; r.v = a.v * b.v;
  for (int i = 0; i < n; i++) r.g[i] = a.v * b.g[i] + b.v * a.g[i];
  for (int i = 0; i < n; i++) for (int j = i; j < n; j++) r.h[i][j] = r.h[j][i] = a.v * b.h[i][j] + b.v * a.h[i][j] + a.g[i] * b.g[j] + a.g[j] * b.g[i];
  for (int i = 0; i < n; i++) for (int j = i; j < n; j++) for (int l = j; l < n; l++) {
    I x = a.v * b.t[i][j][l] + b.v * a.t[i][j][l] + a.g[i] * b.h[j][l] + a.g[j] * b.h[i][l] + a.g[l] * b.h[i][j]
        + b.g[i] * a.h[j][l] + b.g[j] * a.h[i][l] + b.g[l] * a.h[i][j];
    setsym(r, i, j, l, x);
  }
  return r;
}
template <int n> J3<n> jinv(const J3<n>& b) {   // Faa di Bruno for 1/x up to third order
  I f0 = inv(b.v), f02 = sqr(f0), f1 = -f02, f2 = 2.0 * (f0 * f02), f3 = -6.0 * sqr(f02);
  J3<n> r; r.v = f0;
  for (int i = 0; i < n; i++) r.g[i] = f1 * b.g[i];
  for (int i = 0; i < n; i++) for (int j = i; j < n; j++) r.h[i][j] = r.h[j][i] = f2 * (b.g[i] * b.g[j]) + f1 * b.h[i][j];
  for (int i = 0; i < n; i++) for (int j = i; j < n; j++) for (int l = j; l < n; l++) {
    I x = f3 * (b.g[i] * b.g[j] * b.g[l]) + f2 * (b.h[i][j] * b.g[l] + b.h[i][l] * b.g[j] + b.h[j][l] * b.g[i]) + f1 * b.t[i][j][l];
    setsym(r, i, j, l, x);
  }
  return r;
}
template <int n> J3<n> operator/(const J3<n>& a, const J3<n>& b) { return a * jinv(b); }
// fourth-order interval jets (used once, to certify sup |D^4 g_k| over the near-field cubes)
template <int n> struct J4 {
  I v, g[n], h[n][n], t[n][n][n], q[n][n][n][n];
  static J4 cst(double c) { J4 r; memset(&r, 0, sizeof r); r.v = iv(c); return r; }
  static J4 var(int i, I x) { J4 r = cst(0); r.v = x; r.g[i] = iv(1); return r; }
};
template <int n> static inline void setq(J4<n>& r, int i, int j, int k, int l, I x) {
  int a[4] = {i, j, k, l};
  sort(a, a + 4);
  do { r.q[a[0]][a[1]][a[2]][a[3]] = x; } while (next_permutation(a, a + 4));
}
template <int n> J4<n> operator+(const J4<n>& a, const J4<n>& b) {
  J4<n> r; r.v = a.v + b.v;
  for (int i = 0; i < n; i++) { r.g[i] = a.g[i] + b.g[i]; for (int j = 0; j < n; j++) { r.h[i][j] = a.h[i][j] + b.h[i][j];
    for (int k = 0; k < n; k++) { r.t[i][j][k] = a.t[i][j][k] + b.t[i][j][k]; for (int l = 0; l < n; l++) r.q[i][j][k][l] = a.q[i][j][k][l] + b.q[i][j][k][l]; } } }
  return r;
}
template <int n> J4<n> operator-(const J4<n>& a, const J4<n>& b) {
  J4<n> r; r.v = a.v - b.v;
  for (int i = 0; i < n; i++) { r.g[i] = a.g[i] - b.g[i]; for (int j = 0; j < n; j++) { r.h[i][j] = a.h[i][j] - b.h[i][j];
    for (int k = 0; k < n; k++) { r.t[i][j][k] = a.t[i][j][k] - b.t[i][j][k]; for (int l = 0; l < n; l++) r.q[i][j][k][l] = a.q[i][j][k][l] - b.q[i][j][k][l]; } } }
  return r;
}
template <int n> J4<n> operator*(double s, const J4<n>& a) {
  J4<n> r; I S = iv(s); r.v = S * a.v;
  for (int i = 0; i < n; i++) { r.g[i] = S * a.g[i]; for (int j = 0; j < n; j++) { r.h[i][j] = S * a.h[i][j];
    for (int k = 0; k < n; k++) { r.t[i][j][k] = S * a.t[i][j][k]; for (int l = 0; l < n; l++) r.q[i][j][k][l] = S * a.q[i][j][k][l]; } } }
  return r;
}
template <int n> J4<n> operator*(const J4<n>& a, const J4<n>& b) {
  J4<n> r; r.v = a.v * b.v;
  for (int i = 0; i < n; i++) r.g[i] = a.v * b.g[i] + b.v * a.g[i];
  for (int i = 0; i < n; i++) for (int j = i; j < n; j++) r.h[i][j] = r.h[j][i] = a.v * b.h[i][j] + b.v * a.h[i][j] + a.g[i] * b.g[j] + a.g[j] * b.g[i];
  for (int i = 0; i < n; i++) for (int j = i; j < n; j++) for (int l = j; l < n; l++) {
    I x = a.v * b.t[i][j][l] + b.v * a.t[i][j][l] + a.g[i] * b.h[j][l] + a.g[j] * b.h[i][l] + a.g[l] * b.h[i][j]
        + b.g[i] * a.h[j][l] + b.g[j] * a.h[i][l] + b.g[l] * a.h[i][j];
    r.t[i][j][l] = r.t[i][l][j] = r.t[j][i][l] = r.t[j][l][i] = r.t[l][i][j] = r.t[l][j][i] = x;
  }
  for (int i = 0; i < n; i++) for (int j = i; j < n; j++) for (int k = j; k < n; k++) for (int l = k; l < n; l++) {
    I x = a.v * b.q[i][j][k][l] + b.v * a.q[i][j][k][l]
        + a.g[i] * b.t[j][k][l] + a.g[j] * b.t[i][k][l] + a.g[k] * b.t[i][j][l] + a.g[l] * b.t[i][j][k]
        + b.g[i] * a.t[j][k][l] + b.g[j] * a.t[i][k][l] + b.g[k] * a.t[i][j][l] + b.g[l] * a.t[i][j][k]
        + a.h[i][j] * b.h[k][l] + a.h[i][k] * b.h[j][l] + a.h[i][l] * b.h[j][k]
        + a.h[k][l] * b.h[i][j] + a.h[j][l] * b.h[i][k] + a.h[j][k] * b.h[i][l];
    setq(r, i, j, k, l, x);
  }
  return r;
}
template <int n> J4<n> j4inv(const J4<n>& b) {   // Faa di Bruno for 1/x up to fourth order
  I f0 = inv(b.v), f02 = sqr(f0), f1 = -f02, f2 = 2.0 * (f0 * f02), f3 = -6.0 * sqr(f02), f4 = 24.0 * (f0 * sqr(f02));
  J4<n> r; r.v = f0;
  for (int i = 0; i < n; i++) r.g[i] = f1 * b.g[i];
  for (int i = 0; i < n; i++) for (int j = i; j < n; j++) r.h[i][j] = r.h[j][i] = f2 * (b.g[i] * b.g[j]) + f1 * b.h[i][j];
  for (int i = 0; i < n; i++) for (int j = i; j < n; j++) for (int l = j; l < n; l++) {
    I x = f3 * (b.g[i] * b.g[j] * b.g[l]) + f2 * (b.h[i][j] * b.g[l] + b.h[i][l] * b.g[j] + b.h[j][l] * b.g[i]) + f1 * b.t[i][j][l];
    r.t[i][j][l] = r.t[i][l][j] = r.t[j][i][l] = r.t[j][l][i] = r.t[l][i][j] = r.t[l][j][i] = x;
  }
  for (int i = 0; i < n; i++) for (int j = i; j < n; j++) for (int k = j; k < n; k++) for (int l = k; l < n; l++) {
    I x = f1 * b.q[i][j][k][l]
        + f2 * (b.g[i] * b.t[j][k][l] + b.g[j] * b.t[i][k][l] + b.g[k] * b.t[i][j][l] + b.g[l] * b.t[i][j][k]
                + b.h[i][j] * b.h[k][l] + b.h[i][k] * b.h[j][l] + b.h[i][l] * b.h[j][k])
        + f3 * (b.h[i][j] * b.g[k] * b.g[l] + b.h[i][k] * b.g[j] * b.g[l] + b.h[i][l] * b.g[j] * b.g[k]
                + b.h[j][k] * b.g[i] * b.g[l] + b.h[j][l] * b.g[i] * b.g[k] + b.h[k][l] * b.g[i] * b.g[j])
        + f4 * (b.g[i] * b.g[j] * b.g[k] * b.g[l]);
    setq(r, i, j, k, l, x);
  }
  return r;
}
template <int n> J4<n> operator/(const J4<n>& a, const J4<n>& b) { return a * j4inv(b); }

// ------------------------------------------------------------------ the ten moving contacts (generic expression)
static const char CONT[NCON] = {'L', 'R', 'L', 'R', 'B', 'B', 'T', 'T', 'C', 'C'};
static const int CONF[NCON][3] = {{0, 4, -1}, {1, 5, -1}, {2, 4, -1}, {3, 5, -1}, {0, 6, -1}, {1, 6, -1},
                                  {2, 7, -1}, {3, 7, -1}, {4, 6, 7}, {5, 6, 7}};
static int con_idx(int k, int* idx) {
  int nf = CONT[k] == 'C' ? 3 : 2;
  for (int a = 0; a < nf; a++) { idx[2 * a] = 2 * CONF[k][a]; idx[2 * a + 1] = 2 * CONF[k][a] + 1; }
  return 2 * nf;
}
static bool in_fac(int k, int q) { int nf = CONT[k] == 'C' ? 3 : 2; for (int a = 0; a < nf; a++) if (CONF[k][a] == q) return true; return false; }
template <class T> static void contact_expr(int k, const T* z, T& vx, T& vy, T& g) {
  char t = CONT[k];
  if (t != 'C') {
    const T &px = z[0], &py = z[1], &qx = z[2], &qy = z[3];
    if (t == 'L' || t == 'R') {
      T X = T::cst(t == 'L' ? 0.0 : 1.0);
      vx = X; vy = ((qx - X) * (qx - X) + qy * qy - (px - X) * (px - X) - py * py) / (2.0 * (qy - py));
    } else {
      T Y = T::cst(t == 'B' ? 0.0 : 1.0);
      vy = Y; vx = ((qy - Y) * (qy - Y) + qx * qx - (py - Y) * (py - Y) - px * px) / (2.0 * (qx - px));
    }
    g = (vx - px) * (vx - px) + (vy - py) * (vy - py);
  } else {
    const T &px = z[0], &py = z[1], &qx = z[2], &qy = z[3], &rx = z[4], &ry = z[5];
    T m11 = 2.0 * (qx - px), m12 = 2.0 * (qy - py), m21 = 2.0 * (rx - px), m22 = 2.0 * (ry - py);
    T r1 = qx * qx + qy * qy - px * px - py * py, r2 = rx * rx + ry * ry - px * px - py * py;
    T det = m11 * m22 - m12 * m21;
    vx = (r1 * m22 - r2 * m12) / det; vy = (m11 * r2 - m21 * r1) / det;
    g = (vx - px) * (vx - px) + (vy - py) * (vy - py);
  }
}
// same contact value g in better-conditioned closed form (used for the interval third-order jets):
//  edge x = X (L/R): u = px - X, s = qx - X, dl = qy - py:  g = u^2 + ((s^2 - u^2 + dl^2) / (2 dl))^2
//  edge y = Y (B/T): u = py - Y, s = qy - Y, dl = qx - px:  same formula
//  circumcentre:     a = q - p, b = r - p:  g = |a|^2 |b|^2 |a - b|^2 / (4 (a_x b_y - a_y b_x)^2)
template <class T> static T contact_g_expr(int k, const T* z) {
  char t = CONT[k];
  if (t != 'C') {
    const T &px = z[0], &py = z[1], &qx = z[2], &qy = z[3];
    T u, sv, dl;
    if (t == 'L' || t == 'R') { T X = T::cst(t == 'L' ? 0.0 : 1.0); u = px - X; sv = qx - X; dl = qy - py; }
    else { T Y = T::cst(t == 'B' ? 0.0 : 1.0); u = py - Y; sv = qy - Y; dl = qx - px; }
    T w = (sv * sv - u * u + dl * dl) / (2.0 * dl);
    return u * u + w * w;
  }
  const T &px = z[0], &py = z[1], &qx = z[2], &qy = z[3], &rx = z[4], &ry = z[5];
  T ax = qx - px, ay = qy - py, bx = rx - px, by = ry - py, cx = ax - bx, cy = ay - by;
  T cr = ax * by - ay * bx;
  return ((ax * ax + ay * ay) * (bx * bx + by * by) * (cx * cx + cy * cy)) / (4.0 * (cr * cr));
}
struct ConEval { double g, g1[6], g2[6][6], vv[2], jv[2][6]; };
template <int n> static void con_eval_t(int k, const double* x, ConEval& o) {
  int idx[6]; con_idx(k, idx); D2<n> z[n];
  for (int a = 0; a < n; a++) z[a] = D2<n>::var(a, x[idx[a]]);
  D2<n> vx, vy, g; contact_expr(k, z, vx, vy, g);
  o.g = g.v; o.vv[0] = vx.v; o.vv[1] = vy.v;
  for (int i = 0; i < n; i++) { o.g1[i] = g.g[i]; o.jv[0][i] = vx.g[i]; o.jv[1][i] = vy.g[i]; for (int j = 0; j < n; j++) o.g2[i][j] = g.h[i][j]; }
}
static void con_eval(int k, const double* x, ConEval& o) { if (CONT[k] == 'C') con_eval_t<6>(k, x, o); else con_eval_t<4>(k, x, o); }

// rigorous: third-order data over interval inputs X (absolute coordinates, MS frame)
static bool GFORM = false;  // true: use the closed forms of contact_g_expr (looser in tests; off)
struct T3Out { int n; int idx[6]; I v, g[6], h[6][6], t[6][6][6]; bool ok; };
static T3Out T0X[NCON];
template <int n> static void t3_impl(int k, const I* X, T3Out& o) {
  J3<n> z[n]; o.n = con_idx(k, o.idx);
  for (int a = 0; a < n; a++) z[a] = J3<n>::var(a, X[o.idx[a]]);
  INV_FAIL = false;
  J3<n> g = GFORM ? contact_g_expr(k, z) : [&]() { J3<n> vx, vy, gg; contact_expr(k, z, vx, vy, gg); return gg; }();
  o.ok = !INV_FAIL; o.v = g.v;
  for (int i = 0; i < n; i++) { o.g[i] = g.g[i]; for (int j = 0; j < n; j++) { o.h[i][j] = g.h[i][j]; for (int l = 0; l < n; l++) o.t[i][j][l] = g.t[i][j][l]; } }
}
static void contact_t3(int k, const I* X, T3Out& o) { if (CONT[k] == 'C') t3_impl<6>(k, X, o); else t3_impl<4>(k, X, o); }
struct J1Out { int n; int idx[6]; I v[3], g[3][6]; bool ok; };   // [0] vx, [1] vy, [2] g
template <int n> static void j1_impl(int k, const I* X, J1Out& o) {
  J1<n> z[n]; o.n = con_idx(k, o.idx);
  for (int a = 0; a < n; a++) z[a] = J1<n>::var(a, X[o.idx[a]]);
  INV_FAIL = false;
  J1<n> vx, vy, g; contact_expr(k, z, vx, vy, g);
  o.ok = !INV_FAIL;
  const J1<n>* L3[3] = {&vx, &vy, &g};
  for (int c = 0; c < 3; c++) { o.v[c] = L3[c]->v; for (int i = 0; i < n; i++) o.g[c][i] = L3[c]->g[i]; }
}
static void contact_j1(int k, const I* X, J1Out& o) { if (CONT[k] == 'C') j1_impl<6>(k, X, o); else j1_impl<4>(k, X, o); }

// rigorous data at x0 for all 14 contacts (k < 4: corners, exact quadratics)
static I G0I[NK], JI[NK][N], HI[NK][N][N];
static void init_x0() {
  const double CP[4][2] = {{0, 0}, {1, 0}, {0, 1}, {1, 1}};
  for (int k = 0; k < NK; k++) { G0I[k] = iv(0); for (int i = 0; i < N; i++) { JI[k][i] = iv(0); for (int j = 0; j < N; j++) HI[k][i][j] = iv(0); } }
  for (int c = 0; c < 4; c++) {
    int o = c; I dx = iv(X0[2 * o]) - iv(CP[c][0]), dy = iv(X0[2 * o + 1]) - iv(CP[c][1]);
    G0I[c] = sqr(dx) + sqr(dy); JI[c][2 * o] = 2.0 * dx; JI[c][2 * o + 1] = 2.0 * dy; HI[c][2 * o][2 * o] = iv(2); HI[c][2 * o + 1][2 * o + 1] = iv(2);
  }
  I X[N]; for (int i = 0; i < N; i++) X[i] = iv(X0[i]);
  for (int k = 0; k < NCON; k++) {
    T3Out o; contact_t3(k, X, o);
    if (!o.ok) { fprintf(stderr, "init_x0: singular contact %d\n", k); exit(1); }
    G0I[4 + k] = o.v;
    for (int a = 0; a < o.n; a++) { JI[4 + k][o.idx[a]] = o.g[a]; for (int b = 0; b < o.n; b++) HI[4 + k][o.idx[a]][o.idx[b]] = o.h[a][b]; }
    T0X[k] = o;    // third derivatives at the point x0 (tight)
  }
}

// ------------------------------------------------------------------ certified sup |D^4 g_k| over near-field cubes
static const int NTIER = 3; static const double RQT[NTIER] = {0.01, 0.02, 0.05};
static vector<double> Q4[NTIER][NCON];      // local n^4, entrywise sup of |D^4 g_k| over x0 +- RQT (local coords)
static int SUBDIV = 6;
template <int n> static void q4_cell(int k, const I* Xl, double* qmax) {
  J4<n> z[n]; for (int a = 0; a < n; a++) z[a] = J4<n>::var(a, Xl[a]);
  INV_FAIL = false;
  J4<n> vx, vy, g; contact_expr(k, z, vx, vy, g);
  if (INV_FAIL) { for (int e = 0; e < n * n * n * n; e++) qmax[e] = 1e300; return; }
  int e = 0;
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) for (int a = 0; a < n; a++) for (int b = 0; b < n; b++, e++) qmax[e] = max(qmax[e], mag(g.q[i][j][a][b]));
}
// reduced (translation-invariant) forms: g depends on nr <= 4 linear combinations y = C x_local (C entries 0, +-1)
//  L/R: (px - X, qx - X, qy - py); B/T: (py - Y, qy - Y, qx - px); circumcentre: (qx - px, qy - py, rx - px, ry - py)
static int red_map(int k, double C[4][6]) {
  memset(C, 0, sizeof(double) * 24);
  char t = CONT[k];
  if (t == 'L' || t == 'R') { C[0][0] = 1; C[1][2] = 1; C[2][1] = -1; C[2][3] = 1; return 3; }
  if (t == 'B' || t == 'T') { C[0][1] = 1; C[1][3] = 1; C[2][0] = -1; C[2][2] = 1; return 3; }
  C[0][0] = -1; C[0][2] = 1; C[1][1] = -1; C[1][3] = 1; C[2][0] = -1; C[2][4] = 1; C[3][1] = -1; C[3][5] = 1; return 4;
}
static bool REDVERT = false;   // reduced circumcentre g in vertex form instead of the closed form
template <class T> static T red_g(int k, const T* y) {
  char t = CONT[k];
  if (t == 'C' && REDVERT) {
    const T &ax = y[0], &ay = y[1], &bx = y[2], &by = y[3];
    T m11 = 2.0 * ax, m12 = 2.0 * ay, m21 = 2.0 * bx, m22 = 2.0 * by, r1 = ax * ax + ay * ay, r2 = bx * bx + by * by;
    T det = m11 * m22 - m12 * m21; T vx = (r1 * m22 - r2 * m12) / det, vy = (m11 * r2 - m21 * r1) / det;
    return vx * vx + vy * vy;
  }
  if (t != 'C') { const T &u = y[0], &sv = y[1], &dl = y[2]; T w = (sv * sv - u * u + dl * dl) / (2.0 * dl); return u * u + w * w; }
  const T &ax = y[0], &ay = y[1], &bx = y[2], &by = y[3];
  T cx = ax - bx, cy = ay - by, cr = ax * by - ay * bx;
  return ((ax * ax + ay * ay) * (bx * bx + by * by) * (cx * cx + cy * cy)) / (4.0 * (cr * cr));
}
template <int nr> static void q4_red_cell(int k, const I* Y, const double C[4][6], int n, double* qmax) {
  J4<nr> z[nr]; for (int a = 0; a < nr; a++) z[a] = J4<nr>::var(a, Y[a]);
  INV_FAIL = false;
  J4<nr> g = red_g(k, z);
  if (INV_FAIL) { for (int e = 0; e < n * n * n * n; e++) qmax[e] = 1e300; return; }
  // D^4_x[i,j,c,e] = sum_{a,b,c',e'} C[a][i] C[b][j] C[c'][c] C[e'][e] D^4_y[a,b,c',e']  (exact +-1 coefficients)
  for (int i = 0; i < n; i++) for (int j = i; j < n; j++) for (int c = j; c < n; c++) for (int e = c; e < n; e++) {
    I s = iv(0);
    for (int a = 0; a < nr; a++) { if (C[a][i] == 0) continue;
      for (int b = 0; b < nr; b++) { if (C[b][j] == 0) continue;
        for (int cc = 0; cc < nr; cc++) { if (C[cc][c] == 0) continue;
          for (int ee = 0; ee < nr; ee++) { if (C[ee][e] == 0) continue;
            double sg = C[a][i] * C[b][j] * C[cc][c] * C[ee][e];
            I t = g.q[a][b][cc][ee]; s = s + (sg > 0 ? t : -t);
          } } } }
    double mgn = mag(s);
    int ix[4] = {i, j, c, e};
    do { size_t p = ((ix[0] * n + ix[1]) * n + ix[2]) * n + ix[3]; qmax[p] = max(qmax[p], mgn); } while (next_permutation(ix, ix + 4));
  }
}
static int SUBR = 0;     // > 0: reduced-coordinate subdivision (cells per reduced variable)
static void precompute_q4_impl(int nth, bool reduced) {
  int SUBR_SAVE = SUBR; if (!reduced) SUBR = 0;
  struct Restore { int& r; int v; ~Restore() { r = v; } } rs{SUBR, SUBR_SAVE};
  if (SUBR > 0) {
    auto t0 = chrono::steady_clock::now();
    for (int tier = 0; tier < NTIER; tier++) {
      char fn[256]; snprintf(fn, sizeof fn, "probe_data/loc8r_q4red%s_cube%.3f_sub%d.txt", REDVERT ? "v" : "c", RQT[tier], SUBR);
      FILE* f = fopen(fn, "r"); bool ok = f != nullptr;
      for (int k = 0; k < NCON && ok; k++) {
        int idx[6]; int n = con_idx(k, idx); Q4[tier][k].assign((size_t)n * n * n * n, 0.0);
        for (auto& v : Q4[tier][k]) if (fscanf(f, "%la", &v) != 1) { ok = false; break; }
      }
      if (f) fclose(f);
      if (ok) { fprintf(stderr, "Q4 tier %d loaded from %s\n", tier, fn); continue; }
      // image-exact reduced cells: the 6-D (4-D) grid with SUBR cells per original coordinate maps cell
      // (i_1..i_n) to the reduced cell with integer offsets sum_i C[a][i] i_i; enumerate unique offsets
      vector<vector<array<int, 4>>> sig(NCON);
      for (int k = 0; k < NCON; k++) {
        int idx[6]; int n = con_idx(k, idx); double C[4][6]; int nr = red_map(k, C);
        Q4[tier][k].assign((size_t)n * n * n * n, 0.0);
        vector<array<int, 4>> all; long tot = 1; for (int i = 0; i < n; i++) tot *= SUBR;
        all.reserve(min(tot, 4000000L));
        for (long c = 0; c < tot; c++) {
          int ii[6]; long r = c; for (int i = 0; i < n; i++) { ii[i] = r % SUBR; r /= SUBR; }
          array<int, 4> sg = {0, 0, 0, 0};
          for (int a = 0; a < nr; a++) { int v = 0; for (int i = 0; i < n; i++) v += (int)C[a][i] * ii[i]; sg[a] = v; }
          all.push_back(sg);
          if (all.size() > 3000000) { sort(all.begin(), all.end()); all.erase(unique(all.begin(), all.end()), all.end()); }
        }
        sort(all.begin(), all.end()); all.erase(unique(all.begin(), all.end()), all.end());
        sig[k] = all;
      }
      vector<pair<int, long>> jobs;
      for (int k = 0; k < NCON; k++) for (long c = 0; c < (long)sig[k].size(); c += 256) jobs.push_back({k, c});
      atomic<size_t> nxt(0); mutex mx;
      auto worker = [&]() {
        vector<double> loc[NCON];
        for (int k = 0; k < NCON; k++) { int idx[6]; int n = con_idx(k, idx); loc[k].assign((size_t)n * n * n * n, 0.0); }
        for (;;) {
          size_t jj = nxt++; if (jj >= jobs.size()) break;
          int k = jobs[jj].first; int idx[6]; int n = con_idx(k, idx); double C[4][6]; int nr = red_map(k, C);
          // original cell i in coordinate x: [x0 - RQ + i w, x0 - RQ + (i+1) w], w = 2 RQ / SUBR; reduced variable
          // y_a = sum C[a][i] x_i lies in  sum C[a][i] (x0_i - RQ) + w [s_a + neg_a, s_a + pos_a]  (s_a = offset,
          // pos_a / neg_a = number of +1 / -1 coefficients), padded outward
          double w = 2 * RQT[tier] / SUBR;
          for (long c = jobs[jj].second; c < min((long)sig[k].size(), jobs[jj].second + 256); c++) {
            I Y[4];
            for (int a = 0; a < nr; a++) {
              double base = 0; int pos = 0, neg = 0;
              for (int i = 0; i < n; i++) if (C[a][i] != 0) { base += C[a][i] * (X0[idx[i]] - RQT[tier]); if (C[a][i] > 0) pos++; else neg++; }
              double lo = base + w * (sig[k][c][a] - neg), hi = base + w * (sig[k][c][a] + pos);
              Y[a] = {lo - 1e-12, hi + 1e-12};     // 1e-12 >> accumulated rounding of base and products (|.| < 4)
            }
            if (nr == 4) q4_red_cell<4>(k, Y, C, n, loc[k].data()); else q4_red_cell<3>(k, Y, C, n, loc[k].data());
          }
        }
        lock_guard<mutex> g(mx);
        for (int k = 0; k < NCON; k++) for (size_t e = 0; e < loc[k].size(); e++) Q4[tier][k][e] = max(Q4[tier][k][e], loc[k][e]);
      };
      vector<thread> th; for (int t = 0; t < nth; t++) th.emplace_back(worker);
      for (auto& t : th) t.join();
      { FILE* fo = fopen(fn, "w"); for (int k = 0; k < NCON; k++) { for (double v : Q4[tier][k]) fprintf(fo, "%a ", v); fprintf(fo, "\n"); } fclose(fo); }
      double mx_ = 0; for (int k = 0; k < NCON; k++) for (double v : Q4[tier][k]) mx_ = max(mx_, v);
      fprintf(stderr, "Q4 tier %d (cube %.3f, reduced %d^nr cells): max entry %.4g, %.1f s\n", tier, RQT[tier], SUBR, mx_,
              chrono::duration<double>(chrono::steady_clock::now() - t0).count());
    }
    return;
  }
  auto t0 = chrono::steady_clock::now();
  for (int tier = 0; tier < NTIER; tier++) {
    char fn[256]; snprintf(fn, sizeof fn, "probe_data/loc8r_q4_cube%.3f_sub%d.txt", RQT[tier], SUBDIV);
    {   // cached certificate (deterministic; written by a previous run with the same cube and subdivision)
      FILE* f = fopen(fn, "r"); bool ok = f != nullptr;
      for (int k = 0; k < NCON && ok; k++) {
        int idx[6]; int n = con_idx(k, idx); Q4[tier][k].assign((size_t)n * n * n * n, 0.0);
        for (auto& v : Q4[tier][k]) if (fscanf(f, "%la", &v) != 1) { ok = false; break; }
      }
      if (f) fclose(f);
      if (ok) { fprintf(stderr, "Q4 tier %d loaded from %s\n", tier, fn); continue; }
    }
    vector<pair<int, long>> jobs;
    for (int k = 0; k < NCON; k++) {
      int idx[6]; int n = con_idx(k, idx); long cells = 1; for (int a = 0; a < n; a++) cells *= SUBDIV;
      Q4[tier][k].assign((size_t)n * n * n * n, 0.0);
      for (long c = 0; c < cells; c += 512) jobs.push_back({k, c});
    }
    atomic<size_t> nxt(0); mutex mx;
    auto worker = [&]() {
      vector<double> loc[NCON];
      for (int k = 0; k < NCON; k++) { int idx[6]; int n = con_idx(k, idx); loc[k].assign((size_t)n * n * n * n, 0.0); }
      for (;;) {
        size_t jj = nxt++; if (jj >= jobs.size()) break;
        int k = jobs[jj].first; int idx[6]; int n = con_idx(k, idx);
        long cells = 1; for (int a = 0; a < n; a++) cells *= SUBDIV;
        for (long c = jobs[jj].second; c < min(cells, jobs[jj].second + 512); c++) {
          I Xl[6]; long r = c;
          for (int a = 0; a < n; a++) {
            int ia = r % SUBDIV; r /= SUBDIV;
            double lo = X0[idx[a]] - RQT[tier], w = 2 * RQT[tier] / SUBDIV;
            Xl[a] = {dn(lo + ia * w), up(lo + (ia + 1) * w)};
          }
          if (n == 6) q4_cell<6>(k, Xl, loc[k].data()); else q4_cell<4>(k, Xl, loc[k].data());
        }
      }
      lock_guard<mutex> g(mx);
      for (int k = 0; k < NCON; k++) for (size_t e = 0; e < loc[k].size(); e++) Q4[tier][k][e] = max(Q4[tier][k][e], loc[k][e]);
    };
    vector<thread> th; for (int t = 0; t < nth; t++) th.emplace_back(worker);
    for (auto& t : th) t.join();
    { FILE* f = fopen(fn, "w"); for (int k = 0; k < NCON; k++) { for (double v : Q4[tier][k]) fprintf(f, "%a ", v); fprintf(f, "\n"); } fclose(f); }
    double mx_ = 0; for (int k = 0; k < NCON; k++) for (double v : Q4[tier][k]) mx_ = max(mx_, v);
    fprintf(stderr, "Q4 tier %d (cube %.3f, %d^n cells): max entry %.4g, %.1f s\n", tier, RQT[tier], SUBDIV, mx_,
            chrono::duration<double>(chrono::steady_clock::now() - t0).count());
  }
}

// Q* = entrywise minimum of the available certified bounds (6-D grid in original coordinates with SUBDIV cells
// per coordinate, and image-exact reduced cells with SUBR cells per original coordinate); each is a valid
// upper bound of sup |D^4 g_k| over the cube, so their minimum is too.
static void precompute_q4(int nth) {
  vector<double> A[NTIER][NCON]; bool haveA = false;
  if (SUBDIV > 0) { precompute_q4_impl(nth, false); for (int t = 0; t < NTIER; t++) for (int k = 0; k < NCON; k++) A[t][k] = Q4[t][k]; haveA = true; }
  if (SUBR > 0) {
    precompute_q4_impl(nth, true);
    if (haveA) for (int t = 0; t < NTIER; t++) for (int k = 0; k < NCON; k++) for (size_t e = 0; e < Q4[t][k].size(); e++) Q4[t][k][e] = min(Q4[t][k][e], A[t][k][e]);
  }
  for (int t = 0; t < NTIER; t++) { double mx = 0, sm = 0; for (int k = 0; k < NCON; k++) for (double v : Q4[t][k]) { mx = max(mx, v); sm += v; } fprintf(stderr, "Q* tier %d (cube %.3f): max %.4g sum %.4g\n", t, RQT[t], mx, sm); }
}

// ------------------------------------------------------------------ linear Lagrangian leaf
struct RowW { double C; array<double, N> G; int kind, own; double p0[2]; double A[2][N]; };
static double leaf_bound(const double* F0, const double* w, double T, vector<RowW>* rowsOut, vector<double>* muOut) {
  vector<RowW> R;
  double F[N]; for (int i = 0; i < N; i++) F[i] = F0[i];
  const double h = 1e-7;
  for (auto& e : CT) {
    double px, py;
    if (!vert(e, F, px, py)) continue;
    if (min(px, py) < -1e-9 || max(px, py) > 1 + 1e-9) continue;
    double dd[P], dmin = 1e300;
    for (int m = 0; m < P; m++) { dd[m] = sqrt((F[2 * m] - px) * (F[2 * m] - px) + (F[2 * m + 1] - py) * (F[2 * m + 1] - py)); dmin = min(dmin, dd[m]); }
    if (dmin < 0.235) continue;
    int facs[P], nf = 0;
    if (e.kind != 0) { for (int m = 0; m < P; m++) if (dd[m] < dmin + 1e-9) facs[nf++] = m; }
    else { int am = 0; for (int m = 1; m < P; m++) if (dd[m] < dd[am]) am = m; facs[nf++] = am; }
    int ns = e.kind == 3 ? 3 : 2;
    if (e.kind != 0 && nf != ns) continue;
    RowW rw; memset(rw.A, 0, sizeof rw.A); bool bad = false;
    if (e.kind != 0) {
      for (int q = 0; q < N && !bad; q++) {
        double Fp[N], Fm[N]; memcpy(Fp, F, sizeof F); memcpy(Fm, F, sizeof F); Fp[q] += h; Fm[q] -= h;
        double ax, ay, bx, by;
        if (!vert(e, Fp, ax, ay) || !vert(e, Fm, bx, by)) { bad = true; break; }
        rw.A[0][q] = (ax - bx) / (2 * h); rw.A[1][q] = (ay - by) / (2 * h);
      }
    }
    if (bad) continue;
    if (e.kind == 1) for (int q = 0; q < N; q++) rw.A[1][q] = 0;
    if (e.kind == 2) for (int q = 0; q < N; q++) rw.A[0][q] = 0;
    double ext[2] = {0, 0};
    for (int r = 0; r < 2; r++) for (int q = 0; q < N; q++) ext[r] += fabs(rw.A[r][q]) * w[q];
    double pp[2] = {px, py};
    if (min(pp[0] - ext[0], pp[1] - ext[1]) < 0 || max(pp[0] + ext[0], pp[1] + ext[1]) > 1) continue;
    int own = facs[0];
    auto lin = [&](int m, double& C, double* G) {
      double av0 = pp[0] - F[2 * m], av1 = pp[1] - F[2 * m + 1];
      C = av0 * av0 + av1 * av1;
      for (int q = 0; q < N; q++) { double l0 = rw.A[0][q] - (q == 2 * m ? 1 : 0), l1 = rw.A[1][q] - (q == 2 * m + 1 ? 1 : 0); G[q] = 2 * (av0 * l0 + av1 * l1); }
    };
    double C0, G0[N]; lin(own, C0, G0);
    double hiq0 = C0; for (int q = 0; q < N; q++) hiq0 += fabs(G0[q]) * w[q];
    double Del = 0;
    for (int m = 0; m < P; m++) {
      if (m == own) continue;
      double Cm, Gm[N]; lin(m, Cm, Gm);
      double sh = C0 - Cm; for (int q = 0; q < N; q++) sh += fabs(G0[q] - Gm[q]) * w[q];
      double far = 0;
      for (int r = 0; r < 2; r++) { double g = max(0.0, fabs(pp[r] - F[2 * m + r]) - ext[r] - w[2 * m + r]); far += g * g; }
      if (far >= hiq0) continue;
      Del = max(Del, sh);
    }
    rw.C = C0 - Del; for (int q = 0; q < N; q++) rw.G[q] = G0[q];
    rw.kind = e.kind; rw.own = own; rw.p0[0] = px; rw.p0[1] = py;
    R.push_back(rw);
  }
  int K = R.size();
  if (K == 0) return -1;
  double sig = 1e-300;
  for (int k = 0; k < K; k++) { sig = max(sig, fabs(R[k].C - T)); for (int q = 0; q < N; q++) sig = max(sig, fabs(R[k].G[q] * w[q])); }
  int nx = K + N;
  vector<double> c(nx, 0.0), Aub(2 * N * nx, 0.0), bub(2 * N, 0.0), Aeq(nx, 0.0), beq(1, 1.0), x;
  for (int k = 0; k < K; k++) c[k] = -(R[k].C - T) / sig;
  for (int q = 0; q < N; q++) c[K + q] = 1.0;
  for (int q = 0; q < N; q++) {
    for (int k = 0; k < K; k++) { double a = R[k].G[q] * w[q] / sig; Aub[(2 * q) * nx + k] = a; Aub[(2 * q + 1) * nx + k] = -a; }
    Aub[(2 * q) * nx + K + q] = -1; Aub[(2 * q + 1) * nx + K + q] = -1;
  }
  for (int k = 0; k < K; k++) Aeq[k] = 1;
  if (lp_solve(nx, c, 2 * N, Aub, bub, 1, Aeq, beq, x) != 0) return -1;
  double Ct = 0, Gt[N] = {0};
  for (int k = 0; k < K; k++) { Ct += x[k] * R[k].C; for (int q = 0; q < N; q++) Gt[q] += x[k] * R[k].G[q]; }
  double b = Ct; for (int q = 0; q < N; q++) b -= fabs(Gt[q]) * w[q];
  if (rowsOut) { *rowsOut = R; muOut->assign(x.begin(), x.begin() + K); }
  return b;
}
// Rigorous re-evaluation of the Lagrangian bound for multipliers mu over the box [lo, hi]:
// covrad^2 >= (sum mu_k row_k(s)) / sum mu_k, row_k(s) = C0 + G0.s - Del (exact for affine witnesses).
static bool lag_rig(const vector<RowW>& R, const vector<double>& mu, const Vec& lo, const Vec& hi) {
  double F0[N], w[N];
  for (int i = 0; i < N; i++) { F0[i] = 0.5 * (lo[i] + hi[i]); w[i] = up(max(hi[i] - F0[i], F0[i] - lo[i])); }
  double numC = 0, S = 0; I Gt[N]; for (int q = 0; q < N; q++) Gt[q] = iv(0);
  bool any = false;
  for (size_t k = 0; k < R.size(); k++) {
    double mk = mu[k];
    if (!(mk > 0)) continue;
    any = true;
    const RowW& r = R[k];
    double ext[2];
    for (int t = 0; t < 2; t++) { double s = 0; for (int q = 0; q < N; q++) if (r.A[t][q] != 0) s = up(s + up(fabs(r.A[t][q]) * w[q])); ext[t] = s; }
    // p0 - ext >= 0 is an exact comparison; p0 + ext <= 1 is exact when ext == 0 (edge/corner coordinate)
    for (int t = 0; t < 2; t++) if (!(r.p0[t] >= ext[t]) || (ext[t] == 0 ? r.p0[t] > 1 : up(r.p0[t] + ext[t]) > 1)) return false;
    auto linr = [&](int m, I& C, I* G) {
      I a0 = iv(r.p0[0]) - iv(F0[2 * m]), a1 = iv(r.p0[1]) - iv(F0[2 * m + 1]);
      C = sqr(a0) + sqr(a1);
      for (int q = 0; q < N; q++) {
        I b0 = (q == 2 * m) ? iv(r.A[0][q]) - iv(1) : iv(r.A[0][q]);
        I b1 = (q == 2 * m + 1) ? iv(r.A[1][q]) - iv(1) : iv(r.A[1][q]);
        G[q] = 2.0 * (a0 * b0 + a1 * b1);
      }
    };
    I C0, G0[N]; linr(r.own, C0, G0);
    double hiq0 = C0.hi; for (int q = 0; q < N; q++) hiq0 = up(hiq0 + up(mag(G0[q]) * w[q]));
    double Del = 0;
    for (int m = 0; m < P; m++) {
      if (m == r.own) continue;
      double far = 0;
      for (int t = 0; t < 2; t++) {
        I d = iv(r.p0[t]) - iv(F0[2 * m + t]);
        double g = dn(dn(absmin(d) - ext[t]) - w[2 * m + t]);
        g = max(0.0, g); far = dn(far + dn(g * g));
      }
      if (far >= hiq0) continue;
      I Cm, Gm[N]; linr(m, Cm, Gm);
      double sh = (C0 - Cm).hi;
      for (int q = 0; q < N; q++) sh = up(sh + up(mag(G0[q] - Gm[q]) * w[q]));
      Del = max(Del, sh);
    }
    double Clo = dn(C0.lo - Del);
    numC = dn(numC + dn(mk * Clo));
    for (int q = 0; q < N; q++) Gt[q] = Gt[q] + mk * G0[q];
    S = up(S + mk);
  }
  if (!any) return false;
  double pen = 0; for (int q = 0; q < N; q++) pen = up(pen + up(mag(Gt[q]) * w[q]));
  double blo = dn(numC - pen);
  return blo > up(TUP * S);
}

// ------------------------------------------------------------------ float radial screens (as loc8.cpp)
static bool contact_ok_f(int k, const double* c, const double* w) {
  ConEval o; con_eval(k, c, o);
  int idx[6]; int n = con_idx(k, idx);
  double wl[6], wn2 = 0;
  for (int a = 0; a < n; a++) { wl[a] = w[idx[a]]; wn2 += wl[a] * wl[a]; }
  double vr[2];
  for (int r = 0; r < 2; r++) { double s = 0; for (int a = 0; a < n; a++) s += fabs(o.jv[r][a]) * wl[a]; vr[r] = s * 1.1 + 25 * wn2; }
  char t = CONT[k];
  if (t != 'C') vr[(t == 'L' || t == 'R') ? 0 : 1] = 0.0;
  if (min(o.vv[0] - vr[0], o.vv[1] - vr[1]) < 0 || max(o.vv[0] + vr[0], o.vv[1] + vr[1]) > 1) return false;
  double s1 = 0, s2 = 0;
  for (int a = 0; a < n; a++) { s1 += fabs(o.g1[a]) * wl[a]; for (int b = 0; b < n; b++) s2 += fabs(o.g2[a][b]); }
  double ghi = o.g + s1 * 1.1 + 0.5 * s2 * wn2 * 1.5;
  for (int q = 0; q < P; q++) {
    if (in_fac(k, q)) continue;
    double gp = 0;
    for (int r = 0; r < 2; r++) { double g = max(0.0, fabs(o.vv[r] - c[2 * q + r]) - vr[r] - w[2 * q + r]); gp += g * g; }
    if (gp <= ghi) return false;
  }
  return true;
}
static bool witness_ok_f(const double* lo, const double* hi) {
  double c[N], w[N];
  for (int i = 0; i < N; i++) { c[i] = X0[i] + (lo[i] + hi[i]) / 2; w[i] = (hi[i] - lo[i]) / 2; }
  for (int k = 0; k < NCON; k++) if (!contact_ok_f(k, c, w)) return false;
  return true;
}
static void legit_f(const double* lo, const double* hi, bool* ok) {
  double c[N], w[N];
  for (int i = 0; i < N; i++) { c[i] = X0[i] + (lo[i] + hi[i]) / 2; w[i] = (hi[i] - lo[i]) / 2; }
  for (int k = 0; k < NCON; k++) ok[4 + k] = contact_ok_f(k, c, w);
  const double CP[4][2] = {{0, 0}, {1, 0}, {0, 1}, {1, 1}};
  for (int i = 0; i < 4; i++) {
    int o = i; ok[i] = true;
    double go0 = max(0.0, fabs(CP[i][0] - c[2 * o]) + w[2 * o]), go1 = max(0.0, fabs(CP[i][1] - c[2 * o + 1]) + w[2 * o + 1]);
    double ghi = go0 * go0 + go1 * go1;
    for (int q = 0; q < P; q++) {
      if (q == o) continue;
      double g0 = max(0.0, fabs(CP[i][0] - c[2 * q]) - w[2 * q]), g1 = max(0.0, fabs(CP[i][1] - c[2 * q + 1]) - w[2 * q + 1]);
      if (g0 * g0 + g1 * g1 <= ghi) { ok[i] = false; break; }
    }
  }
}
static double min_eig(const double Hin[N][N]) {
  double A[N][N]; memcpy(A, Hin, sizeof A);
  for (int sweep = 0; sweep < 60; sweep++) {
    double off = 0;
    for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) off += A[i][j] * A[i][j];
    if (off < 1e-30) break;
    for (int p = 0; p < N; p++) for (int q = p + 1; q < N; q++) {
      if (fabs(A[p][q]) < 1e-300) continue;
      double th = (A[q][q] - A[p][p]) / (2 * A[p][q]);
      double t = (th >= 0 ? 1 : -1) / (fabs(th) + sqrt(th * th + 1));
      double cs = 1 / sqrt(t * t + 1), sn = t * cs;
      for (int k = 0; k < N; k++) { double akp = A[k][p], akq = A[k][q]; A[k][p] = cs * akp - sn * akq; A[k][q] = sn * akp + cs * akq; }
      for (int k = 0; k < N; k++) { double apk = A[p][k], aqk = A[q][k]; A[p][k] = cs * apk - sn * aqk; A[q][k] = sn * apk + cs * aqk; }
    }
  }
  double m = A[0][0]; for (int i = 1; i < N; i++) m = min(m, A[i][i]);
  return m;
}
// coordinate descent for min over the box of lin.d + 1/2 d^T Hs d (Hs PSD); returns the minimizer in d
static void cd_min(const double* lin, const double Hs[N][N], const double* lo, const double* hi, double* d, double* Hd) {
  for (int i = 0; i < N; i++) d[i] = min(max(0.0, lo[i]), hi[i]);
  for (int i = 0; i < N; i++) { Hd[i] = 0; for (int j = 0; j < N; j++) Hd[i] += Hs[i][j] * d[j]; }
  for (int sweep = 0; sweep < 3000; sweep++) {
    double mx = 0;
    for (int i = 0; i < N; i++) {
      double gi = lin[i] + Hd[i], hii = Hs[i][i], ni;
      if (hii > 1e-300) ni = min(max(d[i] - gi / hii, lo[i]), hi[i]);
      else ni = gi > 0 ? lo[i] : (gi < 0 ? hi[i] : d[i]);
      double dl = ni - d[i];
      if (dl != 0) { for (int j = 0; j < N; j++) Hd[j] += Hs[j][i] * dl; d[i] = ni; mx = max(mx, fabs(dl)); }
    }
    if (mx < 1e-17) break;
  }
}
static double box_min_quad(const double* lin, const double Hq[N][N], const double* lo, const double* hi) {   // float
  double lmin = min_eig(Hq), s = max(0.0, -lmin + 1e-12);
  double Hs[N][N]; memcpy(Hs, Hq, sizeof Hs); for (int i = 0; i < N; i++) Hs[i][i] += s;
  double d[N], Hd[N]; cd_min(lin, Hs, lo, hi, d, Hd);
  double q = 0, corr = 0;
  for (int i = 0; i < N; i++) { q += lin[i] * d[i] + 0.5 * d[i] * Hd[i]; double gi = lin[i] + Hd[i]; corr += min(gi * (lo[i] - d[i]), gi * (hi[i] - d[i])); }
  double sh = 0; for (int i = 0; i < N; i++) sh += max(lo[i] * lo[i], hi[i] * hi[i]);
  return q + corr - 0.5 * s * sh;
}
// Rump-type PSD certificate: floating Cholesky of A - c I with c >= gamma_{n+1}/(1-gamma_{n+1}) tr(A)
// (computed diagonal rounded down) succeeds  ==>  A is positive semidefinite.
static bool psd_cert(const double A[N][N]) {
  double tr = 0; for (int i = 0; i < N; i++) tr = up(tr + fabs(A[i][i]));
  double c = up(1e-13 * (1 + tr));          // >> 17 u / (1 - 17 u) * tr = 1.9e-15 tr
  double Lm[N][N];
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) Lm[i][j] = A[i][j];
  for (int i = 0; i < N; i++) Lm[i][i] = dn(A[i][i] - c);
  for (int j = 0; j < N; j++) {
    double s = Lm[j][j];
    for (int k = 0; k < j; k++) s -= Lm[j][k] * Lm[j][k];
    if (!(s > 0)) return false;
    double d = sqrt(s); Lm[j][j] = d;
    for (int i = j + 1; i < N; i++) { double t = Lm[i][j]; for (int k = 0; k < j; k++) t -= Lm[i][k] * Lm[j][k]; Lm[i][j] = t / d; }
  }
  return true;
}
// rigorous lower bound of min over the box [lo, hi] of lin.d + 1/2 d^T M d (lin, M: exact doubles)
static double box_min_rig(const double* lin, const double M[N][N], const double* lo, const double* hi) {
  double mx = 0; for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) mx = max(mx, fabs(M[i][j]));
  double lmin = min_eig(M);
  double s = lmin > 1e-9 * (1 + mx) ? 0.0 : max(0.0, -lmin) + 1e-9 * (1 + mx);
  double Ms[N][N], si[N];
  for (int attempt = 0; attempt < 8; attempt++) {
    memcpy(Ms, M, sizeof Ms);
    for (int i = 0; i < N; i++) { Ms[i][i] = up(M[i][i] + s); si[i] = up(Ms[i][i] - M[i][i]); }
    if (psd_cert(Ms)) break;
    if (attempt == 7) return -1e300;
    s = 4 * s + 1e-9 * (1 + mx);
  }
  double d[N], Hd[N]; cd_min(lin, Ms, lo, hi, d, Hd);
  double q = 0, corr = 0, scale = 0, mm[N];
  for (int i = 0; i < N; i++) mm[i] = max(fabs(lo[i]), fabs(hi[i]));
  for (int i = 0; i < N; i++) {
    double Hdi = 0; for (int j = 0; j < N; j++) Hdi += Ms[i][j] * d[j];    // recompute (no drift)
    q += lin[i] * d[i] + 0.5 * d[i] * Hdi;
    double gi = lin[i] + Hdi; corr += min(gi * (lo[i] - d[i]), gi * (hi[i] - d[i]));
    scale += fabs(lin[i]) * mm[i]; for (int j = 0; j < N; j++) scale += fabs(Ms[i][j]) * mm[i] * mm[j];
  }
  // a-priori rounding pad: every term is a sum of <= 40 products of magnitude <= 3*scale; errors <= 40 u each
  double pad = up(1e-12 * (1 + 3 * scale));
  double sh = 0; for (int i = 0; i < N; i++) sh = up(sh + up(si[i] * up(mm[i] * mm[i])));
  return dn(dn(dn(q + corr) - pad) - up(0.5 * sh));
}
static bool kkt_radial(const Vec& mlo, const Vec& mhi) {     // float screen
  double lo[N], hi[N]; bool cont = true; double sup = 0;
  for (int i = 0; i < N; i++) { lo[i] = mlo[i] - X0[i]; hi[i] = mhi[i] - X0[i]; if (!(lo[i] <= 0 && hi[i] >= 0)) cont = false; sup = max(sup, max(-lo[i], hi[i])); }
  if (cont || sup > KCUBE) return false;
  double m[N]; for (int i = 0; i < N; i++) m[i] = max(fabs(lo[i]), fabs(hi[i]));
  double r2 = 0; for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) r2 += m[i] * AHM[i][j] * m[j];
  if (PADC * KH_SUP * sqrt(r2) / 3 >= 1) return false;
  return witness_ok_f(lo, hi);
}
typedef array<double, NK> Nu;
static bool radial_lp(const Vec& mlo, const Vec& mhi, vector<Nu>* cout_) {     // float screen; collects candidates
  double lo[N], hi[N]; bool cont = true; double sup = 0;
  for (int i = 0; i < N; i++) { lo[i] = mlo[i] - X0[i]; hi[i] = mhi[i] - X0[i]; if (!(lo[i] <= 0 && hi[i] >= 0)) cont = false; sup = max(sup, max(-lo[i], hi[i])); }
  if (cont || sup > RADMAX) return false;
  bool ok[NK]; legit_f(lo, hi, ok);
  bool allok = true; for (int k = 0; k < NK; k++) allok = allok && ok[k];
  double m2[N]; for (int i = 0; i < N; i++) m2[i] = max(lo[i] * lo[i], hi[i] * hi[i]);
  double Dk[NK][N] = {{0}}, pen[NK];
  for (int k = 0; k < NK; k++) {
    double r = 0; for (int i : SK[k]) r += m2[i];
    r = sqrt(r);
    for (int i : SK[k]) Dk[k][i] = PADC * KK[k] * r / 3;
    pen[k] = 0; for (int i = 0; i < N; i++) pen[k] += 0.5 * Dk[k][i] * m2[i];
  }
  vector<int> cols; for (int k = 0; k < NK; k++) if (ok[k]) cols.push_back(k);
  vector<Nu> cands; bool lpok = false; Nu nuLP; nuLP.fill(0);
  if (!cols.empty()) {
    int K = cols.size(), nx = K + N;
    double sig = 1e-300, Mi[N];
    for (int i = 0; i < N; i++) { double mj = 0; for (int k : cols) mj = max(mj, fabs(JM[k][i])); Mi[i] = mj * max(fabs(lo[i]), fabs(hi[i])); sig = max(sig, Mi[i]); }
    for (int k : cols) sig = max(sig, fabs(pen[k]));
    vector<double> c(nx, 0.0), Aub(2 * N * nx, 0.0), bub(2 * N, 0.0), Aeq(nx, 0.0), beq(1, 1.0), x;
    for (int a = 0; a < K; a++) c[a] = pen[cols[a]] / sig;
    for (int i = 0; i < N; i++) c[K + i] = -1.0;
    for (int i = 0; i < N; i++) for (int t = 0; t < 2; t++) {
      double e = t == 0 ? lo[i] : hi[i]; int r = 2 * i + t;
      for (int a = 0; a < K; a++) Aub[r * nx + a] = -JM[cols[a]][i] * e / sig;
      Aub[r * nx + K + i] = 1; bub[r] = Mi[i] / sig;
    }
    for (int a = 0; a < K; a++) Aeq[a] = 1;
    if (lp_solve(nx, c, 2 * N, Aub, bub, 1, Aeq, beq, x) == 0) { lpok = true; for (int a = 0; a < K; a++) nuLP[cols[a]] = x[a]; cands.push_back(nuLP); }
  }
  Nu mus; for (int k = 0; k < NK; k++) mus[k] = MUS[k];
  if (allok) cands.push_back(mus);
  if (allok && lpok) for (double t : {0.5, 0.25}) { Nu v; for (int k = 0; k < NK; k++) v[k] = t * nuLP[k] + (1 - t) * MUS[k]; cands.push_back(v); }
  if (cout_) for (auto& v : cands) cout_->push_back(v);
  for (auto& nu : cands) {
    double Hq[N][N] = {{0}}, lin[N] = {0};
    for (int k = 0; k < NK; k++) {
      if (nu[k] == 0) continue;
      for (int i = 0; i < N; i++) { lin[i] += JM[k][i] * nu[k]; for (int j = 0; j < N; j++) Hq[i][j] += nu[k] * HKm[k][i][j]; }
      for (int i = 0; i < N; i++) Hq[i][i] -= nu[k] * Dk[k][i];
    }
    if (box_min_quad(lin, Hq, lo, hi) > 0) return true;
  }
  return false;
}

// ------------------------------------------------------------------ rigorous radial leaf
// legitimacy of each contact as a covering witness over the MS-frame box [mlo, mhi] (interval MVF)
static void legit_rig(const Vec& mlo, const Vec& mhi, const bool* needk, bool* ok) {
  double c[N], w[N]; I X[N], XC[N];
  for (int i = 0; i < N; i++) { c[i] = 0.5 * (mlo[i] + mhi[i]); w[i] = up(max(mhi[i] - c[i], c[i] - mlo[i])); X[i] = iv2(mlo[i], mhi[i]); XC[i] = iv(c[i]); }
  for (int k = 0; k < NCON; k++) {
    ok[4 + k] = false;
    if (!needk[4 + k]) continue;
    J1Out B, C; contact_j1(k, X, B); contact_j1(k, XC, C);
    if (!B.ok || !C.ok) continue;
    I v[2]; double ghi;
    for (int r = 0; r < 3; r++) {
      double s = 0; for (int a = 0; a < B.n; a++) s = up(s + up(mag(B.g[r][a]) * w[B.idx[a]]));
      I mvf = {dn(C.v[r].lo - s), up(C.v[r].hi + s)};
      I nat = B.v[r];
      I e = {max(mvf.lo, nat.lo), min(mvf.hi, nat.hi)};
      if (r < 2) v[r] = e; else ghi = e.hi;
    }
    if (v[0].lo < 0 || v[1].lo < 0 || v[0].hi > 1 || v[1].hi > 1) continue;
    bool good = true;
    for (int q = 0; q < P && good; q++) {
      if (in_fac(k, q)) continue;
      double d2 = 0;
      for (int r = 0; r < 2; r++) {
        double g = max(0.0, max(dn(v[r].lo - mhi[2 * q + r]), dn(mlo[2 * q + r] - v[r].hi)));
        d2 = dn(d2 + dn(g * g));
      }
      if (!(d2 > ghi)) good = false;
    }
    ok[4 + k] = good;
  }
  const double CP[4][2] = {{0, 0}, {1, 0}, {0, 1}, {1, 1}};
  for (int i = 0; i < 4; i++) {
    int o = i; ok[i] = false;
    if (!needk[i]) continue;
    double gmax = 0;
    for (int r = 0; r < 2; r++) { double a = max(up(fabs(CP[i][r] - mlo[2 * o + r])), up(fabs(mhi[2 * o + r] - CP[i][r]))); gmax = up(gmax + up(a * a)); }
    bool good = true;
    for (int q = 0; q < P && good; q++) {
      if (q == o) continue;
      double d2 = 0;
      for (int r = 0; r < 2; r++) { double g = max(0.0, max(dn(mlo[2 * q + r] - CP[i][r]), dn(CP[i][r] - mhi[2 * q + r]))); d2 = dn(d2 + dn(g * g)); }
      if (!(d2 > gmax)) good = false;
    }
    ok[i] = good;
  }
}
// X ~ L^{-T} for H_mid = L L^T; certify X^T H_true X >= (1 - eps) I with H_true in the interval matrix H.
static bool hnorm_setup(const double Hm[N][N], const I H[N][N], double X[N][N], double eps) {
  double L[N][N] = {{0}};
  for (int j = 0; j < N; j++) {
    double s = Hm[j][j]; for (int k = 0; k < j; k++) s -= L[j][k] * L[j][k];
    if (!(s > 0)) return false;
    L[j][j] = sqrt(s);
    for (int i = j + 1; i < N; i++) { double t = Hm[i][j]; for (int k = 0; k < j; k++) t -= L[i][k] * L[j][k]; L[i][j] = t / L[j][j]; }
  }
  double Li[N][N] = {{0}};                       // L^{-1} (lower triangular)
  for (int c = 0; c < N; c++) for (int i = 0; i < N; i++) {
    double s = (i == c) ? 1.0 : 0.0; for (int k = c; k < i; k++) s -= L[i][k] * Li[k][c];
    Li[i][c] = s / L[i][i];
  }
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) X[i][j] = Li[j][i];   // X = L^{-T}
  // E = X^T Hm X (float) and an a-priori bound on |E_exact(H_true) - E|: rounding (<= 40 u |X|^T|Hm||X|) + |X|^T rad |X|
  double E[N][N], B[N][N], AX[N][N], ARX[N][N];
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
    double s = 0, sa = 0, sr = 0;
    for (int k = 0; k < N; k++) { s += Hm[i][k] * X[k][j]; sa += fabs(Hm[i][k]) * fabs(X[k][j]); sr += up(max(H[i][k].hi - Hm[i][k], Hm[i][k] - H[i][k].lo)) * fabs(X[k][j]); }
    B[i][j] = s; AX[i][j] = sa; ARX[i][j] = sr;
  }
  double err = 0;
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
    double s = 0, sa = 0, sr = 0;
    for (int k = 0; k < N; k++) { s += X[k][i] * B[k][j]; sa += fabs(X[k][i]) * AX[k][j]; sr += fabs(X[k][i]) * ARX[k][j]; }
    E[i][j] = s; err = max(err, 1e-13 * sa + 1.0001 * sr);
  }
  // E_exact >= E - err*N*I (Gershgorin on the error matrix); certify E - (1 - eps + N err) I PSD
  double A[N][N]; memcpy(A, E, sizeof A);
  double sh = up(1 - eps + up(N * up(err)));
  for (int i = 0; i < N; i++) A[i][i] = dn(E[i][i] - sh);
  return psd_cert(A);
}
// Frobenius bound of the transformed tensor: ||T_mid x X||_F + ||T_rad x |X|||_F (+ rounding pad)
static thread_local bool THN_DBG = false;
static double tensor_hnorm(const I T[N][N][N], const double X[N][N]) {
  static thread_local double A[N][N][N], B[N][N][N];
  double res = 0;
  for (int part = 0; part < 2; part++) {
    for (int a = 0; a < N; a++) for (int j = 0; j < N; j++) for (int l = 0; l < N; l++) {
      double s = 0;
      for (int i = 0; i < N; i++) {
        double t = part == 0 ? 0.5 * (T[i][j][l].lo + T[i][j][l].hi) : max(T[i][j][l].hi - 0.5 * (T[i][j][l].lo + T[i][j][l].hi), 0.5 * (T[i][j][l].lo + T[i][j][l].hi) - T[i][j][l].lo);
        if (t != 0) s += (part == 0 ? X[i][a] : fabs(X[i][a])) * t;
      }
      A[a][j][l] = s;
    }
    for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) for (int l = 0; l < N; l++) {
      double s = 0; for (int j = 0; j < N; j++) s += (part == 0 ? X[j][b] : fabs(X[j][b])) * A[a][j][l]; B[a][b][l] = s;
    }
    double f = 0, fa = 0;
    for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) for (int c = 0; c < N; c++) {
      double s = 0, sa = 0; for (int l = 0; l < N; l++) { s += (part == 0 ? X[l][c] : fabs(X[l][c])) * B[a][b][l]; sa += fabs(X[l][c]) * fabs(B[a][b][l]); }
      f += s * s; fa += sa;
    }
    // rounding: each entry has relative-to-|.| error <= 50 u; the Frobenius norm of the error <= 1e-12 * sum|.|
    res = up(res + up(up(sqrt(f)) * (1 + 1e-12) + 1e-12 * fa + (part == 1 ? 1e-12 * fa : 0)));
    if (THN_DBG) {
      double fo = 0; for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) for (int l = 0; l < N; l++) { double t = part == 0 ? 0.5 * (T[i][j][l].lo + T[i][j][l].hi) : 0.5 * (T[i][j][l].hi - T[i][j][l].lo); fo += t * t; }
      double xf = 0; for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) xf += X[i][j] * X[i][j];
      fprintf(stderr, "  hnorm part %d frob-transformed %.2f  frob-original %.3f  ||X||_F %.2f\n", part, sqrt(f), sqrt(fo), sqrt(xf));
    }
  }
  return res;
}
static atomic<long> RADRIG_CALLS(0), RADRIG_OK(0);
static atomic<long> RADV[3];    // passes by variant: 0 H-relative, 1 diagonal, 2 isotropic
// spectral bound of the H-normalized cubic form: |T[d,d,d]| <= K |u|^3, u = X^{-1} d, with
// K >= ||(T x X)_(1)||_2 (unfolding 16 x 256) for the midpoint tensor plus ||rad x |X|||_F.
static double cubic_hbound(const I T[N][N][N], const double X[N][N]) {
  static thread_local double A[N][N][N], B[N][N][N], C[N][N][N];
  double res = 0, fabs_tot = 0;
  for (int part = 0; part < 2; part++) {
    for (int a = 0; a < N; a++) for (int j = 0; j < N; j++) for (int l = 0; l < N; l++) {
      double s = 0;
      for (int i = 0; i < N; i++) {
        double mid = 0.5 * (T[i][j][l].lo + T[i][j][l].hi);
        double t = part == 0 ? mid : up(max(T[i][j][l].hi - mid, mid - T[i][j][l].lo));
        if (t != 0) s += (part == 0 ? X[i][a] : fabs(X[i][a])) * t;
      }
      A[a][j][l] = s;
    }
    for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) for (int l = 0; l < N; l++) {
      double s = 0; for (int j = 0; j < N; j++) s += (part == 0 ? X[j][b] : fabs(X[j][b])) * A[a][j][l]; B[a][b][l] = s;
    }
    for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) for (int c = 0; c < N; c++) {
      double s = 0; for (int l = 0; l < N; l++) s += (part == 0 ? X[l][c] : fabs(X[l][c])) * B[a][b][l]; C[a][b][c] = s;
    }
    if (part == 1) {    // radius part: Frobenius, rounded generously
      double f = 0; for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) for (int c = 0; c < N; c++) f += C[a][b][c] * C[a][b][c];
      res = up(res + up(up(sqrt(f)) * (1 + 1e-9)));
      continue;
    }
    double G[N][N], ga = 0;
    for (int a = 0; a < N; a++) for (int b = a; b < N; b++) {
      double s = 0, sa = 0; for (int j = 0; j < N; j++) for (int l = 0; l < N; l++) { s += C[a][j][l] * C[b][j][l]; sa += fabs(C[a][j][l] * C[b][j][l]); }
      G[a][b] = G[b][a] = s; ga = max(ga, sa);
    }
    for (int a = 0; a < N; a++) for (int j = 0; j < N; j++) for (int l = 0; l < N; l++) fabs_tot += fabs(C[a][j][l]);
    double Gm[N][N]; for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) Gm[a][b] = -G[a][b];
    double lmax = -min_eig(Gm);
    // c I - G PSD certifies lambda_max(G) <= c; pads cover the float error of C and G (<= 1e-11 relative)
    double c = up(lmax * (1 + 1e-8) + 1e-10 * (1 + ga));
    double Dm[N][N]; for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) Dm[a][b] = (a == b ? c : 0) - G[a][b];
    for (int a = 0; a < N; a++) Dm[a][a] = dn(c - G[a][a]);
    int tries = 0;
    while (!psd_cert(Dm) && tries < 6) { c = up(c * 1.01 + 1e-9 * (1 + ga)); for (int a = 0; a < N; a++) Dm[a][a] = dn(c - G[a][a]); tries++; }
    if (tries >= 6) return 1e300;
    res = up(res + up(up(sqrt(c)) + 1e-9 * fabs_tot));
  }
  return res;
}
// MUS-candidate data cached at start-up
static bool MU_HOK = false; static double MU_X[N][N], MU_K0 = 0;
static bool radial_rig(const Vec& mlo, const Vec& mhi, const vector<Nu>& cands) {
  RADRIG_CALLS++;
  static bool dbg = getenv("RADDBG") != nullptr;
  double lo[N], hi[N], m[N], sup = 0; bool cont = true;
  for (int i = 0; i < N; i++) {
    lo[i] = dn(mlo[i] - X0[i]); hi[i] = up(mhi[i] - X0[i]);
    if (!(lo[i] <= 0 && hi[i] >= 0)) cont = false;
    m[i] = max(fabs(lo[i]), fabs(hi[i])); sup = max(sup, m[i]);
  }
  if (cont) return false;
  int tier = sup <= RQT[0] ? 0 : (sup <= RQT[1] ? 1 : -1);
  if (tier < 0) return false;
  bool needk[NK] = {false};
  for (auto& nu : cands) for (int k = 0; k < NK; k++) if (nu[k] > 0) needk[k] = true;
  bool ok[NK]; legit_rig(mlo, mhi, needk, ok);
  static thread_local I Tn[N][N][N];
  for (size_t ci = 0; ci < cands.size(); ci++) {
    const Nu& nu = cands[ci];
    bool usable = true;
    for (int k = 0; k < NK; k++) if (nu[k] > 0 && !ok[k]) usable = false;
    if (!usable) { if (dbg) fprintf(stderr, "RAD illegit cand %zu\n", ci); continue; }
    bool ismu = true; for (int k = 0; k < NK; k++) ismu = ismu && nu[k] == MUS[k];
    I c0 = iv(0), lin[N], H[N][N];
    for (int i = 0; i < N; i++) { lin[i] = iv(0); for (int j = 0; j < N; j++) H[i][j] = iv(0); }
    memset(Tn, 0, sizeof Tn);
    double P[N] = {0};
    for (int k = 0; k < NK; k++) {
      if (!(nu[k] > 0)) continue;
      I nk = iv(nu[k]);
      c0 = c0 + nk * (G0I[k] - R2I);
      for (int i = 0; i < N; i++) { if (!isz(JI[k][i])) lin[i] = lin[i] + nk * JI[k][i]; for (int j = 0; j < N; j++) if (!isz(HI[k][i][j])) H[i][j] = H[i][j] + nk * HI[k][i][j]; }
      if (k < 4) continue;                       // corners: exact quadratics
      const T3Out& o = T0X[k - 4]; int n = o.n;
      for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) for (int e = 0; e < n; e++) {
        I& dst = Tn[o.idx[a]][o.idx[b]][o.idx[e]]; dst = dst + nk * o.t[a][b][e];
      }
      // fourth-order remainder (1/24) Q[|d|^4] <= 1/2 sum_i P_i d_i^2, P_i = (1/12) sum_{b,c,e} Q_{i b c e} m_c m_e
      const vector<double>& Q = Q4[tier][k - 4]; int ee = 0;
      for (int a = 0; a < n; a++) {
        double s = 0;
        for (int b2 = 0; b2 < n; b2++) for (int c = 0; c < n; c++) for (int e = 0; e < n; e++) s = up(s + up(Q[((a * n + b2) * n + c) * n + e] * up(m[o.idx[c]] * m[o.idx[e]])));
        P[o.idx[a]] = up(P[o.idx[a]] + up(nu[k] * up(s / 12)));
        ee++;
      }
    }
    double lmid[N], Hmid[N][N], radc = 0;
    for (int i = 0; i < N; i++) {
      lmid[i] = 0.5 * (lin[i].lo + lin[i].hi);
      radc = up(radc + up(up(max(lin[i].hi - lmid[i], lmid[i] - lin[i].lo)) * m[i]));
      for (int j = 0; j < N; j++) {
        Hmid[i][j] = 0.5 * (H[i][j].lo + H[i][j].hi);
        double rad = up(max(H[i][j].hi - Hmid[i][j], Hmid[i][j] - H[i][j].lo));
        radc = up(radc + up(0.5 * up(rad * up(m[i] * m[j]))));
      }
    }
    double base = dn(c0.lo - radc);
    // variant 0: cubic relative to H (needs H PD): (1/6)|T0[d,d,d]| <= 1/2 kappa d^T H_true d
    {
      double Xl[N][N], K0 = 0; bool hok;
      const double eps = 0.02;
      if (ismu && MU_HOK) { memcpy(Xl, MU_X, sizeof Xl); K0 = MU_K0; hok = true; }
      else { hok = hnorm_setup(Hmid, H, Xl, eps); if (hok) K0 = cubic_hbound(Tn, Xl); }
      if (hok && K0 < 1e299) {
        double rH2 = 0;
        for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) rH2 = up(rH2 + up(up(fabs(Hmid[i][j]) + up(max(H[i][j].hi - Hmid[i][j], Hmid[i][j] - H[i][j].lo))) * up(m[i] * m[j])));
        double umax = up(sqrt(up(rH2 / dn(1 - eps))));
        double kappa = up(up(K0 * umax) / dn(3 * dn(1 - eps)));
        if (kappa < 1) {
          double M[N][N], extra = 0;
          for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
            M[i][j] = (1 - kappa) * Hmid[i][j];
            extra = up(extra + up(up(2e-16 * fabs(Hmid[i][j])) * up(m[i] * m[j])));
          }
          for (int i = 0; i < N; i++) M[i][i] = dn(M[i][i] - P[i]);
          double v = box_min_rig(lmid, M, lo, hi);
          double tot = dn(dn(base - up(0.5 * extra)) + v);
          if (dbg) fprintf(stderr, "RAD cand %zu H: sup %.4f kappa %.3f K0 %.1f umax %.4f Pmax %.3g v %.3e tot %.3e\n", ci, sup, kappa, K0, umax, *max_element(P, P + N), v, tot);
          if (tot > 0) { RADRIG_OK++; RADV[0]++; LAST_CI = (int)ci; LAST_VAR = 0; return true; }
        } else if (dbg) fprintf(stderr, "RAD cand %zu H: sup %.4f kappa %.3f >= 1 (K0 %.1f umax %.4f)\n", ci, sup, kappa, K0, umax);
      }
    }
    // variants 1, 2: diagonal / isotropic penalties from |T0| (point tensor, tight) plus P
    double rdiag[N], fro = 0, mn = 0;
    for (int i = 0; i < N; i++) {
      double s = 0;
      for (int j = 0; j < N; j++) for (int l = 0; l < N; l++) { double t = mag(Tn[i][j][l]); if (t != 0) { s = up(s + up(t * m[l])); fro = up(fro + up(t * t)); } }
      rdiag[i] = up(s / 3); mn = up(mn + up(m[i] * m[i]));
    }
    double riso = up(up(sqrt(fro)) * up(sqrt(mn)) / 3);
    for (int variant = 1; variant <= 2; variant++) {
      double M[N][N]; memcpy(M, Hmid, sizeof M);
      for (int i = 0; i < N; i++) M[i][i] = dn(Hmid[i][i] - up((variant == 1 ? rdiag[i] : riso) + P[i]));
      double v = box_min_rig(lmid, M, lo, hi);
      double tot = dn(base + v);
      if (tot > 0) { RADRIG_OK++; RADV[variant]++; LAST_CI = (int)ci; LAST_VAR = variant; return true; }
      if (dbg) fprintf(stderr, "RAD cand %zu var %d: v %.3e\n", ci, variant, v);
    }
  }
  return false;
}
static void init_mu_cache() {
  I H[N][N]; double Hmid[N][N];
  static I Tn[N][N][N]; memset(Tn, 0, sizeof Tn);
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) H[i][j] = iv(0);
  for (int k = 0; k < NK; k++) {
    if (!(MUS[k] > 0)) continue;
    I nk = iv(MUS[k]);
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) if (!isz(HI[k][i][j])) H[i][j] = H[i][j] + nk * HI[k][i][j];
    if (k < 4) continue;
    const T3Out& o = T0X[k - 4];
    for (int a = 0; a < o.n; a++) for (int b = 0; b < o.n; b++) for (int e = 0; e < o.n; e++) { I& d = Tn[o.idx[a]][o.idx[b]][o.idx[e]]; d = d + nk * o.t[a][b][e]; }
  }
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) Hmid[i][j] = 0.5 * (H[i][j].lo + H[i][j].hi);
  MU_HOK = hnorm_setup(Hmid, H, MU_X, 0.02);
  if (MU_HOK) MU_K0 = cubic_hbound(Tn, MU_X);
  fprintf(stderr, "KKT multipliers: H-normalization certified %d, cubic spectral bound K0 = %.3f\n", (int)MU_HOK, MU_K0);
}
static void to_ms(const Vec& lo, const Vec& hi, const Acc& e, Vec& mlo, Vec& mhi) {
  for (int k = 0; k < P; k++) {
    double xl = lo[2 * k], xh = hi[2 * k], yl = lo[2 * k + 1], yh = hi[2 * k + 1];
    if (e.s & 4) { double a = 1 - yh, b = 1 - yl; yl = a; yh = b; }
    if (e.s & 2) { double a = 1 - xh, b = 1 - xl; xl = a; xh = b; }
    if (e.s & 1) { swap(xl, yl); swap(xh, yh); }
    int m = e.perm[k]; mlo[2 * m] = xl; mhi[2 * m] = xh; mlo[2 * m + 1] = yl; mhi[2 * m + 1] = yh;
  }
}
// NOTE (rigor of to_ms): 1 - y is computed in floating point; to keep the mapped box a superset of the
// true image, the mapped bounds are widened by one rounding step when a reflection is applied.
static void to_ms_rig(const Vec& lo, const Vec& hi, const Acc& e, Vec& mlo, Vec& mhi) {
  to_ms(lo, hi, e, mlo, mhi);
  if (e.s & 6) for (int i = 0; i < N; i++) { mlo[i] = dn(mlo[i]); mhi[i] = up(mhi[i]); }
}
static atomic<long> SCREEN_OK(0);
static bool nf_leaf(const Vec& lo, const Vec& hi) {
  for (auto& e : ACC) {
    double d = 0; for (int i = 0; i < N; i++) d = max(d, max(fabs(lo[i] - e.cen[i]), fabs(hi[i] - e.cen[i])));
    if (d > NFR) continue;
    Vec mlo, mhi; to_ms(lo, hi, e, mlo, mhi);
    vector<Nu> cands;
    bool f1 = kkt_radial(mlo, mhi);
    bool f2 = OPT_RLP ? radial_lp(mlo, mhi, &cands) : false;
    if (!OPT_RIG) { if (f1 || f2) return true; continue; }
    if (!f1 && !f2) continue;
    SCREEN_OK++;
    Nu mus; for (int k = 0; k < NK; k++) mus[k] = MUS[k];
    cands.insert(cands.begin(), mus);
    Vec rlo, rhi; to_ms_rig(lo, hi, e, rlo, rhi);
    if (radial_rig(rlo, rhi, cands)) {
      if (QDUMP) {
        lock_guard<mutex> g(QDUMPM);
        fprintf(QDUMP, "%d %d %d %d", (int)(&e - &ACC[0]), LAST_CI, LAST_VAR, (int)(cands[LAST_CI] == mus));
        for (int i = 0; i < N; i++) fprintf(QDUMP, " %.17g", rlo[i]);
        for (int i = 0; i < N; i++) fprintf(QDUMP, " %.17g", rhi[i]);
        for (int k = 0; k < NK; k++) fprintf(QDUMP, " %.17g", cands[LAST_CI][k]);
        fprintf(QDUMP, "\n"); fflush(QDUMP);
      }
      return true;
    }
  }
  return false;
}

// ------------------------------------------------------------------ node test
struct NT { bool excl; char why; Vec lo, hi; };
static atomic<long> LAG_FLOAT(0), LAG_RIG(0);
// contraction of facility box f to the disk of radius TAU around point (px, py) (sound, outward)
static inline void disk_bounds(double px, double py, double x0, double x1, double y0, double y1, double& nx0, double& nx1, double& ny0, double& ny1, bool rig) {
  double dym = max(0.0, max(y0 - py, py - y1)), dxm = max(0.0, max(x0 - px, px - x1));
  if (!rig) {
    double rx = sqrt(max(0.0, L2 - dym * dym)), ry = sqrt(max(0.0, L2 - dxm * dxm));
    nx0 = px - rx; nx1 = px + rx; ny0 = py - ry; ny1 = py + ry; return;
  }
  dym = dn(dym); dxm = dn(dxm); dym = max(0.0, dym); dxm = max(0.0, dxm);
  double rx = up(sqrt(max(0.0, up(TUP - dn(dym * dym))))), ry = up(sqrt(max(0.0, up(TUP - dn(dxm * dxm)))));
  nx0 = dn(px - rx); nx1 = up(px + rx); ny0 = dn(py - ry); ny1 = up(py + ry);
}
static NT node_test(Vec lo, Vec hi) {
  vector<Pt> S; S.reserve(8000);
  vector<int> cnt, own;
  const double TC = OPT_RIG ? TCOV : L2;
  for (int rnd = 0; rnd < 12; rnd++) {
    bool changed = false;
    if (OPT_ANCH) {
      for (int k = 0; k < 7; k++) {
        double ax = ANCH[k][0], ay = ANCH[k][1], x0 = lo[2 * k], x1 = hi[2 * k], y0 = lo[2 * k + 1], y1 = hi[2 * k + 1];
        double dxm = max(0.0, max(x0 - ax, ax - x1)), dym = max(0.0, max(y0 - ay, ay - y1));
        if (dxm * dxm + dym * dym > TC) return {true, 'N', lo, hi};
        double nb[4]; disk_bounds(ax, ay, x0, x1, y0, y1, nb[0], nb[1], nb[2], nb[3], OPT_RIG);
        nb[0] = max(x0, nb[0]); nb[1] = min(x1, nb[1]); nb[2] = max(y0, nb[2]); nb[3] = min(y1, nb[3]);
        double old[4] = {x0, x1, y0, y1}, wx = x1 - x0, wy = y1 - y0;
        for (int j = 0; j < 4; j++) if (fabs(nb[j] - old[j]) >= max(1e-7, 0.02 * (j < 2 ? wx : wy))) {
          changed = true;
          if (j == 0) lo[2 * k] = nb[0];
          if (j == 1) hi[2 * k] = nb[1];
          if (j == 2) lo[2 * k + 1] = nb[2];
          if (j == 3) hi[2 * k + 1] = nb[3];
        }
      }
    }
    samples(lo, hi, S); int n = S.size();
    cnt.assign(n, 0); own.assign(n, -1);
    for (int s = 0; s < n; s++) {
      for (int f = 0; f < P; f++) if (md2(S[s], lo, hi, f) <= TC) { cnt[s]++; own[s] = f; }
      if (cnt[s] == 0) return {true, 'W', lo, hi};
    }
    for (int fac = 0; fac < P; fac++) {
      double x0 = lo[2 * fac], x1 = hi[2 * fac], y0 = lo[2 * fac + 1], y1 = hi[2 * fac + 1];
      double nb[4] = {x0, x1, y0, y1}; bool any = false;
      double mxl = -1e300, mnh = 1e300, myl = -1e300, myh = 1e300; int am[4] = {-1, -1, -1, -1};
      const double LL = OPT_RIG ? TUP : L2;
      for (int s = 0; s < n; s++) {          // float pass: locate the extreme sample for each side
        if (cnt[s] != 1 || own[s] != fac) continue;
        any = true;
        double px = S[s].x, py = S[s].y;
        double dym = max(0.0, max(y0 - py, py - y1)), dxm = max(0.0, max(x0 - px, px - x1));
        double rx = sqrt(max(0.0, LL - dym * dym)), ry = sqrt(max(0.0, LL - dxm * dxm));
        if (px - rx > mxl) { mxl = px - rx; am[0] = s; }
        if (px + rx < mnh) { mnh = px + rx; am[1] = s; }
        if (py - ry > myl) { myl = py - ry; am[2] = s; }
        if (py + ry < myh) { myh = py + ry; am[3] = s; }
      }
      if (!any) continue;
      if (OPT_RIG) {                          // rigorous bound from each extreme sample (any single sample's bound is valid)
        double a0, a1, b0, b1;
        disk_bounds(S[am[0]].x, S[am[0]].y, x0, x1, y0, y1, a0, a1, b0, b1, true); mxl = a0;
        disk_bounds(S[am[1]].x, S[am[1]].y, x0, x1, y0, y1, a0, a1, b0, b1, true); mnh = a1;
        disk_bounds(S[am[2]].x, S[am[2]].y, x0, x1, y0, y1, a0, a1, b0, b1, true); myl = b0;
        disk_bounds(S[am[3]].x, S[am[3]].y, x0, x1, y0, y1, a0, a1, b0, b1, true); myh = b1;
      }
      nb[0] = max(x0, mxl); nb[1] = min(x1, mnh); nb[2] = max(y0, myl); nb[3] = min(y1, myh);
      double old[4] = {x0, x1, y0, y1}, wx = x1 - x0, wy = y1 - y0;
      for (int k = 0; k < 4; k++) {
        double w = k < 2 ? wx : wy;
        if (fabs(nb[k] - old[k]) >= max(1e-7, 0.02 * w)) {
          changed = true;
          if (k == 0) lo[2 * fac] = nb[0];
          if (k == 1) hi[2 * fac] = nb[1];
          if (k == 2) lo[2 * fac + 1] = nb[2];
          if (k == 3) hi[2 * fac + 1] = nb[3];
        }
      }
      if (lo[2 * fac] > hi[2 * fac] || lo[2 * fac + 1] > hi[2 * fac + 1]) return {true, 'E', lo, hi};
    }
    if (!changed) break;
  }
  if (OPT_LAG) {
    double c[N], w[N]; for (int i = 0; i < N; i++) { c[i] = (lo[i] + hi[i]) / 2; w[i] = (hi[i] - lo[i]) / 2; }
    vector<RowW> R; vector<double> mu;
    double lb = leaf_bound(c, w, OPT_RIG ? TUP : L2, OPT_RIG ? &R : nullptr, &mu);
    if (lb > (OPT_RIG ? TUP : L2)) {
      if (!OPT_RIG) return {true, 'G', lo, hi};
      LAG_FLOAT++;
      if (lag_rig(R, mu, lo, hi)) { LAG_RIG++; return {true, 'G', lo, hi}; }
    }
  }
  if (OPT_NF && !ACC.empty() && nf_leaf(lo, hi)) return {true, 'Q', lo, hi};
  return {false, 'S', lo, hi};
}
static bool accepted(const Vec& lo, const Vec& hi) {
  for (auto& e : ACC) {
    bool in = true;
    for (int i = 0; i < N && in; i++) in = lo[i] >= e.lo[i] && hi[i] <= e.hi[i];
    if (in) return true;
  }
  return false;
}
static bool acc_cut(const Vec& lo, const Vec& hi, int& q, double& v) {
  vector<pair<Vec, Vec>> boxes;
  for (auto& e : ACC) boxes.push_back({e.lo, e.hi});
  for (auto& e : ACC) for (double r : NFCUT) { Vec a, b; for (int i = 0; i < N; i++) { a[i] = e.cen[i] - r; b[i] = e.cen[i] + r; } boxes.push_back({a, b}); }
  bool found = false; double bw = 0;
  for (auto& ab : boxes) {
    const Vec &a = ab.first, &b = ab.second; bool ov = true;
    for (int i = 0; i < N && ov; i++) ov = hi[i] > a[i] && lo[i] < b[i];
    if (!ov) continue;
    for (int i = 0; i < N; i++) for (double vv : {a[i], b[i]})
      if (lo[i] < vv && vv < hi[i] && (!found || hi[i] - lo[i] > bw)) { found = true; bw = hi[i] - lo[i]; q = i; v = vv; }
  }
  return found;
}
struct Child { Vec lo, hi; bool has; NT r; };
static int LOOKK = 6; static double WFRAC = 0.0;
static void split_box(const Vec& lo, const Vec& hi, int mode, Child& c1, Child& c2) {
  int q; double m; c1.has = c2.has = false;
  if (!ACC.empty() && acc_cut(lo, hi, q, m)) {
  } else if (mode == 1) {
    int ord[N]; for (int i = 0; i < N; i++) ord[i] = i;
    stable_sort(ord, ord + N, [&](int a, int b) { return (hi[a] - lo[a]) > (hi[b] - lo[b]); });
    double wmax = hi[ord[0]] - lo[ord[0]];
    bool have = false; int bsc = -1; double bvol = 0; int bq = 0; double bm = 0; NT br1, br2;
    for (int t = 0; t < LOOKK; t++) {
      int qq = ord[t]; double mm = (lo[qq] + hi[qq]) / 2;
      if (t > 0 && hi[qq] - lo[qq] < WFRAC * wmax) break;
      Vec h1 = hi, l2 = lo; h1[qq] = mm; l2[qq] = mm;
      NT r1 = node_test(lo, h1), r2 = node_test(l2, hi);
      int sc = (int)r1.excl + (int)r2.excl; double vol = 0;
      for (int i = 0; i < N; i++) vol += log(max(r1.hi[i] - r1.lo[i], 1e-300)) + log(max(r2.hi[i] - r2.lo[i], 1e-300));
      if (!have || sc > bsc || (sc == bsc && -vol > -bvol)) { have = true; bsc = sc; bvol = vol; bq = qq; bm = mm; br1 = r1; br2 = r2; }
    }
    q = bq; m = bm;
    c1.lo = lo; c1.hi = hi; c1.hi[q] = m; c2.lo = lo; c2.lo[q] = m; c2.hi = hi;
    c1.has = c2.has = true; c1.r = br1; c2.r = br2; return;
  } else {
    q = 0; for (int i = 1; i < N; i++) if (hi[i] - lo[i] > hi[q] - lo[q]) q = i;
    m = (lo[q] + hi[q]) / 2;
  }
  c1.lo = lo; c1.hi = hi; c1.hi[q] = m; c2.lo = lo; c2.lo[q] = m; c2.hi = hi;
}

// ------------------------------------------------------------------ soundness sampling
static atomic<long> VCHK(0), VBAD(0), VNEAR(0);
static mutex VM;
static double covrad_lb(const double* F) {
  double best = 0;
  for (auto& e : CT) {
    double px, py;
    if (!vert(e, F, px, py)) continue;
    if (px < -1e-9 || px > 1 + 1e-9 || py < -1e-9 || py > 1 + 1e-9) continue;
    px = clip01(px); py = clip01(py);
    double dm = 1e300;
    for (int m = 0; m < P; m++) dm = min(dm, (px - F[2 * m]) * (px - F[2 * m]) + (py - F[2 * m + 1]) * (py - F[2 * m + 1]));
    best = max(best, dm);
  }
  return sqrt(best);
}
static void verify_node(const Vec& lo, const Vec& hi, const NT& r, mt19937_64& rng) {
  uniform_real_distribution<double> U(0, 1);
  for (int t = 0; t < KVER; t++) {
    double F[N]; bool inC = true;
    for (int i = 0; i < N; i++) { F[i] = lo[i] + U(rng) * (hi[i] - lo[i]); inC = inC && F[i] >= r.lo[i] && F[i] <= r.hi[i]; }
    if (!r.excl && inC) continue;               // not claimed: still in the contracted box
    bool aviol = false;
    if (OPT_ANCH) for (int k = 0; k < 7; k++) {
      double dx = F[2 * k] - ANCH[k][0], dy = F[2 * k + 1] - ANCH[k][1];
      if (dx * dx + dy * dy > TAU * TAU * (1 + 1e-12)) aviol = true;
    }
    if (aviol) { VCHK++; continue; }
    double thr = r.why == 'Q' ? Lthr : TAU;
    double cr = covrad_lb(F); VCHK++;
    if (cr <= thr) {
      if (cr < thr - 1e-12) {
        VBAD++; lock_guard<mutex> g(VM);
        fprintf(stderr, "VERIFY VIOLATION why=%c covrad=%.17g thr=%.17g F=", r.why, cr, thr);
        for (int i = 0; i < N; i++) fprintf(stderr, " %.17g", F[i]);
        fprintf(stderr, "\n");
      } else VNEAR++;
    }
  }
}

// ------------------------------------------------------------------ tree solve and drivers
struct Stats { long nodes = 0, W = 0, E = 0, G = 0, Q = 0, A = 0, Nn = 0, open = 0; int capped = 0, maxd = 0; double sec = 0; };
static void solve(const Vec& lo0, const Vec& hi0, long cap, double tlim, int mode, Stats& st, int sid) {
  auto t0 = chrono::steady_clock::now();
  string trace;
  mt19937_64 rng(1234567 + sid); uniform_real_distribution<double> U(0, 1);
  struct It { Child c; int d; };
  vector<It> stack; Child root; root.lo = lo0; root.hi = hi0; root.has = false; stack.push_back({root, 0});
  while (!stack.empty()) {
    It it = stack.back(); stack.pop_back(); st.nodes++; st.maxd = max(st.maxd, it.d);
    if (sid >= 0 && st.nodes % 200000 == 0) {
      printf("PROG i=%d nodes %ld open %zu maxd %d sec %.0f\n", sid, st.nodes, stack.size(), st.maxd, chrono::duration<double>(chrono::steady_clock::now() - t0).count());
      fflush(stdout);
    }
    if ((cap > 0 && st.nodes > cap) || ((st.nodes & 63) == 0 && chrono::duration<double>(chrono::steady_clock::now() - t0).count() > tlim)) {
      st.capped = 1; st.open = stack.size() + 1; break;
    }
    if (!ACC.empty() && accepted(it.c.lo, it.c.hi)) { st.A++; if (TRACEF) trace += "A "; continue; }
    NT r = it.c.has ? it.c.r : node_test(it.c.lo, it.c.hi);
    if (PVER > 0 && U(rng) < PVER) verify_node(it.c.lo, it.c.hi, r, rng);
    if (r.excl) {
      if (r.why == 'W') st.W++; else if (r.why == 'E') st.E++; else if (r.why == 'G') st.G++; else if (r.why == 'N') st.Nn++; else st.Q++;
      if (TRACEF) { trace += r.why; trace += ' '; }
      continue;
    }
    if (it.d > 400) { st.capped = 1; st.open = stack.size() + 1; fprintf(stderr, "DEPTH\n"); break; }
    Child a, b; split_box(r.lo, r.hi, mode, a, b);
    if (TRACEF) {
      int q = 0; double v = 0;
      for (int i = 0; i < N; i++) if (a.hi[i] != r.hi[i]) { q = i; v = a.hi[i]; }
      char buf[64]; snprintf(buf, sizeof buf, "S%d:%.17g ", q, v); trace += buf;
    }
    stack.push_back({b, it.d + 1}); stack.push_back({a, it.d + 1});
  }
  st.sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  if (TRACEF) { lock_guard<mutex> g(TRACEM); fprintf(TRACEF, "%d %s\n", sid, trace.c_str()); fflush(TRACEF); }
}
static vector<pair<Vec, Vec>> frontier(int depth, long& pre) {
  Vec lo, hi; lo.fill(0); hi.fill(1);
  for (int k = 0; k < 7; k++) {   // facility k within TAU of anchor k: outward-rounded square
    lo[2 * k] = max(0.0, dn(ANCH[k][0] - TAU)); hi[2 * k] = min(1.0, up(ANCH[k][0] + TAU));
    lo[2 * k + 1] = max(0.0, dn(ANCH[k][1] - TAU)); hi[2 * k + 1] = min(1.0, up(ANCH[k][1] + TAU));
  }
  vector<pair<Vec, Vec>> level{{lo, hi}}; pre = 0;
  for (int d = 0; d < depth; d++) {
    vector<pair<Vec, Vec>> nxt;
    for (auto& bx : level) {
      pre++;
      if (!ACC.empty() && accepted(bx.first, bx.second)) continue;
      NT r = node_test(bx.first, bx.second);
      if (r.excl) continue;
      Child a, b; split_box(r.lo, r.hi, 0, a, b);
      nxt.push_back({a.lo, a.hi}); nxt.push_back({b.lo, b.hi});
    }
    level = nxt;
  }
  return level;
}
// pre-order trace of the frontier pre-node tree (same decisions as frontier(); used for the Lean skeleton)
static void front_dfs(const Vec& lo, const Vec& hi, int d, int depth, string& tr, vector<pair<Vec, Vec>>& out) {
  if (d == depth) { char b[32]; snprintf(b, sizeof b, "F%zu ", out.size()); tr += b; out.push_back({lo, hi}); return; }
  if (!ACC.empty() && accepted(lo, hi)) { tr += "A "; return; }
  NT r = node_test(lo, hi);
  if (r.excl) { tr += r.why; tr += ' '; return; }
  Child a, b; split_box(r.lo, r.hi, 0, a, b);
  int q = 0; double v = 0; for (int i = 0; i < N; i++) if (a.hi[i] != r.hi[i]) { q = i; v = a.hi[i]; }
  char buf[64]; snprintf(buf, sizeof buf, "S%d:%.17g ", q, v); tr += buf;
  front_dfs(a.lo, a.hi, d + 1, depth, tr, out); front_dfs(b.lo, b.hi, d + 1, depth, tr, out);
}
static vector<pair<Vec, Vec>> read_boxes(const char* fn) {
  vector<pair<Vec, Vec>> out; ifstream f(fn); string line;
  while (getline(f, line)) {
    istringstream is(line); Vec a, b; bool ok = true;
    for (int i = 0; i < N && ok; i++) ok = (bool)(is >> a[i]);
    for (int i = 0; i < N && ok; i++) ok = (bool)(is >> b[i]);
    if (ok) out.push_back({a, b});
  }
  return out;
}
static void run_many(const vector<pair<Vec, Vec>>& boxes, int nth, long cap, double tlim, int mode, const string& outfn, long pre) {
  vector<Stats> res(boxes.size()); atomic<int> nxt(0), done(0); mutex mx;
  auto t0 = chrono::steady_clock::now();
  FILE* fo = fopen(outfn.c_str(), "w");
  auto worker = [&]() {
    for (;;) {
      int i = nxt++;
      if (i >= (int)boxes.size()) break;
      Stats st; solve(boxes[i].first, boxes[i].second, cap, tlim, mode, st, i); res[i] = st;
      lock_guard<mutex> g(mx); int dn_ = ++done;
      fprintf(fo, "{\"i\": %d, \"nodes\": %ld, \"W\": %ld, \"E\": %ld, \"G\": %ld, \"Q\": %ld, \"N\": %ld, \"A\": %ld, \"capped\": %d, \"open\": %ld, \"maxd\": %d, \"sec\": %.2f, \"lo\": [",
              i, st.nodes, st.W, st.E, st.G, st.Q, st.Nn, st.A, st.capped, st.open, st.maxd, st.sec);
      for (int k = 0; k < N; k++) fprintf(fo, "%.17g%s", boxes[i].first[k], k < N - 1 ? ", " : "], \"hi\": [");
      for (int k = 0; k < N; k++) fprintf(fo, "%.17g%s", boxes[i].second[k], k < N - 1 ? ", " : "]}\n");
      fflush(fo);
      printf("SUBTREE %d/%zu i=%d nodes %ld capped %d open %ld maxd %d sec %.1f\n", dn_, boxes.size(), i, st.nodes, st.capped, st.open, st.maxd, st.sec);
      fflush(stdout);
    }
  };
  vector<thread> th; for (int t = 0; t < nth; t++) th.emplace_back(worker);
  for (auto& t : th) t.join();
  fclose(fo);
  Stats tot; int ncap = 0;
  for (auto& s : res) { tot.nodes += s.nodes; tot.W += s.W; tot.E += s.E; tot.G += s.G; tot.Q += s.Q; tot.A += s.A; tot.Nn += s.Nn; tot.open += s.open; ncap += s.capped; tot.maxd = max(tot.maxd, s.maxd); }
  double wall = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  printf("TOTAL nodes %ld (+%ld pre = %ld) W %ld E %ld G %ld Q %ld N %ld A %ld capped_subtrees %d open %ld maxdepth %d subtrees %zu wall %.0fs\n",
         tot.nodes, pre, tot.nodes + pre, tot.W, tot.E, tot.G, tot.Q, tot.Nn, tot.A, ncap, tot.open, tot.maxd, boxes.size(), wall);
  printf("RIGOR lag_float_pass %ld lag_rig_pass %ld radial_screen_pass %ld radial_rig_calls %ld radial_rig_pass %ld (H %ld diag %ld iso %ld) verify_checked %ld violations %ld near %ld\n",
         (long)LAG_FLOAT, (long)LAG_RIG, (long)SCREEN_OK, (long)RADRIG_CALLS, (long)RADRIG_OK, (long)RADV[0], (long)RADV[1], (long)RADV[2], (long)VCHK, (long)VBAD, (long)VNEAR);
}
static void parse_opts(int argc, char** argv, int from, string& out, int& maxsub) {
  for (int a = from; a < argc; a++) {
    string s = argv[a];
    if (s == "nonf") OPT_NF = false;
    else if (s == "norlp") OPT_RLP = false;
    else if (s == "nolag") OPT_LAG = false;
    else if (s == "anch") OPT_ANCH = true;
    else if (s == "float") OPT_RIG = false;
    else if (s.rfind("nfcut=", 0) == 0) { NFCUT.clear(); stringstream ss(s.substr(6)); string t; while (getline(ss, t, ',')) NFCUT.push_back(atof(t.c_str())); }
    else if (s.rfind("out=", 0) == 0) out = s.substr(4);
    else if (s.rfind("maxsub=", 0) == 0) maxsub = atoi(s.c_str() + 7);
    else if (s.rfind("lookk=", 0) == 0) LOOKK = atoi(s.c_str() + 6);
    else if (s.rfind("wfrac=", 0) == 0) WFRAC = atof(s.c_str() + 6);
    else if (s.rfind("verify=", 0) == 0) PVER = atof(s.c_str() + 7);
    else if (s.rfind("trace=", 0) == 0) TRACEF = fopen(s.c_str() + 6, "w");
    else if (s.rfind("qdump=", 0) == 0) QDUMP = fopen(s.c_str() + 6, "w");
    else if (s.rfind("vk=", 0) == 0) KVER = atoi(s.c_str() + 3);
    else if (s.rfind("subdiv=", 0) == 0 || s.rfind("pth=", 0) == 0 || s.rfind("subr=", 0) == 0 || s == "redvert") {}
    else { fprintf(stderr, "unknown option %s\n", s.c_str()); exit(1); }
  }
}
static int mode_of(const string& s) {
  if (s == "look") return 1;
  if (s == "look16") { LOOKK = 16; return 1; }
  if (s == "wide") return 0;
  fprintf(stderr, "bad split\n"); exit(1);
}

// ------------------------------------------------------------------ tests of the interval jets
static void jettest() {
  mt19937_64 rng(7); uniform_real_distribution<double> U(-1, 1);
  // (1) at x0: interval data vs exported float J, Hk
  double ej = 0, eh = 0, wj = 0;
  for (int k = 0; k < NK; k++) for (int i = 0; i < N; i++) {
    ej = max(ej, fabs(0.5 * (JI[k][i].lo + JI[k][i].hi) - JM[k][i])); wj = max(wj, JI[k][i].hi - JI[k][i].lo);
    for (int j = 0; j < N; j++) eh = max(eh, fabs(0.5 * (HI[k][i][j].lo + HI[k][i][j].hi) - HKm[k][i][j]));
  }
  printf("x0: max |J_mid - J_float| %.2e (max width %.2e), max |H_mid - H_float| %.2e\n", ej, wj, eh);
  // (2) enclosure: hull boxes of half-width a around x0; sample points inside; compare g, grad, Hessian,
  //     third derivatives (central differences of the float Hessian) with the interval enclosures
  for (int form = 0; form < 2; form++) { GFORM = form == 1; printf("-- g form: %s\n", GFORM ? "closed (contact_g_expr)" : "vertex (contact_expr)");
  for (double a : {0.005, 0.02, 0.05}) {
    long viol = 0, tests = 0; double wmaxT = 0, magT = 0;
    for (int trial = 0; trial < 20; trial++) {
      I X[N]; double lo[N], hi[N];
      for (int i = 0; i < N; i++) { double c = X0[i] + a * 0.5 * U(rng); lo[i] = c - a * 0.5; hi[i] = c + a * 0.5; X[i] = iv2(lo[i], hi[i]); }
      for (int k = 0; k < NCON; k++) {
        T3Out o; contact_t3(k, X, o);
        if (!o.ok) { printf("  a=%g contact %d: interval inverse failed\n", a, k); continue; }
        for (int i = 0; i < o.n; i++) for (int j = 0; j < o.n; j++) for (int l = 0; l < o.n; l++) { wmaxT = max(wmaxT, o.t[i][j][l].hi - o.t[i][j][l].lo); magT = max(magT, mag(o.t[i][j][l])); }
        for (int s = 0; s < 20; s++) {
          double x[N]; for (int i = 0; i < N; i++) x[i] = lo[i] + (hi[i] - lo[i]) * 0.5 * (1 + U(rng));
          ConEval e; con_eval(k, x, e); tests++;
          if (e.g < o.v.lo - 1e-12 || e.g > o.v.hi + 1e-12) viol++;
          for (int i = 0; i < o.n; i++) {
            if (e.g1[i] < o.g[i].lo - 1e-10 || e.g1[i] > o.g[i].hi + 1e-10) viol++;
            for (int j = 0; j < o.n; j++) if (e.g2[i][j] < o.h[i][j].lo - 1e-9 || e.g2[i][j] > o.h[i][j].hi + 1e-9) viol++;
          }
          const double hstep = 1e-5;
          for (int l = 0; l < o.n; l++) {
            double xp[N], xm[N]; memcpy(xp, x, sizeof xp); memcpy(xm, x, sizeof xm); xp[o.idx[l]] += hstep; xm[o.idx[l]] -= hstep;
            ConEval ep, em; con_eval(k, xp, ep); con_eval(k, xm, em);
            for (int i = 0; i < o.n; i++) for (int j = 0; j < o.n; j++) {
              double t = (ep.g2[i][j] - em.g2[i][j]) / (2 * hstep);
              double tol = 1e-4 * (1 + fabs(t));
              if (t < o.t[i][j][l].lo - tol || t > o.t[i][j][l].hi + tol) viol++;
            }
          }
        }
      }
    }
    printf("hull half-width %.3f: sampled points %ld, enclosure violations %ld; max tensor entry magnitude %.3g, max interval width %.3g\n", a / 2, tests, viol, magT, wmaxT);
  }}
  GFORM = false;
}

// Q* versus sampled fourth derivatives (second differences of the float Hessian) inside the cubes
static void q4test() {
  mt19937_64 rng(11); uniform_real_distribution<double> U(-1, 1);
  for (int tier = 0; tier < NTIER; tier++) {
    double worst = 0, ratio_sum = 0; long cnt = 0, viol = 0; double qsum = 0, ssum = 0;
    for (int k = 0; k < NCON; k++) {
      int idx[6]; int n = con_idx(k, idx);
      vector<double> smax((size_t)n * n * n * n, 0.0);
      for (int s = 0; s < 150; s++) {
        double x[N]; for (int i = 0; i < N; i++) x[i] = X0[i] + RQT[tier] * U(rng);
        const double h = 2e-4;
        for (int c = 0; c < n; c++) for (int e = c; e < n; e++) {
          double H4[4][6][6]; int sg[4][2] = {{1, 1}, {1, -1}, {-1, 1}, {-1, -1}};
          for (int t = 0; t < 4; t++) {
            double y[N]; memcpy(y, x, sizeof y); y[idx[c]] += sg[t][0] * h; y[idx[e]] += sg[t][1] * h;
            ConEval o; con_eval(k, y, o); for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) H4[t][a][b] = o.g2[a][b];
          }
          for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) {
            double d4 = (H4[0][a][b] - H4[1][a][b] - H4[2][a][b] + H4[3][a][b]) / (4 * h * h);
            size_t e1 = ((a * n + b) * n + c) * n + e, e2 = ((a * n + b) * n + e) * n + c;
            smax[e1] = max(smax[e1], fabs(d4)); smax[e2] = max(smax[e2], fabs(d4));
          }
        }
      }
      for (size_t e = 0; e < smax.size(); e++) {
        double q = Q4[tier][k][e];
        if (smax[e] > q * (1 + 1e-3) + 1e-3) viol++;
        if (smax[e] > 1) { worst = max(worst, q / smax[e]); ratio_sum += q / smax[e]; cnt++; }
        qsum += q; ssum += smax[e];
      }
    }
    printf("tier %d (cube %.3f): sampled-sup violations %ld; Q*/sampled ratio mean %.2f worst %.2f; sum Q* / sum sampled %.2f\n",
           tier, RQT[tier], viol, cnt ? ratio_sum / cnt : 0, worst, qsum / max(ssum, 1e-300));
  }
}

int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: see header\n"); return 1; }
  string cmd = argv[1]; load_consts(argv[2]); build_ct(); build_ring(); init_x0();
  for (int a = 3; a < argc; a++) if (strncmp(argv[a], "subdiv=", 7) == 0) SUBDIV = atoi(argv[a] + 7);
  for (int a = 3; a < argc; a++) if (strncmp(argv[a], "subr=", 5) == 0) SUBR = atoi(argv[a] + 5);
  for (int a = 3; a < argc; a++) if (strcmp(argv[a], "redvert") == 0) REDVERT = true;
  int pth = 4; for (int a = 3; a < argc; a++) if (strncmp(argv[a], "pth=", 4) == 0) pth = atoi(argv[a] + 4);
  if (cmd != "jettest") { precompute_q4(pth); init_mu_cache(); }
  if (cmd == "jettest") { jettest(); return 0; }
  if (cmd == "q4test") { q4test(); return 0; }
  if (cmd == "check") {
    auto boxes = read_boxes(argv[3]); string out; int ms = 0; parse_opts(argc, argv, 4, out, ms);
    for (auto& bx : boxes) {
      OPT_RIG = true; NT r = node_test(bx.first, bx.second);
      OPT_RIG = false; NT f = node_test(bx.first, bx.second);
      printf("%c %c\n", r.why, f.why);
    }
    OPT_RIG = true;
    printf("RIGOR lag_float_pass %ld lag_rig_pass %ld radial_screen_pass %ld radial_rig_calls %ld radial_rig_pass %ld\n",
           (long)LAG_FLOAT, (long)LAG_RIG, (long)SCREEN_OK, (long)RADRIG_CALLS, (long)RADRIG_OK);
    return 0;
  }
  if (cmd == "run") {
    int nth = atoi(argv[3]), depth = atoi(argv[4]); long cap = atol(argv[5]); double tlim = atof(argv[6]);
    int mode = mode_of(argv[7]); string out = "probe_data/loc8r_run.jsonl"; int maxsub = 0; parse_opts(argc, argv, 8, out, maxsub);
    long pre; auto level = frontier(depth, pre);
    printf("L=%.17g TAU=%.17g frontier %zu boxes after %ld pre-nodes; split %s lookk %d wfrac %g nf %d rlp %d lag %d anch %d rig %d nfcut %zu verify %g\n",
           Lthr, TAU, level.size(), pre, argv[7], LOOKK, WFRAC, OPT_NF, OPT_RLP, OPT_LAG, OPT_ANCH, OPT_RIG, NFCUT.size(), PVER);
    fflush(stdout);
    if (maxsub > 0 && (int)level.size() > maxsub) level.resize(maxsub);
    run_many(level, nth, cap, tlim, mode, out, pre);
    return 0;
  }
  if (cmd == "front") {     // ./loc8r front CONSTS depth OUTFILE [opts]: root box, pre-order trace, frontier boxes
    int depth = atoi(argv[3]); string out; int ms = 0; parse_opts(argc, argv, 5, out, ms);
    Vec lo, hi; lo.fill(0); hi.fill(1);
    for (int k = 0; k < 7; k++) {
      lo[2 * k] = max(0.0, dn(ANCH[k][0] - TAU)); hi[2 * k] = min(1.0, up(ANCH[k][0] + TAU));
      lo[2 * k + 1] = max(0.0, dn(ANCH[k][1] - TAU)); hi[2 * k + 1] = min(1.0, up(ANCH[k][1] + TAU));
    }
    string tr; vector<pair<Vec, Vec>> fr; front_dfs(lo, hi, 0, depth, tr, fr);
    FILE* fo = fopen(argv[4], "w");
    fprintf(fo, "ROOT"); for (int i = 0; i < N; i++) fprintf(fo, " %.17g", lo[i]); for (int i = 0; i < N; i++) fprintf(fo, " %.17g", hi[i]); fprintf(fo, "\n");
    fprintf(fo, "TRACE %s\n", tr.c_str());
    for (auto& b : fr) { fprintf(fo, "BOX"); for (int i = 0; i < N; i++) fprintf(fo, " %.17g", b.first[i]); for (int i = 0; i < N; i++) fprintf(fo, " %.17g", b.second[i]); fprintf(fo, "\n"); }
    fclose(fo); printf("frontier %zu boxes\n", fr.size());
    return 0;
  }
  if (cmd == "sub") {
    auto boxes = read_boxes(argv[3]); int nth = atoi(argv[4]); long cap = atol(argv[5]); double tlim = atof(argv[6]);
    int mode = mode_of(argv[7]); string out = "probe_data/loc8r_sub.jsonl"; int maxsub = 0; parse_opts(argc, argv, 8, out, maxsub);
    printf("sub: %zu root boxes; split %s lookk %d wfrac %g rig %d anch %d verify %g\n", boxes.size(), argv[7], LOOKK, WFRAC, OPT_RIG, OPT_ANCH, PVER);
    run_many(boxes, nth, cap, tlim, mode, out, 0);
    return 0;
  }
  fprintf(stderr, "unknown command\n"); return 1;
}
