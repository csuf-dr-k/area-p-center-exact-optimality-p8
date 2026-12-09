// Discovery tool (NOT part of any proof; floating point, untrusted): C++ port of the Python
// localization branch-and-bound of hybrid8.py (node test of lagbb8.py / nf3.py), used to COUNT the
// full localization tree for P8 at threshold L = R_MS.  Node test, in order:
//   (1) fixed-witness exclusion and single-coverer contraction (12 rounds, sample points);
//   (2) linear Lagrangian moving-witness leaf (lagbb8.leaf_bound; LP solved by a dense simplex);
//   (3) near-field radial leaves (nf3.kkt_radial, nf3.radial_lp) within sup-distance NFR of an
//       acceptance centre;
// acceptance = inclusion in a labeled robust box; splitting = acceptance/near-field cut faces, else
// one-step lookahead over the widest coordinates (or widest coordinate).
// Constants come from loc8_export.py (probe_data/loc8_consts.txt).
//
// build:  g++ -O2 -march=native -std=c++17 -pthread -o loc8 loc8.cpp
// usage:  ./loc8 run   CONSTS nthreads depth cap tlim split [opts]   (split: look|look16|wide)
//         ./loc8 check CONSTS boxes.txt > out.txt                       (per-box component results)
//         ./loc8 sub   CONSTS boxes.txt nthreads cap tlim split [opts]  (solve given root boxes)
// opts:   nonf  norlp  nolag  nfcut=a,b  out=FILE  maxsub=N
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
using namespace std;

static const int P = 8, N = 16, NK = 14, NCON = 10;
typedef array<double, N> Vec;

// ------------------------------------------------------------------ constants
static double Lthr, L2;
static double MS[N], ANCH[7][2];
struct Acc { Vec lo, hi, cen; int s; int perm[P]; };
static vector<Acc> ACC;
static double X0[N], JM[NK][N], HKm[NK][N][N], MUS[NK], HSM[N][N], AHM[N][N], KK[NK];
static vector<int> SK[NK];
static double KH_SUP, PADC, KCUBE, RADMAX, NFR;
static vector<double> NFCUT;
static bool OPT_NF = true, OPT_RLP = true, OPT_LAG = true, OPT_ANCH = false;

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

// ------------------------------------------------------------------ dense simplex
// minimize c.x  s.t.  Aub x <= bub (bub >= 0),  Aeq x = beq (beq >= 0),  x >= 0.  Returns 0 if optimal.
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
  auto run = [&](int ncols) -> int {           // columns >= ncols may not enter
    int degen = 0;
    for (int it = 0; it < 20000; it++) {
      int pc = -1; double best = -EPS;
      bool bland = degen > 30;
      for (int j = 0; j < ncols; j++) {
        if (obj[j] < best) { pc = j; best = obj[j]; if (bland) break; }
      }
      if (pc < 0) return 0;
      // Harris two-pass ratio test: bound with a feasibility tolerance, then the largest pivot
      double tmax = 1e300;
      for (int r = 0; r < m; r++) {
        double a = T[r * W + pc];
        if (a > PIV) tmax = min(tmax, (max(0.0, T[r * W + n]) + FTOL) / a);
      }
      if (tmax >= 1e300) return 3;             // unbounded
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
  static bool dbg = getenv("LPDBG") != nullptr;
  if (meq > 0) {   // phase 1: minimize the sum of artificials
    for (int j = 0; j < W; j++) obj[j] = 0;
    for (int e = 0; e < meq; e++) { int r = mub + e; for (int j = 0; j < W; j++) obj[j] -= T[r * W + j]; }
    for (int e = 0; e < meq; e++) obj[nx + mub + e] = 0;
    int st = run(nx + mub);
    if (dbg) { fprintf(stderr, "phase1 st %d z %.3g basis:", st, -obj[n]); for (int r = 0; r < m; r++) if (B[r] >= nx + mub) fprintf(stderr, " art@%d=%.3g", r, T[r * W + n]); fprintf(stderr, "\n"); }
    if (st != 0) return st;
    if (-obj[n] > 1e-9) return 2;              // infeasible
    for (int r = 0; r < m; r++) if (B[r] >= nx + mub) {
      int pc = -1;
      for (int j = 0; j < nx + mub; j++) if (fabs(T[r * W + j]) > 1e-9) { pc = j; break; }
      if (pc >= 0) pivot(r, pc);
    }
  }
  for (int j = 0; j < W; j++) obj[j] = 0;      // phase 2
  for (int j = 0; j < nx; j++) obj[j] = c[j];
  for (int r = 0; r < m; r++) {
    int b = B[r]; double cb = b < nx ? c[b] : 0.0;
    if (cb != 0) for (int j = 0; j < W; j++) obj[j] -= cb * T[r * W + j];
  }
  int st = run(nx + mub);
  if (dbg) { fprintf(stderr, "phase2 st %d basis:", st); for (int r = 0; r < m; r++) if (B[r] >= nx + mub) fprintf(stderr, " art@%d=%.3g", r, T[r * W + n]); fprintf(stderr, "\n"); }
  if (st != 0) return st;
  x.assign(nx, 0.0);
  for (int r = 0; r < m; r++) if (B[r] < nx) x[B[r]] = max(0.0, T[r * W + n]);
  // feasibility check against the ORIGINAL data (tableau drift guard)
  double viol = 0;
  for (int r = 0; r < mub; r++) { double s = 0; for (int j = 0; j < nx; j++) s += Aub[r * nx + j] * x[j]; viol = max(viol, s - bub[r]); }
  for (int e = 0; e < meq; e++) { double s = 0; for (int j = 0; j < nx; j++) s += Aeq[e * nx + j] * x[j]; viol = max(viol, fabs(s - beq[e])); }
  if (dbg) fprintf(stderr, "lp viol %.3g\n", viol);
  if (viol > 1e-8) return 5;
  return 0;
}

// ------------------------------------------------------------------ geometry
struct Pt { double x, y; };
struct CTe { int kind, i, j, k, bd; };            // kind 0 corner, 1 ey, 2 ex, 3 triple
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
static inline double md2(const Pt& p, const Vec& lo, const Vec& hi, int f) {
  double dx = max(0.0, max(lo[2 * f] - p.x, p.x - hi[2 * f])), dy = max(0.0, max(lo[2 * f + 1] - p.y, p.y - hi[2 * f + 1]));
  return dx * dx + dy * dy;
}

// ------------------------------------------------------------------ linear Lagrangian leaf (lagbb8.leaf_bound)
static double leaf_bound(const double* F0, const double* w, double T) {
  vector<double> RC; vector<array<double, N>> RG;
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
    double A[2][N] = {{0}};
    bool bad = false;
    if (e.kind != 0) {
      for (int q = 0; q < N && !bad; q++) {
        double Fp[N], Fm[N]; memcpy(Fp, F, sizeof F); memcpy(Fm, F, sizeof F); Fp[q] += h; Fm[q] -= h;
        double ax, ay, bx, by;
        if (!vert(e, Fp, ax, ay) || !vert(e, Fm, bx, by)) { bad = true; break; }
        A[0][q] = (ax - bx) / (2 * h); A[1][q] = (ay - by) / (2 * h);
      }
    }
    if (bad) continue;
    if (e.kind == 1) for (int q = 0; q < N; q++) A[1][q] = 0;
    if (e.kind == 2) for (int q = 0; q < N; q++) A[0][q] = 0;
    double ext[2] = {0, 0};
    for (int r = 0; r < 2; r++) for (int q = 0; q < N; q++) ext[r] += fabs(A[r][q]) * w[q];
    double pp[2] = {px, py};
    if (min(pp[0] - ext[0], pp[1] - ext[1]) < 0 || max(pp[0] + ext[0], pp[1] + ext[1]) > 1) continue;
    int own = facs[0];
    auto lin = [&](int m, double& C, double* G) {
      double av0 = pp[0] - F[2 * m], av1 = pp[1] - F[2 * m + 1];
      C = av0 * av0 + av1 * av1;
      for (int q = 0; q < N; q++) {
        double l0 = A[0][q] - (q == 2 * m ? 1 : 0), l1 = A[1][q] - (q == 2 * m + 1 ? 1 : 0);
        G[q] = 2 * (av0 * l0 + av1 * l1);
      }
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
    RC.push_back(C0 - Del); array<double, N> g; for (int q = 0; q < N; q++) g[q] = G0[q]; RG.push_back(g);
  }
  int K = RC.size();
  if (K == 0) return -1;
  // max_{mu in simplex} sum mu (C-T) - sum_i |sum_k mu G_ki| w_i, scaled: a_ki = G_ki w_i / sig, c_k = (C_k-T)/sig
  double sig = 1e-300;
  for (int k = 0; k < K; k++) { sig = max(sig, fabs(RC[k] - T)); for (int q = 0; q < N; q++) sig = max(sig, fabs(RG[k][q] * w[q])); }
  int nx = K + N;
  vector<double> c(nx, 0.0), Aub(2 * N * nx, 0.0), bub(2 * N, 0.0), Aeq(nx, 0.0), beq(1, 1.0), x;
  for (int k = 0; k < K; k++) c[k] = -(RC[k] - T) / sig;
  for (int q = 0; q < N; q++) c[K + q] = 1.0;
  for (int q = 0; q < N; q++) {
    for (int k = 0; k < K; k++) { double a = RG[k][q] * w[q] / sig; Aub[(2 * q) * nx + k] = a; Aub[(2 * q + 1) * nx + k] = -a; }
    Aub[(2 * q) * nx + K + q] = -1; Aub[(2 * q + 1) * nx + K + q] = -1;
  }
  for (int k = 0; k < K; k++) Aeq[k] = 1;
  int lps = lp_solve(nx, c, 2 * N, Aub, bub, 1, Aeq, beq, x);
  if (getenv("LBDBG")) {
    fprintf(stderr, "K %d sig %.6g lpstatus %d\n", K, sig, lps);
    for (int k = 0; k < K; k++) { fprintf(stderr, "ROW %.17g", RC[k]); for (int q = 0; q < N; q++) fprintf(stderr, " %.17g", RG[k][q]); fprintf(stderr, "\n"); }
    if (lps == 0) { fprintf(stderr, "MU"); for (int k = 0; k < K; k++) fprintf(stderr, " %.6g", x[k]); fprintf(stderr, "\n"); }
  }
  if (lps != 0) return -1;
  double Ct = 0, Gt[N] = {0};
  for (int k = 0; k < K; k++) { Ct += x[k] * RC[k]; for (int q = 0; q < N; q++) Gt[q] += x[k] * RG[k][q]; }
  double b = Ct; for (int q = 0; q < N; q++) b -= fabs(Gt[q]) * w[q];
  return b;
}

// ------------------------------------------------------------------ contact functions (nf2.con_eval) via 2nd-order AD
template <int n> struct D2 {
  double v, g[n], h[n][n];
  static D2 cst(double c) { D2 r; r.v = c; memset(r.g, 0, sizeof r.g); memset(r.h, 0, sizeof r.h); return r; }
  static D2 var(int i, double c) { D2 r = cst(c); r.g[i] = 1; return r; }
};
template <int n> D2<n> operator+(const D2<n>& a, const D2<n>& b) {
  D2<n> r; r.v = a.v + b.v;
  for (int i = 0; i < n; i++) { r.g[i] = a.g[i] + b.g[i]; for (int j = 0; j < n; j++) r.h[i][j] = a.h[i][j] + b.h[i][j]; }
  return r;
}
template <int n> D2<n> operator-(const D2<n>& a, const D2<n>& b) {
  D2<n> r; r.v = a.v - b.v;
  for (int i = 0; i < n; i++) { r.g[i] = a.g[i] - b.g[i]; for (int j = 0; j < n; j++) r.h[i][j] = a.h[i][j] - b.h[i][j]; }
  return r;
}
template <int n> D2<n> operator*(const D2<n>& a, const D2<n>& b) {
  D2<n> r; r.v = a.v * b.v;
  for (int i = 0; i < n; i++) {
    r.g[i] = a.v * b.g[i] + b.v * a.g[i];
    for (int j = 0; j < n; j++) r.h[i][j] = a.v * b.h[i][j] + b.v * a.h[i][j] + a.g[i] * b.g[j] + b.g[i] * a.g[j];
  }
  return r;
}
template <int n> D2<n> operator*(double s, const D2<n>& a) {
  D2<n> r; r.v = s * a.v;
  for (int i = 0; i < n; i++) { r.g[i] = s * a.g[i]; for (int j = 0; j < n; j++) r.h[i][j] = s * a.h[i][j]; }
  return r;
}
template <int n> D2<n> inv(const D2<n>& b) {
  D2<n> r; double iv = 1 / b.v, iv2 = iv * iv, iv3 = iv2 * iv; r.v = iv;
  for (int i = 0; i < n; i++) {
    r.g[i] = -b.g[i] * iv2;
    for (int j = 0; j < n; j++) r.h[i][j] = -b.h[i][j] * iv2 + 2 * b.g[i] * b.g[j] * iv3;
  }
  return r;
}
template <int n> D2<n> operator/(const D2<n>& a, const D2<n>& b) { return a * inv(b); }

struct ConEval { int n; double g, g1[6], g2[6][6], vv[2], jv[2][6]; };
static const char CONT[NCON] = {'L', 'R', 'L', 'R', 'B', 'B', 'T', 'T', 'C', 'C'};
static const int CONF[NCON][3] = {{0, 4, -1}, {1, 5, -1}, {2, 4, -1}, {3, 5, -1}, {0, 6, -1}, {1, 6, -1},
                                  {2, 7, -1}, {3, 7, -1}, {4, 6, 7}, {5, 6, 7}};
template <int n> static void fill(const D2<n>& g, const D2<n>& vx, const D2<n>& vy, ConEval& o) {
  o.n = n; o.g = g.v; o.vv[0] = vx.v; o.vv[1] = vy.v;
  for (int i = 0; i < n; i++) {
    o.g1[i] = g.g[i]; o.jv[0][i] = vx.g[i]; o.jv[1][i] = vy.g[i];
    for (int j = 0; j < n; j++) o.g2[i][j] = g.h[i][j];
  }
}
static void con_eval(int k, const double* x, ConEval& o) {   // x: absolute 16-vector (MS frame)
  char t = CONT[k];
  if (t != 'C') {
    typedef D2<4> D;
    int f0 = CONF[k][0], f1 = CONF[k][1];
    D px = D::var(0, x[2 * f0]), py = D::var(1, x[2 * f0 + 1]), qx = D::var(2, x[2 * f1]), qy = D::var(3, x[2 * f1 + 1]);
    D vx, vy;
    if (t == 'L' || t == 'R') {
      double xs = t == 'L' ? 0 : 1; D X = D::cst(xs);
      vx = X; vy = ((qx - X) * (qx - X) + qy * qy - (px - X) * (px - X) - py * py) / (2.0 * (qy - py));
    } else {
      double ys = t == 'B' ? 0 : 1; D Y = D::cst(ys);
      vy = Y; vx = ((qy - Y) * (qy - Y) + qx * qx - (py - Y) * (py - Y) - px * px) / (2.0 * (qx - px));
    }
    D g = (vx - px) * (vx - px) + (vy - py) * (vy - py);
    fill(g, vx, vy, o);
  } else {
    typedef D2<6> D;
    int f0 = CONF[k][0], f1 = CONF[k][1], f2 = CONF[k][2];
    D px = D::var(0, x[2 * f0]), py = D::var(1, x[2 * f0 + 1]), qx = D::var(2, x[2 * f1]), qy = D::var(3, x[2 * f1 + 1]),
      rx = D::var(4, x[2 * f2]), ry = D::var(5, x[2 * f2 + 1]);
    D m11 = 2.0 * (qx - px), m12 = 2.0 * (qy - py), m21 = 2.0 * (rx - px), m22 = 2.0 * (ry - py);
    D r1 = qx * qx + qy * qy - px * px - py * py, r2 = rx * rx + ry * ry - px * px - py * py;
    D det = m11 * m22 - m12 * m21;
    D vx = (r1 * m22 - r2 * m12) / det, vy = (m11 * r2 - m21 * r1) / det;
    D g = (vx - px) * (vx - px) + (vy - py) * (vy - py);
    fill(g, vx, vy, o);
  }
}
static int con_idx(int k, int* idx) {
  int nf = CONT[k] == 'C' ? 3 : 2;
  for (int a = 0; a < nf; a++) { idx[2 * a] = 2 * CONF[k][a]; idx[2 * a + 1] = 2 * CONF[k][a] + 1; }
  return 2 * nf;
}
static bool in_fac(int k, int q) { int nf = CONT[k] == 'C' ? 3 : 2; for (int a = 0; a < nf; a++) if (CONF[k][a] == q) return true; return false; }

// per-contact witness legitimacy over a box (delta coords): nf3.witness_ok / legit_contacts
static bool contact_ok(int k, const double* c, const double* w) {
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
static bool witness_ok(const double* lo, const double* hi) {
  double c[N], w[N];
  for (int i = 0; i < N; i++) { c[i] = X0[i] + (lo[i] + hi[i]) / 2; w[i] = (hi[i] - lo[i]) / 2; }
  for (int k = 0; k < NCON; k++) if (!contact_ok(k, c, w)) return false;
  return true;
}
static void legit_contacts(const double* lo, const double* hi, bool* ok) {
  double c[N], w[N];
  for (int i = 0; i < N; i++) { c[i] = X0[i] + (lo[i] + hi[i]) / 2; w[i] = (hi[i] - lo[i]) / 2; }
  for (int k = 0; k < NCON; k++) ok[4 + k] = contact_ok(k, c, w);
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

// ------------------------------------------------------------------ quadratic box minimum (nf3.box_min_quad)
static double min_eig(const double Hin[N][N]) {   // cyclic Jacobi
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
      for (int k = 0; k < N; k++) {
        double akp = A[k][p], akq = A[k][q];
        A[k][p] = cs * akp - sn * akq; A[k][q] = sn * akp + cs * akq;
      }
      for (int k = 0; k < N; k++) {
        double apk = A[p][k], aqk = A[q][k];
        A[p][k] = cs * apk - sn * aqk; A[q][k] = sn * apk + cs * aqk;
      }
    }
  }
  double m = A[0][0]; for (int i = 1; i < N; i++) m = min(m, A[i][i]);
  return m;
}
static double box_min_quad(const double* lin, const double Hq[N][N], const double* lo, const double* hi) {
  double lmin = min_eig(Hq), s = max(0.0, -lmin + 1e-12);
  double Hs[N][N]; memcpy(Hs, Hq, sizeof Hs); for (int i = 0; i < N; i++) Hs[i][i] += s;
  double d[N], Hd[N];
  for (int i = 0; i < N; i++) d[i] = min(max(0.0, lo[i]), hi[i]);
  for (int i = 0; i < N; i++) { Hd[i] = 0; for (int j = 0; j < N; j++) Hd[i] += Hs[i][j] * d[j]; }
  for (int sweep = 0; sweep < 3000; sweep++) {
    double mx = 0;
    for (int i = 0; i < N; i++) {
      double gi = lin[i] + Hd[i], hii = Hs[i][i];
      double ni;
      if (hii > 1e-300) ni = min(max(d[i] - gi / hii, lo[i]), hi[i]);
      else ni = gi > 0 ? lo[i] : (gi < 0 ? hi[i] : d[i]);
      double dl = ni - d[i];
      if (dl != 0) { for (int j = 0; j < N; j++) Hd[j] += Hs[j][i] * dl; d[i] = ni; mx = max(mx, fabs(dl)); }
    }
    if (mx < 1e-17) break;
  }
  double q = 0, corr = 0;
  for (int i = 0; i < N; i++) {
    q += lin[i] * d[i] + 0.5 * d[i] * Hd[i];
    double gi = lin[i] + Hd[i];
    corr += min(gi * (lo[i] - d[i]), gi * (hi[i] - d[i]));
  }
  double sh = 0; for (int i = 0; i < N; i++) sh += max(lo[i] * lo[i], hi[i] * hi[i]);
  return q + corr - 0.5 * s * sh;
}

// ------------------------------------------------------------------ radial leaves (delta coordinates)
static bool kkt_radial(const Vec& mlo, const Vec& mhi) {
  double lo[N], hi[N]; bool cont = true; double sup = 0;
  for (int i = 0; i < N; i++) { lo[i] = mlo[i] - X0[i]; hi[i] = mhi[i] - X0[i]; if (!(lo[i] <= 0 && hi[i] >= 0)) cont = false; sup = max(sup, max(-lo[i], hi[i])); }
  if (cont || sup > KCUBE) return false;
  double m[N]; for (int i = 0; i < N; i++) m[i] = max(fabs(lo[i]), fabs(hi[i]));
  double r2 = 0; for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) r2 += m[i] * AHM[i][j] * m[j];
  if (PADC * KH_SUP * sqrt(r2) / 3 >= 1) return false;
  return witness_ok(lo, hi);
}
static bool radial_lp(const Vec& mlo, const Vec& mhi) {
  double lo[N], hi[N]; bool cont = true; double sup = 0;
  for (int i = 0; i < N; i++) { lo[i] = mlo[i] - X0[i]; hi[i] = mhi[i] - X0[i]; if (!(lo[i] <= 0 && hi[i] >= 0)) cont = false; sup = max(sup, max(-lo[i], hi[i])); }
  if (cont || sup > RADMAX) return false;
  bool ok[NK]; legit_contacts(lo, hi, ok);
  bool allok = true; for (int k = 0; k < NK; k++) allok = allok && ok[k];
  double m2[N]; for (int i = 0; i < N; i++) m2[i] = max(lo[i] * lo[i], hi[i] * hi[i]);
  double Dk[NK][N] = {{0}}, pen[NK];
  for (int k = 0; k < NK; k++) {
    double r = 0; for (int i : SK[k]) r += m2[i];
    r = sqrt(r);
    for (int i : SK[k]) Dk[k][i] = PADC * KK[k] * r / 3;
    pen[k] = 0; for (int i = 0; i < N; i++) pen[k] += 0.5 * Dk[k][i] * m2[i];
  }
  // LP: max sum_i min(c_i lo_i, c_i hi_i) - pen.nu, c = J^T nu, nu in simplex (legit contacts only)
  vector<int> cols; for (int k = 0; k < NK; k++) if (ok[k]) cols.push_back(k);
  vector<vector<double>> cands;
  bool lpok = false; vector<double> nuLP(NK, 0.0);
  if (!cols.empty()) {
    int K = cols.size(), nx = K + N;
    double sig = 1e-300, Mi[N];
    for (int i = 0; i < N; i++) {
      double mj = 0; for (int k : cols) mj = max(mj, fabs(JM[k][i]));
      Mi[i] = mj * max(fabs(lo[i]), fabs(hi[i]));
      sig = max(sig, Mi[i]);
    }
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
    if (lp_solve(nx, c, 2 * N, Aub, bub, 1, Aeq, beq, x) == 0) {
      lpok = true; for (int a = 0; a < K; a++) nuLP[cols[a]] = x[a];
      cands.push_back(nuLP);
    }
  }
  if (allok) cands.push_back(vector<double>(MUS, MUS + NK));
  if (allok && lpok) for (double t : {0.5, 0.25}) {
    vector<double> v(NK); for (int k = 0; k < NK; k++) v[k] = t * nuLP[k] + (1 - t) * MUS[k];
    cands.push_back(v);
  }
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
static void to_ms(const Vec& lo, const Vec& hi, const Acc& e, Vec& mlo, Vec& mhi) {
  for (int k = 0; k < P; k++) {
    double xl = lo[2 * k], xh = hi[2 * k], yl = lo[2 * k + 1], yh = hi[2 * k + 1];
    if (e.s & 4) { double a = 1 - yh, b = 1 - yl; yl = a; yh = b; }
    if (e.s & 2) { double a = 1 - xh, b = 1 - xl; xl = a; xh = b; }
    if (e.s & 1) { swap(xl, yl); swap(xh, yh); }
    int m = e.perm[k]; mlo[2 * m] = xl; mhi[2 * m] = xh; mlo[2 * m + 1] = yl; mhi[2 * m + 1] = yh;
  }
}
static bool nf_leaf(const Vec& lo, const Vec& hi) {
  for (auto& e : ACC) {
    double d = 0; for (int i = 0; i < N; i++) d = max(d, max(fabs(lo[i] - e.cen[i]), fabs(hi[i] - e.cen[i])));
    if (d > NFR) continue;
    Vec mlo, mhi; to_ms(lo, hi, e, mlo, mhi);
    if (kkt_radial(mlo, mhi)) return true;
    if (OPT_RLP && radial_lp(mlo, mhi)) return true;
  }
  return false;
}

// ------------------------------------------------------------------ node test, acceptance, split
struct NT { bool excl; char why; Vec lo, hi; double marg = -1e300; };
static NT node_test(Vec lo, Vec hi) {
  vector<Pt> S; S.reserve(8000);
  vector<int> cnt, own;
  double wm = -1e300;
  for (int rnd = 0; rnd < 12; rnd++) {
    bool changed = false;
    if (OPT_ANCH) {   // labeling: facility k (k < 7) covers anchor k (anchors pairwise > 2L apart; WLOG by permutation)
      for (int k = 0; k < 7; k++) {
        double ax = ANCH[k][0], ay = ANCH[k][1], x0 = lo[2 * k], x1 = hi[2 * k], y0 = lo[2 * k + 1], y1 = hi[2 * k + 1];
        double dxm = max(0.0, max(x0 - ax, ax - x1)), dym = max(0.0, max(y0 - ay, ay - y1));
        if (dxm * dxm + dym * dym > L2) return {true, 'N', lo, hi, 1.0};
        double rx = sqrt(max(0.0, L2 - dym * dym)), ry = sqrt(max(0.0, L2 - dxm * dxm));
        double nb[4] = {max(x0, ax - rx), min(x1, ax + rx), max(y0, ay - ry), min(y1, ay + ry)}, old[4] = {x0, x1, y0, y1};
        double wx = x1 - x0, wy = y1 - y0;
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
    cnt.assign(n, 0); own.assign(n, -1); wm = -1e300;
    for (int s = 0; s < n; s++) {
      double dm = 1e300;
      for (int f = 0; f < P; f++) { double d = md2(S[s], lo, hi, f); dm = min(dm, d); if (d <= L2) { cnt[s]++; own[s] = f; } }
      wm = max(wm, dm - L2);
      if (cnt[s] == 0) return {true, 'W', lo, hi, 1.0};
    }
    for (int fac = 0; fac < P; fac++) {
      double x0 = lo[2 * fac], x1 = hi[2 * fac], y0 = lo[2 * fac + 1], y1 = hi[2 * fac + 1];
      double nb[4] = {x0, x1, y0, y1}; bool any = false;
      double mxl = -1e300, mnh = 1e300, myl = -1e300, myh = 1e300;
      for (int s = 0; s < n; s++) {
        if (cnt[s] != 1 || own[s] != fac) continue;
        any = true;
        double px = S[s].x, py = S[s].y;
        double dym = max(0.0, max(y0 - py, py - y1)), dxm = max(0.0, max(x0 - px, px - x1));
        double rx = sqrt(max(0.0, L2 - dym * dym)), ry = sqrt(max(0.0, L2 - dxm * dxm));
        mxl = max(mxl, px - rx); mnh = min(mnh, px + rx); myl = max(myl, py - ry); myh = min(myh, py + ry);
      }
      if (!any) continue;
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
      if (lo[2 * fac] > hi[2 * fac] || lo[2 * fac + 1] > hi[2 * fac + 1]) return {true, 'E', lo, hi, 1.0};
    }
    if (!changed) break;
  }
  double lm = -1e300;
  if (OPT_LAG) {
    double c[N], w[N]; for (int i = 0; i < N; i++) { c[i] = (lo[i] + hi[i]) / 2; w[i] = (hi[i] - lo[i]) / 2; }
    double lb = leaf_bound(c, w, L2);
    if (lb > L2) return {true, 'G', lo, hi, 1.0};
    if (lb > -1) lm = lb - L2;
  }
  if (OPT_NF && !ACC.empty() && nf_leaf(lo, hi)) return {true, 'Q', lo, hi, 1.0};
  return {false, 'S', lo, hi, max(wm, lm)};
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
  for (auto& e : ACC) for (double r : NFCUT) {
    Vec a, b; for (int i = 0; i < N; i++) { a[i] = e.cen[i] - r; b[i] = e.cen[i] + r; }
    boxes.push_back({a, b});
  }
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
static int LOOKK = 6;   // number of widest coordinates tried by the lookahead split
static double WFRAC = 0.0;   // only coordinates with width >= WFRAC * max width are tried
static int DUMPD = 0; static long DUMPK = 20; static FILE* DUMPF = nullptr; static mutex DUMPM; static long DUMPC = 0;
static void split_box(const Vec& lo, const Vec& hi, int mode, Child& c1, Child& c2) {
  int q; double m;
  c1.has = c2.has = false;
  if (!ACC.empty() && acc_cut(lo, hi, q, m)) {
  } else if (mode >= 1) {
    int ord[N]; for (int i = 0; i < N; i++) ord[i] = i;
    stable_sort(ord, ord + N, [&](int a, int b) { return (hi[a] - lo[a]) > (hi[b] - lo[b]); });
    bool have = false; int bsc = -1; double bvol = 0; int bq = 0; double bm = 0; NT br1, br2;
    double wmax = hi[ord[0]] - lo[ord[0]];
    for (int t = 0; t < LOOKK; t++) {
      int qq = ord[t]; double mm = (lo[qq] + hi[qq]) / 2;
      if (t > 0 && hi[qq] - lo[qq] < WFRAC * wmax) break;   // width guard against Zeno chains
      Vec h1 = hi, l2 = lo; h1[qq] = mm; l2[qq] = mm;
      NT r1 = node_test(lo, h1), r2 = node_test(l2, hi);
      int sc = (int)r1.excl + (int)r2.excl;
      double vol = 0;
      if (mode == 1) {
        for (int i = 0; i < N; i++) vol += log(max(r1.hi[i] - r1.lo[i], 1e-300)) + log(max(r2.hi[i] - r2.lo[i], 1e-300));
      } else {   // mode 2: continuous margin of the worse child (larger = closer to exclusion); stored as -score
        double m1 = r1.excl ? 1.0 : r1.marg, m2 = r2.excl ? 1.0 : r2.marg;
        vol = -(min(m1, m2) + 1e-3 * max(m1, m2));
      }
      if (!have || sc > bsc || (sc == bsc && -vol > -bvol)) { have = true; bsc = sc; bvol = vol; bq = qq; bm = mm; br1 = r1; br2 = r2; }
    }
    q = bq; m = bm;
    c1.lo = lo; c1.hi = hi; c1.hi[q] = m; c2.lo = lo; c2.lo[q] = m; c2.hi = hi;
    c1.has = c2.has = true; c1.r = br1; c2.r = br2;
    return;
  } else {
    q = 0; for (int i = 1; i < N; i++) if (hi[i] - lo[i] > hi[q] - lo[q]) q = i;
    m = (lo[q] + hi[q]) / 2;
  }
  c1.lo = lo; c1.hi = hi; c1.hi[q] = m; c2.lo = lo; c2.lo[q] = m; c2.hi = hi;
}

// ------------------------------------------------------------------ tree solve
struct Stats { long nodes = 0, W = 0, E = 0, G = 0, Q = 0, A = 0, Nn = 0, open = 0; int capped = 0, maxd = 0; double sec = 0; };
static void solve(const Vec& lo0, const Vec& hi0, long cap, double tlim, int mode, Stats& st, int sid = -1) {
  auto t0 = chrono::steady_clock::now();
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
    if (!ACC.empty() && accepted(it.c.lo, it.c.hi)) { st.A++; continue; }
    NT r = it.c.has ? it.c.r : node_test(it.c.lo, it.c.hi);
    if (DUMPF && it.d >= DUMPD) {
      lock_guard<mutex> g(DUMPM);
      if ((DUMPC++ % DUMPK) == 0) {
        fprintf(DUMPF, "%d %d %c %.6g", sid, it.d, r.why, r.marg);
        for (int i = 0; i < N; i++) fprintf(DUMPF, " %.17g", r.lo[i]);
        for (int i = 0; i < N; i++) fprintf(DUMPF, " %.17g", r.hi[i]);
        fprintf(DUMPF, "\n");
      }
    }
    if (r.excl) {
      if (r.why == 'W') st.W++; else if (r.why == 'E') st.E++; else if (r.why == 'G') st.G++; else if (r.why == 'N') st.Nn++; else st.Q++;
      continue;
    }
    if (it.d > 400) { st.capped = 1; st.open = stack.size() + 1; fprintf(stderr, "DEPTH\n"); break; }
    Child a, b; split_box(r.lo, r.hi, mode, a, b);
    stack.push_back({b, it.d + 1}); stack.push_back({a, it.d + 1});
  }
  st.sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
}
static vector<pair<Vec, Vec>> frontier(int depth, long& pre) {
  Vec lo, hi; lo.fill(0); hi.fill(1);
  for (int k = 0; k < 7; k++) {
    lo[2 * k] = max(0.0, ANCH[k][0] - Lthr); hi[2 * k] = min(1.0, ANCH[k][0] + Lthr);
    lo[2 * k + 1] = max(0.0, ANCH[k][1] - Lthr); hi[2 * k + 1] = min(1.0, ANCH[k][1] + Lthr);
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
      lock_guard<mutex> g(mx); int dn = ++done;
      fprintf(fo, "{\"i\": %d, \"nodes\": %ld, \"W\": %ld, \"E\": %ld, \"G\": %ld, \"Q\": %ld, \"N\": %ld, \"A\": %ld, \"capped\": %d, \"open\": %ld, \"maxd\": %d, \"sec\": %.2f, \"lo\": [",
              i, st.nodes, st.W, st.E, st.G, st.Q, st.Nn, st.A, st.capped, st.open, st.maxd, st.sec);
      for (int k = 0; k < N; k++) fprintf(fo, "%.17g%s", boxes[i].first[k], k < N - 1 ? ", " : "], \"hi\": [");
      for (int k = 0; k < N; k++) fprintf(fo, "%.17g%s", boxes[i].second[k], k < N - 1 ? ", " : "]}\n");
      fflush(fo);
      printf("SUBTREE %d/%zu i=%d nodes %ld capped %d open %ld maxd %d sec %.1f\n", dn, boxes.size(), i, st.nodes, st.capped, st.open, st.maxd, st.sec);
      fflush(stdout);
    }
  };
  vector<thread> th; for (int t = 0; t < nth; t++) th.emplace_back(worker);
  for (auto& t : th) t.join();
  fclose(fo);
  if (DUMPF) fflush(DUMPF);
  Stats tot; int ncap = 0;
  for (auto& s : res) { tot.nodes += s.nodes; tot.W += s.W; tot.E += s.E; tot.G += s.G; tot.Q += s.Q; tot.A += s.A; tot.Nn += s.Nn; tot.open += s.open; ncap += s.capped; tot.maxd = max(tot.maxd, s.maxd); }
  double wall = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  printf("TOTAL nodes %ld (+%ld pre = %ld) W %ld E %ld G %ld Q %ld N %ld A %ld capped_subtrees %d open %ld maxdepth %d subtrees %zu wall %.0fs\n",
         tot.nodes, pre, tot.nodes + pre, tot.W, tot.E, tot.G, tot.Q, tot.Nn, tot.A, ncap, tot.open, tot.maxd, boxes.size(), wall);
}
static void parse_opts(int argc, char** argv, int from, string& out, int& maxsub) {
  for (int a = from; a < argc; a++) {
    string s = argv[a];
    if (s == "nonf") OPT_NF = false;
    else if (s == "norlp") OPT_RLP = false;
    else if (s == "nolag") OPT_LAG = false;
    else if (s == "anch") OPT_ANCH = true;
    else if (s.rfind("nfcut=", 0) == 0) { NFCUT.clear(); stringstream ss(s.substr(6)); string t; while (getline(ss, t, ',')) NFCUT.push_back(atof(t.c_str())); }
    else if (s.rfind("out=", 0) == 0) out = s.substr(4);
    else if (s.rfind("maxsub=", 0) == 0) maxsub = atoi(s.c_str() + 7);
    else if (s.rfind("lookk=", 0) == 0) LOOKK = atoi(s.c_str() + 6);
    else if (s.rfind("wfrac=", 0) == 0) WFRAC = atof(s.c_str() + 6);
    else if (s.rfind("dump=", 0) == 0) { DUMPD = atoi(s.c_str() + 5); if (!DUMPF) DUMPF = fopen("probe_data/loc8_dump.txt", "w"); }
    else if (s.rfind("dumpf=", 0) == 0) { DUMPF = fopen(s.c_str() + 6, "w"); }
    else if (s.rfind("dumpk=", 0) == 0) DUMPK = atol(s.c_str() + 6);
    else { fprintf(stderr, "unknown option %s\n", s.c_str()); exit(1); }
  }
}
static int mode_of(const string& s) {
  if (s == "look") return 1; if (s == "look16") { LOOKK = 16; return 1; } if (s == "wide") return 0;
  if (s == "lookm") return 2; if (s == "lookm16") { LOOKK = 16; return 2; }
  fprintf(stderr, "bad split\n"); exit(1);
}

int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: see header\n"); return 1; }
  string cmd = argv[1]; load_consts(argv[2]); build_ct(); build_ring();
  if (cmd == "check") {   // per box: node_test result + components on the input box
    auto boxes = read_boxes(argv[3]); string out; int ms = 0; parse_opts(argc, argv, 4, out, ms);
    for (auto& bx : boxes) {
      NT r = node_test(bx.first, bx.second);
      double c[N], w[N]; for (int i = 0; i < N; i++) { c[i] = (bx.first[i] + bx.second[i]) / 2; w[i] = (bx.second[i] - bx.first[i]) / 2; }
      double lb = leaf_bound(c, w, L2);
      int kr = -1, rl = -1;
      for (auto& e : ACC) {
        double d = 0; for (int i = 0; i < N; i++) d = max(d, max(fabs(bx.first[i] - e.cen[i]), fabs(bx.second[i] - e.cen[i])));
        if (d > NFR) continue;
        Vec mlo, mhi; to_ms(bx.first, bx.second, e, mlo, mhi);
        kr = kkt_radial(mlo, mhi); rl = radial_lp(mlo, mhi); break;
      }
      printf("%c %.17g %d %d", r.why, lb, kr, rl);
      for (int i = 0; i < N; i++) printf(" %.17g", r.lo[i]);
      for (int i = 0; i < N; i++) printf(" %.17g", r.hi[i]);
      printf("\n");
    }
    return 0;
  }
  if (cmd == "run") {     // ./loc8 run CONSTS nthreads depth cap tlim split [opts]
    int nth = atoi(argv[3]), depth = atoi(argv[4]); long cap = atol(argv[5]); double tlim = atof(argv[6]);
    int mode = mode_of(argv[7]); string out = "probe_data/loc8_run.jsonl"; int maxsub = 0; parse_opts(argc, argv, 8, out, maxsub);
    long pre; auto level = frontier(depth, pre);
    printf("L=%.16g frontier %zu boxes after %ld pre-nodes; split %s lookk %d nf %d rlp %d lag %d anch %d nfcut %zu\n", Lthr, level.size(), pre, argv[7], LOOKK, OPT_NF, OPT_RLP, OPT_LAG, OPT_ANCH, NFCUT.size());
    fflush(stdout);
    if (maxsub > 0 && (int)level.size() > maxsub) level.resize(maxsub);
    run_many(level, nth, cap, tlim, mode, out, pre);
    return 0;
  }
  if (cmd == "sub") {     // ./loc8 sub CONSTS boxes nthreads cap tlim split [opts]
    auto boxes = read_boxes(argv[3]); int nth = atoi(argv[4]); long cap = atol(argv[5]); double tlim = atof(argv[6]);
    int mode = mode_of(argv[7]); string out = "probe_data/loc8_sub.jsonl"; int maxsub = 0; parse_opts(argc, argv, 8, out, maxsub);
    printf("sub: %zu root boxes; split %s lookk %d nf %d rlp %d lag %d nfcut %zu\n", boxes.size(), argv[7], LOOKK, OPT_NF, OPT_RLP, OPT_LAG, NFCUT.size());
    run_many(boxes, nth, cap, tlim, mode, out, 0);
    return 0;
  }
  fprintf(stderr, "unknown command\n"); return 1;
}
