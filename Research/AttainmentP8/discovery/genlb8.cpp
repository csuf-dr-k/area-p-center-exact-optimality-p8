// Discovery tool (NOT part of any proof): cost probe for an exclusion branch-and-bound
// lower bound rho_8(Q) >= L, ported from the p = 6 generator (genlb2.cpp, NonAttainmentP6).
// Engine: witness exclusion (a point at distance > L from every facility box), certified
// single-coverer contraction, widest-coordinate split.  Seven anchors pairwise > 2L apart
// label seven facilities; the eighth facility ranges over the whole square.
// Counts nodes only (no certificate is written).  Floating point; NOT a proof.
// build: g++ -O2 -std=c++17 -o genlb8 genlb8.cpp ; usage: ./genlb8 L [nodecap]
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <array>
#include <algorithm>
#include <chrono>
using namespace std;
const int P = 8;
typedef array<double, 4 * P> Box;
static double L, L2e, THR = 0.02;
static long nodes = 0, wits = 0, cons = 0, spls = 0, cap = 0; static int maxdepth = 0;
static const double ANCH[7][2] = {{0.2679, 0.0}, {1.0, 0.7321}, {0.0, 1.0}, {0.9905, 0.0062},
                                  {0.5359, 0.4641}, {0.0, 0.4641}, {0.5359, 1.0}};
struct Pt { double x, y; };
inline double gap(double a0, double a1, double b0, double b1) { return max(0.0, max(a0 - b1, b0 - a1)); }
inline double md2(const Pt& p, const Box& b, int f) {
  double dx = gap(p.x, p.x, b[4 * f], b[4 * f + 1]), dy = gap(p.y, p.y, b[4 * f + 2], b[4 * f + 3]);
  return dx * dx + dy * dy;
}
static void critpts(const double* F, vector<Pt>& o) {
  o.clear(); o.push_back({0, 0}); o.push_back({1, 0}); o.push_back({0, 1}); o.push_back({1, 1});
  for (int i = 0; i < P; i++) for (int j = i + 1; j < P; j++) {
    double ax = F[2 * i], ay = F[2 * i + 1], bx = F[2 * j], by = F[2 * j + 1];
    double nx = 2 * (bx - ax), ny = 2 * (by - ay), c = bx * bx + by * by - ax * ax - ay * ay;
    for (int e = 0; e < 4; e++) {
      if (e < 2) { double xv = e; if (fabs(ny) > 1e-14) { double t = (c - nx * xv) / ny; if (t >= 0 && t <= 1) o.push_back({xv, t}); } }
      else { double yv = e - 2; if (fabs(nx) > 1e-14) { double t = (c - ny * yv) / nx; if (t >= 0 && t <= 1) o.push_back({t, yv}); } }
    }
  }
  for (int i = 0; i < P; i++) for (int j = i + 1; j < P; j++) for (int k = j + 1; k < P; k++) {
    double ax = F[2 * i], ay = F[2 * i + 1], bx = F[2 * j], by = F[2 * j + 1], cx = F[2 * k], cy = F[2 * k + 1];
    double m11 = 2 * (bx - ax), m12 = 2 * (by - ay), m21 = 2 * (cx - ax), m22 = 2 * (cy - ay);
    double r1 = bx * bx + by * by - ax * ax - ay * ay, r2 = cx * cx + cy * cy - ax * ax - ay * ay, d = m11 * m22 - m12 * m21;
    if (fabs(d) < 1e-14) continue;
    double px = (r1 * m22 - r2 * m12) / d, py = (m11 * r2 - m21 * r1) / d;
    if (px >= 0 && px <= 1 && py >= 0 && py <= 1) o.push_back({px, py});
  }
}
static const double OFF[] = {1e-5, 3e-5, 1e-4, 3e-4, 1e-3, 3e-3, 1e-2, 3e-2};
static void samples(const Box& b, vector<Pt>& S) {
  double F[2 * P];
  for (int f = 0; f < P; f++) { F[2 * f] = (b[4 * f] + b[4 * f + 1]) / 2; F[2 * f + 1] = (b[4 * f + 2] + b[4 * f + 3]) / 2; }
  vector<Pt> C; critpts(F, C); S.clear();
  for (int i = 0; i <= 20; i++) for (int j = 0; j <= 20; j++) S.push_back({i / 20.0, j / 20.0});
  for (const Pt& p : C) {
    double m = 1e9;
    for (int f = 0; f < P; f++) { double dx = p.x - F[2 * f], dy = p.y - F[2 * f + 1]; m = min(m, dx * dx + dy * dy); }
    if (m < (L - 0.03) * (L - 0.03)) continue;
    S.push_back(p);
    for (double o : OFF) for (int k = 0; k < 16; k++) {
      double a = k * M_PI / 8;
      S.push_back({min(1.0, max(0.0, p.x + o * cos(a))), min(1.0, max(0.0, p.y + o * sin(a)))});
    }
  }
}
static bool solve(Box b, int depth) {
  nodes++; maxdepth = max(maxdepth, depth);
  if (cap && nodes > cap) return false;
  vector<Pt> S;
  for (int round = 0; round < 12; round++) {
    samples(b, S);
    for (const Pt& p : S) {
      bool far = true;
      for (int f = 0; f < P && far; f++) if (md2(p, b, f) <= L2e) far = false;
      if (far) { wits++; return true; }
    }
    bool any = false;
    for (int f = 0; f < P; f++) {
      double best[4] = {b[4 * f], b[4 * f + 1], b[4 * f + 2], b[4 * f + 3]}; int who[4] = {-1, -1, -1, -1};
      for (int s = 0; s < (int)S.size(); s++) {
        const Pt& p = S[s]; bool single = true;
        for (int g = 0; g < P && single; g++) if (g != f && md2(p, b, g) <= L2e) single = false;
        if (!single) continue;
        double dym = gap(p.y, p.y, b[4 * f + 2], b[4 * f + 3]), dxm = gap(p.x, p.x, b[4 * f], b[4 * f + 1]);
        if (dym * dym >= L2e || dxm * dxm >= L2e) continue;
        double rx = sqrt(L2e - dym * dym), ry = sqrt(L2e - dxm * dxm);
        double nx0 = p.x - rx, nx1 = p.x + rx, ny0 = p.y - ry, ny1 = p.y + ry;
        if (nx0 > best[0]) { best[0] = nx0; who[0] = s; }
        if (nx1 < best[1]) { best[1] = nx1; who[1] = s; }
        if (ny0 > best[2]) { best[2] = ny0; who[2] = s; }
        if (ny1 < best[3]) { best[3] = ny1; who[3] = s; }
      }
      double wx = b[4 * f + 1] - b[4 * f], wy = b[4 * f + 3] - b[4 * f + 2];
      for (int d = 0; d < 4; d++) {
        if (who[d] < 0) continue;
        double w = (d < 2) ? wx : wy, imp = fabs(best[d] - b[4 * f + d]);
        if (imp < max(1e-7, THR * w)) continue;
        b[4 * f + d] = best[d]; cons++;
        if (b[4 * f] > b[4 * f + 1] || b[4 * f + 2] > b[4 * f + 3]) return true;  // empty facility box
        any = true;
      }
    }
    if (!any) break;
  }
  int bf = 0, ba = 0; double bw = -1;
  for (int f = 0; f < P; f++) for (int a = 0; a < 2; a++) {
    double w = b[4 * f + 2 * a + 1] - b[4 * f + 2 * a]; if (w > bw) { bw = w; bf = f; ba = a; }
  }
  if (depth > 400 || bw < 1e-9) { fprintf(stderr, "FAIL depth %d\n", depth); return false; }
  double m = (b[4 * bf + 2 * ba] + b[4 * bf + 2 * ba + 1]) / 2;
  spls++;
  Box b1 = b, b2 = b; b1[4 * bf + 2 * ba + 1] = m; b2[4 * bf + 2 * ba] = m;
  return solve(b1, depth + 1) && solve(b2, depth + 1);
}
int main(int argc, char** argv) {
  L = atof(argv[1]); cap = argc > 2 ? atol(argv[2]) : 0; L2e = (L + 1e-9) * (L + 1e-9);
  Box b;
  for (int k = 0; k < 7; k++) {
    b[4 * k] = max(0.0, ANCH[k][0] - L); b[4 * k + 1] = min(1.0, ANCH[k][0] + L);
    b[4 * k + 2] = max(0.0, ANCH[k][1] - L); b[4 * k + 3] = min(1.0, ANCH[k][1] + L);
  }
  b[28] = 0; b[29] = 1; b[30] = 0; b[31] = 1;
  auto t0 = chrono::steady_clock::now();
  bool ok = solve(b, 0);
  double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  printf("L=%.5f %s nodes=%ld wits=%ld cons=%ld spls=%ld maxdepth=%d time=%.1fs\n", L, ok ? "DONE" : "CAPPED", nodes, wits,
         cons, spls, maxdepth, sec);
}
