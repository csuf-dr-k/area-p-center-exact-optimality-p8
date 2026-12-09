// Discovery tool (NOT part of any proof): landscape census for the 8-center covering of the
// unit square.  Lloyd-type fixed-point iteration: each center moves (damped) to the center of
// the minimum enclosing circle of its Voronoi cell.  Output: one line per run,
// "covrad x0 y0 ... x7 y7".
// build: g++ -O2 -std=c++17 -o lloyd8 lloyd8.cpp ; usage: ./lloyd8 seed nruns [maxcovrad] > out.txt
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std;
const int P = 8;
struct V { double x, y; };
typedef vector<V> Poly;
static Poly clipHalf(const Poly& poly, double a, double b, double c) {  // keep a*x+b*y <= c
  Poly out; int n = poly.size();
  for (int k = 0; k < n; k++) {
    V p = poly[k], q = poly[(k + 1) % n];
    double fp = a * p.x + b * p.y - c, fq = a * q.x + b * q.y - c;
    if (fp <= 0) out.push_back(p);
    if (fp * fq < 0) { double t = fp / (fp - fq); out.push_back({p.x + (q.x - p.x) * t, p.y + (q.y - p.y) * t}); }
  }
  return out;
}
static void cells(const double* F, vector<Poly>& C) {
  C.assign(P, Poly());
  for (int i = 0; i < P; i++) {
    Poly poly = {{0, 0}, {1, 0}, {1, 1}, {0, 1}};
    for (int j = 0; j < P && !poly.empty(); j++) {
      if (j == i) continue;
      double a = 2 * (F[2 * j] - F[2 * i]), b = 2 * (F[2 * j + 1] - F[2 * i + 1]);
      double c = F[2 * j] * F[2 * j] + F[2 * j + 1] * F[2 * j + 1] - F[2 * i] * F[2 * i] - F[2 * i + 1] * F[2 * i + 1];
      poly = clipHalf(poly, a, b, c);
    }
    C[i] = poly;
  }
}
static double farR(const Poly& p, double cx, double cy) {
  double r = 0; for (auto& v : p) r = max(r, (v.x - cx) * (v.x - cx) + (v.y - cy) * (v.y - cy)); return r;
}
static void mec(const Poly& p, double& cx, double& cy) {
  int n = p.size(); double best = 1e18; cx = cy = 0;
  if (n == 0) return;
  for (auto& v : p) { cx += v.x; cy += v.y; } cx /= n; cy /= n; best = farR(p, cx, cy);
  for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
    double x = (p[i].x + p[j].x) / 2, y = (p[i].y + p[j].y) / 2, r = farR(p, x, y);
    if (r < best - 1e-18) { best = r; cx = x; cy = y; }
  }
  for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) for (int k = j + 1; k < n; k++) {
    double m11 = 2 * (p[j].x - p[i].x), m12 = 2 * (p[j].y - p[i].y), m21 = 2 * (p[k].x - p[i].x), m22 = 2 * (p[k].y - p[i].y);
    double r1 = p[j].x * p[j].x + p[j].y * p[j].y - p[i].x * p[i].x - p[i].y * p[i].y;
    double r2 = p[k].x * p[k].x + p[k].y * p[k].y - p[i].x * p[i].x - p[i].y * p[i].y;
    double d = m11 * m22 - m12 * m21; if (fabs(d) < 1e-15) continue;
    double x = (r1 * m22 - r2 * m12) / d, y = (m11 * r2 - m21 * r1) / d, r = farR(p, x, y);
    if (r < best - 1e-18) { best = r; cx = x; cy = y; }
  }
}
int main(int argc, char** argv) {
  int seed = atoi(argv[1]), runs = atoi(argv[2]); double thr = argc > 3 ? atof(argv[3]) : 1.0;
  mt19937_64 rng(seed); uniform_real_distribution<double> U(0, 1);
  vector<Poly> C;
  for (int r = 0; r < runs; r++) {
    double F[2 * P], G[2 * P];
    for (int k = 0; k < 2 * P; k++) F[k] = U(rng);
    for (int it = 0; it < 3000; it++) {
      cells(F, C); double ch = 0;
      for (int i = 0; i < P; i++) {
        double cx, cy;
        if (C[i].empty()) { cx = U(rng); cy = U(rng); } else mec(C[i], cx, cy);
        cx = min(1.0, max(0.0, cx)); cy = min(1.0, max(0.0, cy));
        G[2 * i] = 0.5 * F[2 * i] + 0.5 * cx; G[2 * i + 1] = 0.5 * F[2 * i + 1] + 0.5 * cy;
        ch = max(ch, max(fabs(G[2 * i] - F[2 * i]), fabs(G[2 * i + 1] - F[2 * i + 1])));
      }
      for (int k = 0; k < 2 * P; k++) F[k] = G[k];
      if (ch < 1e-13) break;
    }
    cells(F, C); double R2 = 0;
    for (int i = 0; i < P; i++) R2 = max(R2, farR(C[i], F[2 * i], F[2 * i + 1]));
    if (sqrt(R2) > thr) continue;
    printf("%.12f", sqrt(R2)); for (int k = 0; k < 2 * P; k++) printf(" %.12f", F[k]); printf("\n");
  }
}
