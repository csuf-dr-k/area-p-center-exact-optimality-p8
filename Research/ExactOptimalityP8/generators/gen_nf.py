"""Generate parts/G_nf.lean: the near-field theorem NF on the product of the robust boxes P8R.msBox (own code).

Adapted from Research/ExactOptimalityP9/generators/gen_nf.py (2026-12-05) to p = 8 and the orientation/labels of
the completed p = 8 project.  For centers G with G i in P8R.msBox i (half-width 1/400 around the rational
P8R.msCenter), the ten weighted contact points of the stress S1 are realized as tie points (8 side points of
bisectors, 2 circumcenters) that lie in Q and whose designated owners are nearest among all eight centers.  Each
polynomial sign condition is certified by the kernel interval evaluator applied to its exact Taylor expansion around
the box center (variables enter as x_k - c_k); the identity with the geometric expression is checked by `ring`.
Simp sets contain exactly the definitions occurring in each statement (no unused simp arguments).
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
# P8R.msCenter (Research/AttainmentP8/parts/Robust.lean.part), exact rationals; P8R.boxHalf = 1/400
MSC = [('208603/1000000', '155694/1000000'), ('791397/1000000', '155694/1000000'),
       ('208603/1000000', '844306/1000000'), ('791397/1000000', '844306/1000000'),
       ('179393/1000000', '1/2'), ('820607/1000000', '1/2'), ('1/2', '246782/1000000'), ('1/2', '753218/1000000')]
H = sp.Rational(1, 400)
CK = [sp.Rational(MSC[k // 2][k % 2]) for k in range(16)]
# contact points (old orientation): owners (first = base owner) and fixed coordinates
INC = [[0, 4], [2, 4], [1, 5], [3, 5], [0, 6], [1, 6], [2, 7], [3, 7], [4, 6, 7], [5, 6, 7]]
V0 = [(0, None), (0, None), (1, None), (1, None), (None, 0), (None, 0), (None, 1), (None, 1), None, None]
X = sp.symbols('x0:16')
P = [(X[2 * i], X[2 * i + 1]) for i in range(8)]
SUB0 = {X[k]: CK[k] for k in range(16)}


def lq(r):
    r = sp.Rational(r)
    return '(%d : ℚ)' % r.p if r.q == 1 else '((%d : ℚ) / %d)' % (r.p, r.q)


def gname(i): return '(G %d)' % i


def geom(j):
    own = INC[j]
    if len(own) == 2:
        p, q = own; (px, py), (qx, qy) = P[p], P[q]; fx, fy = V0[j]
        if fx is not None:
            D = 2 * (qy - py); Ny = ((qx - fx) ** 2 + qy ** 2) - ((px - fx) ** 2 + py ** 2); Nx = fx * D
            dl = 'eDx %s %s' % (gname(p), gname(q)); nyl = 'eNx %s %s %d' % (gname(p), gname(q), fx)
            return D, Nx, Ny, [1], (dl, '%d * %s' % (fx, dl), nyl, 'sideX %s %s %d' % (gname(p), gname(q), fx))
        D = 2 * (qx - px); Nx = ((qy - fy) ** 2 + qx ** 2) - ((py - fy) ** 2 + px ** 2); Ny = fy * D
        dl = 'eDy %s %s' % (gname(p), gname(q)); nxl = 'eNy %s %s %d' % (gname(p), gname(q), fy)
        return D, Nx, Ny, [0], (dl, nxl, '%d * %s' % (fy, dl), 'sideY %s %s %d' % (gname(p), gname(q), fy))
    p, q, r = own; (px, py), (qx, qy), (rx, ry) = P[p], P[q], P[r]
    Aq = (qx ** 2 + qy ** 2) - (px ** 2 + py ** 2); Ar = (rx ** 2 + ry ** 2) - (px ** 2 + py ** 2)
    D = 2 * ((qx - px) * (ry - py) - (qy - py) * (rx - px)); Nx = Aq * (ry - py) - Ar * (qy - py); Ny = (qx - px) * Ar - (rx - px) * Aq
    args = '%s %s %s' % (gname(p), gname(q), gname(r))
    return D, Nx, Ny, [0, 1], ('cD ' + args, 'cNx ' + args, 'cNy ' + args, 'circ ' + args)


minmargin = [None]


def centered_pe(expr):
    d = sp.symbols('d0:16')
    e = sp.expand(expr.subs({X[k]: CK[k] + d[k] for k in range(16)}))
    Pd = sp.Poly(e, *d)
    parts = []
    for mon, co in Pd.terms():
        fac = []
        for k, ex in enumerate(mon):
            if ex == 0: continue
            dk = '(.sub (.var %d) (.cst %s))' % (k, lq(CK[k]))
            if ex == 1: fac.append(dk)
            elif ex == 2: fac.append('(.sq %s)' % dk)
            else:
                t = '(.sq %s)' % dk
                for _ in range(ex - 2): t = '(.mul %s %s)' % (t, dk)
                fac.append(t)
        if not fac: parts.append('(.cst %s)' % lq(co)); continue
        t = fac[0]
        for f in fac[1:]: t = '(.mul %s %s)' % (t, f)
        parts.append('(.mul (.cst %s) %s)' % (lq(co), t))
    while len(parts) > 1:
        nxt = [('(.add %s %s)' % (parts[i], parts[i + 1])) for i in range(0, len(parts) - 1, 2)]
        if len(parts) % 2: nxt.append(parts[-1])
        parts = nxt
    c0 = Pd.coeff_monomial(1)
    lb = c0 - sum(abs(c) * H ** sum(m) for m, c in Pd.terms() if sum(m) > 0)
    assert lb > 0, ('Taylor bound fails', expr)
    rel = lb / c0
    if minmargin[0] is None or rel < minmargin[0][0]: minmargin[0] = (float(rel), float(lb), float(c0))
    return parts[0], lb


def needed(stmt):
    """definitions occurring in the statement text (cNx/cNy unfold to cA)"""
    out = ['PE.ev', 'envG']
    for nm in ['eDx', 'eNx', 'eDy', 'eNy', 'cD', 'cNx', 'cNy', 'phiL']:
        if (nm + ' ') in stmt: out.append(nm)
    if 'cNx ' in stmt or 'cNy ' in stmt: out.append('cA')
    return out


L = []
w = L.append
w('''/-!
# Near-field theorem on the product of the robust boxes `P8R.msBox`

`NB` is the set of center tuples whose 16 coordinates lie in the closed boxes of half-width `1/400` around the
rational centers `P8R.msCenter` of the completed p = 8 project (`nb_of_msBox`).  On `NB` the ten weighted contact
points of the stress `S1` are realized by tie points (eight side points of bisectors and two circumcenters) that lie
in `Q` and whose designated owners are nearest among all eight centers: polynomial sign conditions, each certified by
kernel interval evaluation of its exact Taylor expansion around the box center.  Covering then bounds every weighted
contact by `r ^ 2`, and `S1` gives `R8 ^ 2 ≤ r ^ 2`, hence `R8 ≤ r` (theorem `NF`).  Generated by
`generators/gen_nf.py` (adapted from the P9 project).  The geometric helper lemmas below (`orient`, `cD`, `cA`,
`cNx`, `cNy`, `circ`, `circ_lin`, `circ_eq_q`, `circ_eq_r` from `Research/ExactOptimalityP9/parts/D_geom.lean`;
`eDx` … `le_of_sub_pos` from `Research/ExactOptimalityP9/parts/G_nf.lean`) are reused verbatim, with `Cover Q G r`
over `Fin 9` replaced by `Fin 8` in `owner_le`.
-/

namespace P8E

open PC

/-! ## Orientation and circumcenters (reused from P9 `D_geom.lean`) -/

/-- Twice the signed area of the triangle `(a, b, c)`. -/
def orient (a b c : Pt) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Circumcenter of `p q r` (meaningful when `orient p q r ≠ 0`). -/
def cD (p q r : Pt) : ℝ := 2 * ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1))
def cA (p q : Pt) : ℝ := (q.1 ^ 2 + q.2 ^ 2) - (p.1 ^ 2 + p.2 ^ 2)
def cNx (p q r : Pt) : ℝ := cA p q * (r.2 - p.2) - cA p r * (q.2 - p.2)
def cNy (p q r : Pt) : ℝ := (q.1 - p.1) * cA p r - (r.1 - p.1) * cA p q
noncomputable def circ (p q r : Pt) : Pt := (cNx p q r * (cD p q r)⁻¹, cNy p q r * (cD p q r)⁻¹)

lemma circ_lin (p q r : Pt) (h : orient p q r ≠ 0) :
    2 * ((q.1 - p.1) * (circ p q r).1 + (q.2 - p.2) * (circ p q r).2) = cA p q ∧
    2 * ((r.1 - p.1) * (circ p q r).1 + (r.2 - p.2) * (circ p q r).2) = cA p r := by
  have hD : cD p q r ≠ 0 := by
    unfold cD; unfold orient at h; intro h0; apply h; linarith
  have k1 : 2 * ((q.1 - p.1) * cNx p q r + (q.2 - p.2) * cNy p q r) = cA p q * cD p q r := by
    unfold cNx cNy cD; ring
  have k2 : 2 * ((r.1 - p.1) * cNx p q r + (r.2 - p.2) * cNy p q r) = cA p r * cD p q r := by
    unfold cNx cNy cD; ring
  simp only [circ]
  constructor
  · calc 2 * ((q.1 - p.1) * (cNx p q r * (cD p q r)⁻¹) + (q.2 - p.2) * (cNy p q r * (cD p q r)⁻¹))
        = (2 * ((q.1 - p.1) * cNx p q r + (q.2 - p.2) * cNy p q r)) * (cD p q r)⁻¹ := by ring
      _ = cA p q := by rw [k1, mul_assoc, mul_inv_cancel₀ hD, mul_one]
  · calc 2 * ((r.1 - p.1) * (cNx p q r * (cD p q r)⁻¹) + (r.2 - p.2) * (cNy p q r * (cD p q r)⁻¹))
        = (2 * ((r.1 - p.1) * cNx p q r + (r.2 - p.2) * cNy p q r)) * (cD p q r)⁻¹ := by ring
      _ = cA p r := by rw [k2, mul_assoc, mul_inv_cancel₀ hD, mul_one]

lemma circ_eq_q (p q r : Pt) (h : orient p q r ≠ 0) : sqd (circ p q r) p = sqd (circ p q r) q := by
  have h1 := (circ_lin p q r h).1
  have e : sqd (circ p q r) p - sqd (circ p q r) q
      = -cA p q + 2 * ((q.1 - p.1) * (circ p q r).1 + (q.2 - p.2) * (circ p q r).2) := by
    unfold sqd cA; ring
  linarith

lemma circ_eq_r (p q r : Pt) (h : orient p q r ≠ 0) : sqd (circ p q r) p = sqd (circ p q r) r := by
  have h1 := (circ_lin p q r h).2
  have e : sqd (circ p q r) p - sqd (circ p q r) r
      = -cA p r + 2 * ((r.1 - p.1) * (circ p q r).1 + (r.2 - p.2) * (circ p q r).2) := by
    unfold sqd cA; ring
  linarith

/-! ## Tie points on the sides (reused from P9 `G_nf.lean`) -/

def eDx (p q : Pt) : ℝ := 2 * (q.2 - p.2)
def eNx (p q : Pt) (X : ℝ) : ℝ := ((q.1 - X) ^ 2 + q.2 ^ 2) - ((p.1 - X) ^ 2 + p.2 ^ 2)
/-- Point of the side `x = X` equidistant from `p` and `q`. -/
noncomputable def sideX (p q : Pt) (X : ℝ) : Pt := (X, eNx p q X * (eDx p q)⁻¹)
def eDy (p q : Pt) : ℝ := 2 * (q.1 - p.1)
def eNy (p q : Pt) (Y : ℝ) : ℝ := ((q.2 - Y) ^ 2 + q.1 ^ 2) - ((p.2 - Y) ^ 2 + p.1 ^ 2)
/-- Point of the side `y = Y` equidistant from `p` and `q`. -/
noncomputable def sideY (p q : Pt) (Y : ℝ) : Pt := (eNy p q Y * (eDy p q)⁻¹, Y)

lemma sideX_2 (p q : Pt) (X : ℝ) (h : eDx p q ≠ 0) : (sideX p q X).2 * eDx p q = eNx p q X := by
  simp only [sideX]; rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

lemma sideY_1 (p q : Pt) (Y : ℝ) (h : eDy p q ≠ 0) : (sideY p q Y).1 * eDy p q = eNy p q Y := by
  simp only [sideY]; rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

lemma sideX_eq (p q : Pt) (X : ℝ) (h : eDx p q ≠ 0) : sqd (sideX p q X) p = sqd (sideX p q X) q := by
  have h2 := sideX_2 p q X h
  have e1 : (sideX p q X).1 = X := rfl
  unfold sqd; rw [e1]; unfold eDx eNx at h2
  linear_combination h2

lemma sideY_eq (p q : Pt) (Y : ℝ) (h : eDy p q ≠ 0) : sqd (sideY p q Y) p = sqd (sideY p q Y) q := by
  have h1 := sideY_1 p q Y h
  have e2 : (sideY p q Y).2 = Y := rfl
  unfold sqd; rw [e2]; unfold eDy eNy at h1
  linear_combination h1

lemma circ_1 (p q r : Pt) (h : cD p q r ≠ 0) : (circ p q r).1 * cD p q r = cNx p q r := by
  simp only [circ]; rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

lemma circ_2 (p q r : Pt) (h : cD p q r ≠ 0) : (circ p q r).2 * cD p q r = cNy p q r := by
  simp only [circ]; rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

lemma orient_ne (p q r : Pt) (h : cD p q r ≠ 0) : orient p q r ≠ 0 := by
  intro h0; apply h; unfold cD; unfold orient at h0; linarith

/-! ## Distance comparison through the polynomial `phiL` (reused from P9 `G_nf.lean`) -/

def phiL (D Nx Ny : ℝ) (p l : Pt) : ℝ :=
  D * ((l.1 ^ 2 + l.2 ^ 2) - (p.1 ^ 2 + p.2 ^ 2)) - 2 * (Nx * (l.1 - p.1) + Ny * (l.2 - p.2))

lemma far_of (w p l : Pt) (D Nx Ny : ℝ) (h1 : w.1 * D = Nx) (h2 : w.2 * D = Ny) :
    D * (sqd w l - sqd w p) = phiL D Nx Ny p l := by
  unfold sqd phiL
  linear_combination (-2 * (l.1 - p.1)) * h1 + (-2 * (l.2 - p.2)) * h2

lemma le_of_phi (w p l : Pt) (D Nx Ny : ℝ) (h1 : w.1 * D = Nx) (h2 : w.2 * D = Ny)
    (hD : 0 < D) (hP : 0 < phiL D Nx Ny p l) : sqd w p ≤ sqd w l := by
  have e := far_of w p l D Nx Ny h1 h2
  rw [← e] at hP
  nlinarith

lemma le_of_phi' (w p l : Pt) (D Nx Ny : ℝ) (h1 : w.1 * D = Nx) (h2 : w.2 * D = Ny)
    (hD : 0 < -D) (hP : 0 < -phiL D Nx Ny p l) : sqd w p ≤ sqd w l := by
  have e := far_of w p l D Nx Ny h1 h2
  rw [← e] at hP
  nlinarith

lemma inQ_of (v D N : ℝ) (hv : v * D = N) (hD : 0 < D) (h0 : 0 < N) (h1 : 0 < D - N) :
    0 ≤ v ∧ v ≤ 1 := by
  constructor <;> nlinarith

lemma inQ_of' (v D N : ℝ) (hv : v * D = N) (hD : 0 < -D) (h0 : 0 < -N) (h1 : 0 < -(D - N)) :
    0 ≤ v ∧ v ≤ 1 := by
  constructor <;> nlinarith

lemma owner_le {G : Fin 8 → Pt} {r : ℝ} (hc : Cover Q G r) (w : Pt) (hw : w ∈ Q) (o : Fin 8)
    (hmin : ∀ k, sqd w (G o) ≤ sqd w (G k)) : sqd w (G o) ≤ r ^ 2 := by
  obtain ⟨k, hk⟩ := hc.2 w hw
  exact (hmin k).trans hk

/-! ## The near-field box -/
''')
w('/-- Coordinates of a center tuple as an environment for the interval evaluator. -/')
w('noncomputable def envG (G : Fin 8 → Pt) : ℕ → ℝ := fun n =>\n  [%s].getD n 0' % ', '.join(
    '(G %d).%d' % (k // 2, k % 2 + 1) for k in range(16)))
w('/-- The product of the boxes `P8R.msBox i` as a rational interval list (coordinates `2i`, `2i+1`). -/')
w('def BBN : List (ℚ × ℚ) := [%s]' % ', '.join('(%s, %s)' % (lq(CK[k] - H), lq(CK[k] + H)) for k in range(16)))
w('/-- Center tuples in the near-field box. -/')
w('def NB : Set (Fin 8 → Pt) := {G | InB BBN (envG G)}')
w('''
/-- Every center tuple with `G i ∈ P8R.msBox i` for all `i` lies in `NB`. -/
lemma nb_of_msBox (G : Fin 8 → Pt) (hG : ∀ i, P8R.inRect (P8R.msBox i) (G i)) : G ∈ NB := by''')
for i in range(8):
    w('  have h%d := hG %d' % (i, i))
w('  simp only [P8R.inRect, P8R.msBox, P8R.msCenter, P8R.boxHalf] at %s' % ' '.join('h%d' % i for i in range(8)))
w('  norm_num at %s' % ' '.join('h%d' % i for i in range(8)))
w('  intro n')
w('  match n with')
for k in range(16):
    i, c = k // 2, k % 2
    acc = ('h%d.1' % i, 'h%d.2.1' % i) if c == 0 else ('h%d.2.2.1' % i, 'h%d.2.2.2' % i)
    lem = 'List.getD_cons_zero' if k == 0 else 'List.getD_cons_succ, List.getD_cons_zero'
    w('  | %d => simp only [BBN, envG, %s]; norm_num; exact ⟨by linarith [%s], by linarith [%s]⟩' % (k, lem, acc[0], acc[1]))
w('  | n + 16 => simp [BBN, envG]')
w('lemma gpos (e : PE) (r : ℝ) (G : Fin 8 → Pt) (hG : G ∈ NB) (hr : e.ev (envG G) = r) (hc : e.posB BBN = true) : 0 < r :=\n'
  '  hr ▸ PE.posB_sound BBN _ hG e hc')

nconds = [0]


def cond_lemma(name, stmt, expr):
    pe, lb = centered_pe(expr)
    w('lemma %s (G : Fin 8 → Pt) (hG : G ∈ NB) : %s :=\n  gpos %s _ G hG (by simp [%s]; ring) (by decide +kernel)'
      % (name, stmt, pe, ', '.join(needed(stmt))))
    nconds[0] += 1


vert_info = {}
for j in range(10):
    own = INC[j]
    D, Nx, Ny, comps, (dl, nxl, nyl, wl) = geom(j)
    s = 1 if D.subs(SUB0) > 0 else -1
    vert_info[j] = (s, comps)
    neg = (lambda t: t) if s == 1 else (lambda t: '-(%s)' % t)
    cond_lemma('nD%d' % j, '0 < %s' % neg(dl), s * D)
    for c in comps:
        Nc, ncl = (Nx, nxl) if c == 0 else (Ny, nyl)
        cond_lemma('nQ%d_%d_0' % (j, c), '0 < %s' % neg(ncl), s * Nc)
        cond_lemma('nQ%d_%d_1' % (j, c), '0 < %s' % neg('%s - %s' % (dl, ncl)), s * (D - Nc))
    o = own[0]
    for l in range(8):
        if l in own: continue
        phi = D * ((P[l][0] ** 2 + P[l][1] ** 2) - (P[o][0] ** 2 + P[o][1] ** 2)) - 2 * (Nx * (P[l][0] - P[o][0]) + Ny * (P[l][1] - P[o][1]))
        cond_lemma('nL%d_%d' % (j, l), '0 < %s' % neg('phiL (%s) (%s) (%s) (G %d) (G %d)' % (dl, nxl, nyl, o, l)), s * phi)

WLT = {}
for j in range(10):
    own = INC[j]; o = own[0]
    D, Nx, Ny, comps, (dl, nxl, nyl, wl) = geom(j)
    WLT[j] = wl
    concl = ' ∧ '.join('sqd (%s) (G %d) ≤ r ^ 2' % (wl, i) for i in own)
    w('lemma nv%d (G : Fin 8 → Pt) (hG : G ∈ NB) (r : ℝ) (hc : Cover Q G r) :\n    %s := by' % (j, concl))
    s, comps = vert_info[j]
    w('  have hD := nD%d G hG' % j)
    w('  have hD0 : %s ≠ 0 := by intro h0; rw [h0] at hD; norm_num at hD' % dl)
    PRIME = '' if s == 1 else "'"
    if len(own) == 3:
        args = '(G %d) (G %d) (G %d)' % tuple(own)
        w('  have h1 := circ_1 %s hD0' % args)
        w('  have h2 := circ_2 %s hD0' % args)
        w('  have eq_q := circ_eq_q %s (orient_ne %s hD0)' % (args, args))
        w('  have eq_r := circ_eq_r %s (orient_ne %s hD0)' % (args, args))
        w('  have a := inQ_of%s _ _ _ h1 hD (nQ%d_0_0 G hG) (nQ%d_0_1 G hG)' % (PRIME, j, j))
        w('  have b := inQ_of%s _ _ _ h2 hD (nQ%d_1_0 G hG) (nQ%d_1_1 G hG)' % (PRIME, j, j))
        w('  have hQ : %s ∈ Q := ⟨a.1, a.2, b.1, b.2⟩' % wl)
        eqs = {own[1]: 'eq_q', own[2]: 'eq_r'}
    else:
        p, q = own; fx, fy = V0[j]
        if fx is not None:
            w('  have h2 := sideX_2 (G %d) (G %d) %d hD0' % (p, q, fx))
            w('  have h1 : (%s).1 * %s = %d * %s := rfl' % (wl, dl, fx, dl))
            w('  have eq_q := sideX_eq (G %d) (G %d) %d hD0' % (p, q, fx))
            w('  have b := inQ_of%s _ _ _ h2 hD (nQ%d_1_0 G hG) (nQ%d_1_1 G hG)' % (PRIME, j, j))
            w('  have hQ : %s ∈ Q := ⟨by simp [sideX], by simp [sideX], b.1, b.2⟩' % wl)
        else:
            w('  have h1 := sideY_1 (G %d) (G %d) %d hD0' % (p, q, fy))
            w('  have h2 : (%s).2 * %s = %d * %s := rfl' % (wl, dl, fy, dl))
            w('  have eq_q := sideY_eq (G %d) (G %d) %d hD0' % (p, q, fy))
            w('  have a := inQ_of%s _ _ _ h1 hD (nQ%d_0_0 G hG) (nQ%d_0_1 G hG)' % (PRIME, j, j))
            w('  have hQ : %s ∈ Q := ⟨a.1, a.2, by simp [sideY], by simp [sideY]⟩' % wl)
        eqs = {q: 'eq_q'}
    w('  have hmin : ∀ k, sqd (%s) (G %d) ≤ sqd (%s) (G k) := by' % (wl, o, wl))
    w('    intro k; fin_cases k')
    for k in range(8):
        if k == o: w('    · exact le_refl _')
        elif k in own: w('    · exact le_of_eq %s' % eqs[k])
        else: w('    · exact le_of_phi%s _ _ _ _ _ _ h1 h2 hD (nL%d_%d G hG)' % (PRIME, j, k))
    w('  have h3 := owner_le hc _ hQ %d hmin' % o)
    parts = ['h3'] + ['(by rw [← %s]; exact h3)' % eqs[i] for i in own[1:]]
    w('  exact ⟨%s⟩' % ', '.join(parts))

# NF theorem
w('''
/-- **Near-field theorem.**  Every covering of `Q` by eight disks of radius `r` whose centers lie in the robust boxes
`P8R.msBox` of the completed p = 8 project (center `i` in box `i`) has `R8 ≤ r`. -/
theorem NF (G : Fin 8 → Pt) (hG : ∀ i, P8R.inRect (P8R.msBox i) (G i)) (r : ℝ) (hc : Cover Q G r) : R8 ≤ r := by
  have hN := nb_of_msBox G hG''')
for j in range(10): w('  have v%d := nv%d G hN r hc' % (j, j))
wit = ['(%s).2' % WLT[j] for j in range(4)] + ['(%s).1' % WLT[j] for j in range(4, 8)] + [WLT[8], WLT[9]]
accs = []
for j in range(10):
    n = len(INC[j])
    for k in range(n):
        accs.append('v%d' % j + ('.2' * k) + ('.1' if k < n - 1 else ''))
w('  have h := S1 G %s\n    (r ^ 2) %s' % (' '.join('(%s)' % t for t in wit), ' '.join(accs)))
w('  have hr := hc.1')
w('  nlinarith [R8_pos]')
w('\nend P8E\n')
open(os.path.join(HERE, '..', 'parts', 'G_nf.lean'), 'w').write('\n'.join(L))
print('wrote G_nf.lean', len(L), 'lines;', nconds[0], 'conditions; min relative Taylor margin', minmargin[0])
