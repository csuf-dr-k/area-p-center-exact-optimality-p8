#!/usr/bin/env python3
# Copied from the session scratchpad into the project (own code, untrusted until Lean).
"""Generate parts/J_bridge.lean: the polynomial bridge P8F.P28 R8 = 0 (own code, untrusted until Lean).

Data: integer shape numerators pA..pD (a = pA(r)/DN, ...), reconstructed modulo primes and verified
exactly over Q (shape identities f_i(pA/DN, pB/DN, pC/DN, pD/DN, r) == 0 mod P28).  Lean re-checks every
identity by `ring`, the root enclosure by kernel interval evaluation (`PE.posB`, `decide +kernel`) and
the sign change of P28 by `norm_num`.
usage: gen_bridge.py bridge_data.pkl root_iv.pkl OUT.lean
"""
import sys, pickle
from fractions import Fraction as Fr
import sympy as sp
from sympy import QQ, ZZ

CO = [16,-448,5312,-42400,275368,-1149520,1983264,1454904,-9608359,40979416,-156419796,-85939696,
      1520647364,-1614074304,-2118065856,4165942016,-20361006976,48683897856,60092338176,-266335027200,
      25000870912,495949447168,-104762015744,-583206961152,-187925004288,974294876160,-69986156544,
      -684913065984,309841625088]   # P8F.P28, ascending (= literature_p8_polynomial.json)
MQ = [Fr(3892359894466132844129150406717775580146988581922347833599569455269667095384589, 25*10**78),
      Fr(162971446989867964271922551722102522767689576589445566220062748177855245921283, 78125*10**73),
      Fr(493564376461524971911472484567175483105400739471422484742548921430751541740811, 2*10**78),
      Fr(17939330303642032658504922529494120043602253734054616846745483265132641181396511, 10**80),
      Fr(26030010588652494367050864655163060377584407105988691790762263654205796133745859, 10**80)]
EPS = Fr(1, 10**40)
L0, H0 = Fr(6507502647, 25000000000), Fr(2603001059, 10000000000)

def rq(q):
    q = Fr(q)
    if q.denominator == 1: return f'({q.numerator} : ℚ)'
    return f'(({q.numerator} : ℚ) / {q.denominator})'
def rr(q):
    q = Fr(q)
    if q.denominator == 1: return f'({q.numerator} : ℝ)'
    return f'(({q.numerator} : ℝ) / {q.denominator})'
def poly(cs, v='r'):
    terms = []
    for k, c in enumerate(cs):
        if c == 0: continue
        terms.append(f'({c} : ℝ)' if k == 0 else (f'({c} : ℝ) * {v}' if k == 1 else f'({c} : ℝ) * {v} ^ {k}'))
    return ' + '.join(terms)
def horner_pe(cs, var):
    h = f'(.cst {rq(cs[-1])})'
    for c in reversed(cs[:-1]):
        h = f'(.add (.mul {h} (.var {var})) (.cst {rq(c)}))'
    return h
def imul(p, q):
    pr = [p[0]*q[0], p[0]*q[1], p[1]*q[0], p[1]*q[1]]; return (min(pr), max(pr))
def horner_iv(cs, I):
    h = (Fr(cs[-1]), Fr(cs[-1]))
    for c in reversed(cs[:-1]):
        m = imul(h, I); h = (m[0]+c, m[1]+c)
    return h

def main():
    bd = pickle.load(open(sys.argv[1], 'rb')); ri = pickle.load(open(sys.argv[2], 'rb'))
    Dn, ints = bd['Dn'], bd['ints']; lo, hi = ri['lo'], ri['hi']
    r = sp.symbols('r')
    M = sp.Poly(list(reversed(CO)), r, domain=QQ)
    A, B, C, Dd = [sp.Poly(list(reversed(row)), r, domain=ZZ) for row in ints]
    R = sp.Poly(r, r, domain=ZZ); DD = sp.Poly(Dn, r, domain=ZZ)
    nums = [A**2 + B**2 - DD**2*R**2,
            4*C**2 + (DD-4*B)**2 - 4*DD**2*R**2,
            4*Dd**2 + (DD-4*A)**2 - 4*DD**2*R**2,
            (DD-2*C)**2 + (DD-2*Dd-2*DD*R)**2 - 4*DD**2*R**2,
            A*Dd*(DD-4*B)*(DD-2*C) - B*C*(DD-4*A)*(DD-2*Dd-2*DD*R)]
    quots = []
    for v in nums:
        q, rem = sp.Poly(v, r, domain=QQ).div(M)
        assert rem.is_zero
        qc = [Fr(int(sp.Rational(c).p), int(sp.Rational(c).q)) for c in reversed(q.all_coeffs())]
        assert all(c.denominator == 1 for c in qc)
        quots.append([int(c) for c in qc])
    # exact checks of the claims Lean will re-check
    P = lambda x: sum(c*x**k for k, c in enumerate(CO))
    assert P(lo) > 0 > P(hi)
    assert MQ[4] - EPS <= lo and hi <= MQ[4] + EPS
    I = (lo, hi)
    K = []
    for i, cs in enumerate(ints):
        v = horner_iv(cs, I)
        Klo, Khi = Dn*(MQ[i]-EPS), Dn*(MQ[i]+EPS)
        assert v[0] - Klo > 0 and Khi - v[1] > 0
        K.append((Klo, Khi))
    J = (L0, H0); n = len(CO)-1
    q = horner_iv(CO[n:], J)
    for k in range(n-2, -1, -1):
        m = imul(q, J); bk = horner_iv(CO[k+1:], J); q = (m[0]+bk[0], m[1]+bk[1])
    assert q[1] < 0
    D = f'({Dn} : ℝ)'
    o = []
    o.append('''/-!
# Polynomial bridge: `R8` is the root of the degree-28 literature polynomial `P8F.P28`

`P8F.P28` is the polynomial of the completed p = 8 project (`Research/AttainmentP8/parts/Family.lean.part`);
its coefficients equal `data/literature_p8_polynomial.json` of the handoff (checked by the generator).

Proof.  `pA … pD` are integer polynomials of degree 27 such that, with `DN` their common denominator,
`(pA r / DN, pB r / DN, pC r / DN, pD r / DN, r)` solves the system `sys` whenever `P28 r = 0`
(identities `id1 … idg`, each `numerator = quotient * P28 r`, checked by `ring`).  A real root `ρ` of
`P28` lies in an interval of width `10⁻⁶⁰` (sign change by `norm_num`, intermediate value theorem); kernel
interval evaluation (`PE.posB`, `decide +kernel`) puts the shape point at `ρ` inside the frozen box `Bx`.
Uniqueness of the root in `Bx` (`C0`) gives `xs = xr ρ`, hence `R8 = ρ` and `P28 R8 = 0`.  Finally
`P28 r - P28 s = (r - s) * DQ r s` with `DQ < 0` on the literature interval (kernel interval check), so
`R8` is the only root of `P28` there.

Generated by `generators/gen_bridge.py` (own code).
-/

namespace P8E
''')
    for nm, row in zip(['pA', 'pB', 'pC', 'pD'], ints):
        o.append(f'/-- Shape numerator (integer coefficients, ascending powers). -/')
        o.append(f'noncomputable def {nm} (r : ℝ) : ℝ :=\n  ' + poly(row))
        o.append('')
    lhs = [f'pA r ^ 2 + pB r ^ 2 - {D} ^ 2 * r ^ 2',
           f'4 * pC r ^ 2 + ({D} - 4 * pB r) ^ 2 - 4 * {D} ^ 2 * r ^ 2',
           f'4 * pD r ^ 2 + ({D} - 4 * pA r) ^ 2 - 4 * {D} ^ 2 * r ^ 2',
           f'({D} - 2 * pC r) ^ 2 + ({D} - 2 * pD r - 2 * {D} * r) ^ 2 - 4 * {D} ^ 2 * r ^ 2',
           f'pA r * pD r * ({D} - 4 * pB r) * ({D} - 2 * pC r) -\n      pB r * pC r * ({D} - 4 * pA r) * ({D} - 2 * pD r - 2 * {D} * r)']
    used = [['pA', 'pB'], ['pB', 'pC'], ['pA', 'pD'], ['pC', 'pD'], ['pA', 'pB', 'pC', 'pD']]
    names = ['id1', 'id2', 'id3', 'id4', 'idg']
    for nm, l, u, qc in zip(names, lhs, used, quots):
        o.append(f'lemma {nm} (r : ℝ) :\n    {l} =\n      ({poly(qc)}) * P8F.P28 r := by')
        o.append(f'  unfold P8F.P28 {" ".join(u)}')
        o.append('  ring')
        o.append('')
    o.append(f'''/-- The shape point. -/
noncomputable def xr (r : ℝ) : Fin 5 → ℝ := ![pA r / {D}, pB r / {D}, pC r / {D}, pD r / {D}, r]

lemma sys_xr (r : ℝ) (h : P8F.P28 r = 0) : sys (xr r) = 0 := by
  have e1 := id1 r
  have e2 := id2 r
  have e3 := id3 r
  have e4 := id4 r
  have eg := idg r
  rw [h, mul_zero] at e1 e2 e3 e4 eg
  have h0 : f1 (pA r / {D}) (pB r / {D}) (pC r / {D}) (pD r / {D}) r = 0 := by
    unfold f1
    linear_combination (1 / {D} ^ 2) * e1
  have h1 : f2 (pA r / {D}) (pB r / {D}) (pC r / {D}) (pD r / {D}) r = 0 := by
    unfold f2
    linear_combination (1 / (4 * {D} ^ 2)) * e2
  have h2 : f3 (pA r / {D}) (pB r / {D}) (pC r / {D}) (pD r / {D}) r = 0 := by
    unfold f3
    linear_combination (1 / (4 * {D} ^ 2)) * e3
  have h3 : f4 (pA r / {D}) (pB r / {D}) (pC r / {D}) (pD r / {D}) r = 0 := by
    unfold f4
    linear_combination (1 / (4 * {D} ^ 2)) * e4
  have h4 : g0 (pA r / {D}) (pB r / {D}) (pC r / {D}) (pD r / {D}) r = 0 := by
    unfold g0
    linear_combination (1 / (4 * {D} ^ 4)) * eg
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
''')
    LO, HI = rr(lo), rr(hi)
    o.append(f'''/-! ### A real root of `P28` in an interval of width `10⁻⁶⁰` -/

lemma P28_lo : 0 < P8F.P28 {LO} := by
  unfold P8F.P28
  norm_num

lemma P28_hi : P8F.P28 {HI} < 0 := by
  unfold P8F.P28
  norm_num

lemma P28_cont : Continuous P8F.P28 := by
  unfold P8F.P28
  fun_prop

lemma root_ex : ∃ ρ : ℝ, {LO} ≤ ρ ∧ ρ ≤ {HI} ∧ P8F.P28 ρ = 0 := by
  have hsub := intermediate_value_Icc' (show {LO} ≤ {HI} by norm_num) P28_cont.continuousOn
  obtain ⟨ρ, ⟨h1, h2⟩, h3⟩ := hsub ⟨P28_hi.le, P28_lo.le⟩
  exact ⟨ρ, h1, h2, h3⟩

/-! ### The shape point at the root lies in the frozen box -/

/-- One-variable environment. -/
noncomputable def env0 (ρ : ℝ) : ℕ → ℝ := fun i => if i = 0 then ρ else 0

/-- The root interval as a one-variable box. -/
def BR : List (ℚ × ℚ) := [({rq(lo)}, {rq(hi)})]

lemma inBR (ρ : ℝ) (h1 : {LO} ≤ ρ) (h2 : ρ ≤ {HI}) : InB BR (env0 ρ) := by
  intro i
  cases i with
  | zero =>
    simp only [BR, env0, List.getD_cons_zero, ↓reduceIte]
    push_cast
    exact ⟨h1, h2⟩
  | succ n => simp [BR, env0]

lemma bpos (e : PE) (ρ t : ℝ) (hB : InB BR (env0 ρ)) (ht : e.ev (env0 ρ) = t)
    (hc : e.posB BR = true) : 0 < t :=
  ht ▸ PE.posB_sound BR _ hB e hc
''')
    pn = ['pA', 'pB', 'pC', 'pD']
    for i, cs in enumerate(ints):
        Klo, Khi = K[i]
        h = horner_pe(cs, 0)
        o.append(f'lemma s{i}lo (ρ : ℝ) (hB : InB BR (env0 ρ)) : 0 < {pn[i]} ρ - {rr(Klo)} :=')
        o.append(f'  bpos (.sub {h} (.cst {rq(Klo)})) ρ _ hB\n    (by simp [PE.ev, env0, {pn[i]}]; ring) (by decide +kernel)')
        o.append('')
        o.append(f'lemma s{i}hi (ρ : ℝ) (hB : InB BR (env0 ρ)) : 0 < {rr(Khi)} - {pn[i]} ρ :=')
        o.append(f'  bpos (.sub (.cst {rq(Khi)}) {h}) ρ _ hB\n    (by simp [PE.ev, env0, {pn[i]}]; ring) (by decide +kernel)')
        o.append('')
    o.append(f'''lemma xr_mem (ρ : ℝ) (h1 : {LO} ≤ ρ) (h2 : ρ ≤ {HI}) : xr ρ ∈ Bx := by
  have hB := inBR ρ h1 h2
  have a0 := s0lo ρ hB
  have b0 := s0hi ρ hB
  have a1 := s1lo ρ hB
  have b1 := s1hi ρ hB
  have a2 := s2lo ρ hB
  have b2 := s2hi ρ hB
  have a3 := s3lo ρ hB
  have b3 := s3hi ρ hB
  refine (mem_Bx_iff _).2 fun i => ?_
  fin_cases i
  · show (mQ 0 : ℝ) - 1 / 10 ^ 40 ≤ pA ρ / {D} ∧ pA ρ / {D} ≤ (mQ 0 : ℝ) + 1 / 10 ^ 40
    norm_num [mQ]
    constructor <;> linarith
  · show (mQ 1 : ℝ) - 1 / 10 ^ 40 ≤ pB ρ / {D} ∧ pB ρ / {D} ≤ (mQ 1 : ℝ) + 1 / 10 ^ 40
    norm_num [mQ]
    constructor <;> linarith
  · show (mQ 2 : ℝ) - 1 / 10 ^ 40 ≤ pC ρ / {D} ∧ pC ρ / {D} ≤ (mQ 2 : ℝ) + 1 / 10 ^ 40
    norm_num [mQ]
    constructor <;> linarith
  · show (mQ 3 : ℝ) - 1 / 10 ^ 40 ≤ pD ρ / {D} ∧ pD ρ / {D} ≤ (mQ 3 : ℝ) + 1 / 10 ^ 40
    norm_num [mQ]
    constructor <;> linarith
  · show (mQ 4 : ℝ) - 1 / 10 ^ 40 ≤ ρ ∧ ρ ≤ (mQ 4 : ℝ) + 1 / 10 ^ 40
    norm_num [mQ]
    constructor <;> linarith

/-- **Bridge, part 1.**  `R8` is a root of the literature polynomial. -/
theorem R8_root : P8F.P28 R8 = 0 := by
  obtain ⟨ρ, h1, h2, h3⟩ := root_ex
  have hx : xs = xr ρ := C0.unique xs_spec ⟨xr_mem ρ h1 h2, sys_xr ρ h3⟩
  have hR : R8 = ρ := by
    show xs 4 = ρ
    rw [hx]
    rfl
  rw [hR]
  exact h3
''')
    # divided difference
    n = len(CO) - 1
    q = horner_pe(CO[n:], 0)
    for k in range(n-2, -1, -1):
        q = f'(.add (.mul {q} (.var 1)) {horner_pe(CO[k+1:], 0)})'
    o.append(f'''/-! ### Uniqueness of the root in the literature interval -/

/-- Divided difference of `P28` (synthetic division; variable 0 = `r`, variable 1 = `s`). -/
def DQpe : PE := {q}

/-- Two-variable environment. -/
noncomputable def envL (r s : ℝ) : ℕ → ℝ
  | 0 => r
  | 1 => s
  | _ => 0

/-- The literature interval, twice. -/
def BL : List (ℚ × ℚ) := [({rq(L0)}, {rq(H0)}), ({rq(L0)}, {rq(H0)})]

lemma P28_sub (r s : ℝ) : P8F.P28 r - P8F.P28 s = (r - s) * DQpe.ev (envL r s) := by
  simp only [DQpe, PE.ev, envL]
  norm_num
  unfold P8F.P28
  ring

lemma inBL (r s : ℝ) (hr1 : {rr(L0)} ≤ r) (hr2 : r ≤ {rr(H0)}) (hs1 : {rr(L0)} ≤ s)
    (hs2 : s ≤ {rr(H0)}) : InB BL (envL r s) := by
  intro i
  match i with
  | 0 =>
    show (((BL.getD 0 (0, 0)).1 : ℚ) : ℝ) ≤ r ∧ r ≤ (((BL.getD 0 (0, 0)).2 : ℚ) : ℝ)
    simp only [BL, List.getD_cons_zero]
    push_cast
    exact ⟨hr1, hr2⟩
  | 1 =>
    show (((BL.getD 1 (0, 0)).1 : ℚ) : ℝ) ≤ s ∧ s ≤ (((BL.getD 1 (0, 0)).2 : ℚ) : ℝ)
    simp only [BL, List.getD_cons_succ, List.getD_cons_zero]
    push_cast
    exact ⟨hs1, hs2⟩
  | n + 2 =>
    show (((BL.getD (n + 2) (0, 0)).1 : ℚ) : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (((BL.getD (n + 2) (0, 0)).2 : ℚ) : ℝ)
    simp [BL]

lemma DQ_neg (r s : ℝ) (hr1 : {rr(L0)} ≤ r) (hr2 : r ≤ {rr(H0)}) (hs1 : {rr(L0)} ≤ s)
    (hs2 : s ≤ {rr(H0)}) : DQpe.ev (envL r s) < 0 := by
  have h := PE.posB_sound BL (envL r s) (inBL r s hr1 hr2 hs1 hs2) (.neg DQpe) (by decide +kernel)
  simp only [PE.ev] at h
  linarith

/-- **Bridge.**  `R8` is a root of `P8F.P28`, lies in the literature isolating interval, and is the only
root of `P8F.P28` there. -/
theorem bridge : P8F.P28 R8 = 0 ∧ {rr(L0)} ≤ R8 ∧ R8 ≤ {rr(H0)} ∧
    ∀ r : ℝ, {rr(L0)} ≤ r → r ≤ {rr(H0)} → P8F.P28 r = 0 → r = R8 := by
  have hb := R8_bd
  have hl : {rr(L0)} ≤ R8 := by linarith [hb.1]
  have hh : R8 ≤ {rr(H0)} := by linarith [hb.2]
  refine ⟨R8_root, hl, hh, fun r h1 h2 h3 => ?_⟩
  have e := P28_sub r R8
  rw [h3, R8_root, sub_zero] at e
  have hn := DQ_neg r R8 h1 h2 hl hh
  rcases mul_eq_zero.1 e.symm with h | h
  · linarith
  · linarith

end P8E
''')
    open(sys.argv[3], 'w').write('\n'.join(o))
    print('wrote', sys.argv[3], sum(len(x) for x in o), 'chars')

if __name__ == '__main__':
    main()
