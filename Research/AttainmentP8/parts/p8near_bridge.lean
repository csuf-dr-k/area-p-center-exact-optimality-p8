
/-! # P8N: radial leaves as regions of the p = 8 localization checker

A radial leaf of the localization tree is a tree-frame box `B : P8X.Box8` whose image under one of the two
acceptance symmetries (a symmetry of the square plus a relabeling of the facilities) lies in the near-field
cube around the reference point `x0` of a near-field certificate `nf : P8Rad.NF`.  `rad_good` turns a passing
per-box check `nf.radOK` for the mapped box into `P8X.Good Ln Ld Goal B` for EVERY goal (the box contains no
covering at all), so radial leaves enter the checker `P8X.runP3` as regions (instruction `R`). -/

namespace P8N

open P8X P8Rad

/-- a symmetry of the square (reflections first, then the optional swap) with a facility relabeling -/
structure Sym where
  sw : Bool
  rx : Bool
  ry : Bool
  perm : Fin 8 → Fin 8
  pinv : Fin 8 → Fin 8

def Sym.ok (S : Sym) : Bool :=
  (List.finRange 8).all fun m => decide (S.perm (S.pinv m) = m) && decide (S.pinv (S.perm m) = m)

def symP (S : Sym) (p : ℝ × ℝ) : ℝ × ℝ :=
  if S.sw then ((if S.ry then 1 - p.2 else p.2), (if S.rx then 1 - p.1 else p.1))
  else ((if S.rx then 1 - p.1 else p.1), (if S.ry then 1 - p.2 else p.2))

theorem symP_dist (S : Sym) (p q : ℝ × ℝ) : P8X.sqDist (symP S p) (symP S q) = P8X.sqDist p q := by
  unfold symP P8X.sqDist
  cases S.sw <;> cases S.rx <;> cases S.ry <;> simp <;> ring

theorem symP_surj (S : Sym) (x : ℝ × ℝ) (hx : P8X.inUnitSquare x) :
    ∃ y, P8X.inUnitSquare y ∧ symP S y = x := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have key : ∀ (t : ℝ) (b : Bool), 0 ≤ t → t ≤ 1 →
      0 ≤ (if b then 1 - t else t) ∧ (if b then 1 - t else t) ≤ 1 ∧
      (if b then 1 - (if b then 1 - t else t) else (if b then 1 - t else t)) = t := by
    intro t b h0 h1; cases b <;> simp <;> constructor <;> linarith
  by_cases hs : S.sw = true
  · obtain ⟨a1, a2, a3⟩ := key x.2 S.rx h3 h4
    obtain ⟨b1, b2, b3⟩ := key x.1 S.ry h1 h2
    refine ⟨((if S.rx then 1 - x.2 else x.2), (if S.ry then 1 - x.1 else x.1)), ⟨a1, a2, b1, b2⟩, ?_⟩
    unfold symP; simp only [hs, ite_true]; rw [a3, b3]
  · have hs' : S.sw = false := by simpa using hs
    obtain ⟨a1, a2, a3⟩ := key x.1 S.rx h1 h2
    obtain ⟨b1, b2, b3⟩ := key x.2 S.ry h3 h4
    refine ⟨((if S.rx then 1 - x.1 else x.1), (if S.ry then 1 - x.2 else x.2)), ⟨a1, a2, b1, b2⟩, ?_⟩
    unfold symP; simp only [hs', Bool.false_eq_true, ite_false]; rw [a3, b3]

/-- tree component feeding MS component `c` -/
def srcC (S : Sym) (c : Fin 2) : Fin 2 := if S.sw then (if c = 0 then 1 else 0) else c
def refl (S : Sym) (cc : Fin 2) : Bool := if cc = 0 then S.rx else S.ry

def tlo (r : NRect) (cc : Fin 2) : ℚ := if cc = 0 then (r.x0 : ℚ) / SC else (r.y0 : ℚ) / SC
def thi (r : NRect) (cc : Fin 2) : ℚ := if cc = 0 then (r.x1 : ℚ) / SC else (r.y1 : ℚ) / SC

def cmp (c : Fin 2) (p : ℝ × ℝ) : ℝ := if c = 0 then p.1 else p.2

def comp (i : Fin 16) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

def msLo (S : Sym) (x0 : Fin 16 → ℚ) (B : Box8) (i : Fin 16) : ℚ :=
  (if refl S (srcC S (comp i)) then 1 - thi (B.get (S.pinv (facI i))) (srcC S (comp i))
    else tlo (B.get (S.pinv (facI i))) (srcC S (comp i))) - x0 i

def msHi (S : Sym) (x0 : Fin 16 → ℚ) (B : Box8) (i : Fin 16) : ℚ :=
  (if refl S (srcC S (comp i)) then 1 - tlo (B.get (S.pinv (facI i))) (srcC S (comp i))
    else thi (B.get (S.pinv (facI i))) (srcC S (comp i))) - x0 i

theorem cmp_symP (S : Sym) (c : Fin 2) (p : ℝ × ℝ) :
    cmp c (symP S p) = if refl S (srcC S c) then 1 - cmp (srcC S c) p else cmp (srcC S c) p := by
  unfold cmp symP refl srcC
  fin_cases c <;> cases S.sw <;> cases S.rx <;> cases S.ry <;> simp

theorem zIn_cmp (r : NRect) (p : ℝ × ℝ) (h : zIn r p) (cc : Fin 2) :
    ((tlo r cc : ℚ) : ℝ) ≤ cmp cc p ∧ cmp cc p ≤ ((thi r cc : ℚ) : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hS := SC_pos
  unfold tlo thi cmp
  fin_cases cc
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    push_cast
    constructor
    · rw [div_le_iff₀ hS]; linarith
    · rw [le_div_iff₀ hS]; linarith
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
    push_cast
    constructor
    · rw [div_le_iff₀ hS]; linarith
    · rw [le_div_iff₀ hS]; linarith

theorem rad_good (nf : NF) (hP : nf.ok) (Ln Ld : ℕ) (hLd : 0 < Ld)
    (hL : nf.L2 = (Ln : ℚ) ^ 2 / (Ld : ℚ) ^ 2) (S : Sym) (hS : S.ok = true) (B : Box8) (kap : ℚ)
    (ds Pv : Fin 16 → ℚ) (hb : nf.radOK (msLo S nf.x0 B) (msHi S nf.x0 B) kap ds Pv = true)
    (Goal : (Fin 8 → P8X.RealPoint) → Prop) : Good Ln Ld Goal B := by
  intro F hF r hr _ hcov
  exfalso
  have hSo : ∀ m, S.perm (S.pinv m) = m ∧ S.pinv (S.perm m) = m := by
    intro m
    unfold Sym.ok at hS; rw [List.all_eq_true] at hS
    have := hS m (List.mem_finRange m)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
    exact this
  -- the mapped configuration and its displacement
  set F' : Fin 8 → ℝ × ℝ := fun m => symP S (F (S.pinv m)) with hF'
  set d : V := fun i => cmp (comp i) (F' (facI i)) - (nf.x0 i : ℝ) with hd
  have hcfg : ∀ m, P8Rad.cfg nf.x0 d m = F' m := by
    intro m
    have e0 : facI (P8Rad.idx m 0) = m := by ext; simp [facI, P8Rad.idx]
    have e1 : facI (P8Rad.idx m 1) = m := by ext; simp only [facI, P8Rad.idx]; omega
    have c0 : comp (P8Rad.idx m 0) = 0 := by ext; simp [comp, P8Rad.idx]
    have c1 : comp (P8Rad.idx m 1) = 1 := by ext; simp [comp, P8Rad.idx]
    unfold P8Rad.cfg
    simp only [hd, e0, e1, c0, c1, cmp]
    ext <;> simp
  apply radial_excl nf hP (msLo S nf.x0 B) (msHi S nf.x0 B) kap ds Pv hb d _ r
  · -- r² ≤ L2
    rw [hL]
    have hLd' : (0 : ℝ) < (Ld : ℝ) ^ 2 := by positivity
    push_cast
    rw [le_div_iff₀ hLd']
    linarith
  · -- covering
    intro x hx
    obtain ⟨y, hy, rfl⟩ := symP_surj S x hx
    obtain ⟨j, hj⟩ := hcov y hy
    refine ⟨S.perm j, ?_⟩
    rw [hcfg]
    simp only [hF', (hSo j).2]
    have := symP_dist S y (F j)
    unfold P8Rad.sqDist
    unfold P8X.sqDist at this hj
    linarith
  · -- box membership
    intro i
    have hz := zIn_cmp _ _ (hF (S.pinv (facI i))) (srcC S (comp i))
    have hc := cmp_symP S (comp i) (F (S.pinv (facI i)))
    simp only [hd, hF']
    rw [hc]
    unfold msLo msHi
    cases hrf : refl S (srcC S (comp i))
    · simp only [Bool.false_eq_true, ite_false]
      push_cast
      constructor <;> linarith [hz.1, hz.2]
    · simp only [ite_true]
      push_cast
      constructor <;> linarith [hz.1, hz.2]

end P8N
