import Mathlib

/-!
# P8Rad: near-field (radial) exclusion for the p = 8 localization (2026-12-01)

Formal counterpart of the radial leaf of the discovery engine `discovery/loc8r.cpp`, redesigned so that
the kernel only checks rational data (no Taylor theorem, no fourth-derivative grid):

* Displacements `d : Fin 16 → ℝ` from a rational reference point `x0` near the Melissen–Schuur-type optimum;
  facility `m` sits at `(x0 (2m) + d (2m), x0 (2m+1) + d (2m+1))`.
* Each of ten contacts `k` has three facility slots (the third is a dummy for edge contacts), six local
  variables `z a = d (g a)`, and a POLYNOMIAL witness point `p_k(z)` of degree ≤ 3 (the third-order Taylor
  polynomial of the exact edge point / circumcentre, rounded; any polynomial is admissible).
* If the square is covered at radius `r`, each witness is covered; the non-defining facilities are far
  on the whole near-field cube, so a defining facility covers it.  The owner's squared distance is
  bounded below by its expansion with the square of the degree ≥ 2 part dropped; the other defining
  facilities differ from the owner by a polynomial `E` that is tiny below degree 4.
* Weighted by the KKT multipliers: `c0 + lin·d + dᵀ Hq d + C(d) + quartic ≤ 0`.
* The cubic form is controlled by a spectral certificate in H-normalized coordinates:
  `C(d)² ≤ γ' (dᵀ Hq d)³`.  Per box: `κ² ≥ γ' · max dᵀ|Hq|d`, a quartic coupling `Σ P_i d_i²`, and a convex
  quadratic lower bound at a rational point `d*`.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P8Rad

open Finset

abbrev RealPoint := ℝ × ℝ

def sqDist (x y : RealPoint) : ℝ :=
  (x.1 - y.1)^2 + (x.2 - y.2)^2

def inUnitSquare (x : RealPoint) : Prop :=
  0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1

abbrev V := Fin 16 → ℝ
abbrev Z := Fin 6 → ℝ

/-! ## 1. Forms in the six local variables -/

def f1 (B : Fin 6 → ℚ) (z : Z) : ℝ := ∑ a, (B a : ℝ) * z a
def f2 (Q : Fin 6 → Fin 6 → ℚ) (z : Z) : ℝ := ∑ a, ∑ b, (Q a b : ℝ) * (z a * z b)
def f3 (T : Fin 6 → Fin 6 → Fin 6 → ℚ) (z : Z) : ℝ :=
  ∑ a, ∑ b, ∑ e, (T a b e : ℝ) * (z a * z b * z e)

theorem f1_add (u v : Fin 6 → ℚ) (z : Z) : f1 (fun a => u a + v a) z = f1 u z + f1 v z := by
  unfold f1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_; push_cast; ring

theorem f2_add (u v : Fin 6 → Fin 6 → ℚ) (z : Z) :
    f2 (fun a b => u a b + v a b) z = f2 u z + f2 v z := by
  unfold f2; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_; push_cast; ring

theorem f3_add (u v : Fin 6 → Fin 6 → Fin 6 → ℚ) (z : Z) :
    f3 (fun a b e => u a b e + v a b e) z = f3 u z + f3 v z := by
  unfold f3; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_; push_cast; ring

theorem f1_smul (s : ℚ) (u : Fin 6 → ℚ) (z : Z) : f1 (fun a => s * u a) z = (s : ℝ) * f1 u z := by
  unfold f1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_; push_cast; ring

theorem f2_smul (s : ℚ) (u : Fin 6 → Fin 6 → ℚ) (z : Z) :
    f2 (fun a b => s * u a b) z = (s : ℝ) * f2 u z := by
  unfold f2; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_; push_cast; ring

theorem f3_smul (s : ℚ) (u : Fin 6 → Fin 6 → Fin 6 → ℚ) (z : Z) :
    f3 (fun a b e => s * u a b e) z = (s : ℝ) * f3 u z := by
  unfold f3; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_; push_cast; ring

/-- product of two linear forms -/
theorem f1_mul_f1 (u v : Fin 6 → ℚ) (z : Z) : f1 u z * f1 v z = f2 (fun a b => u a * v b) z := by
  unfold f1 f2; rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; push_cast; ring

/-- product of a linear and a quadratic form -/
theorem f1_mul_f2 (u : Fin 6 → ℚ) (Q : Fin 6 → Fin 6 → ℚ) (z : Z) :
    f1 u z * f2 Q z = f3 (fun a b e => u a * Q b e) z := by
  unfold f1 f2 f3; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_; push_cast; ring

/-- symmetrization of a cubic coefficient tensor does not change the cubic form -/
def sym3 (T : Fin 6 → Fin 6 → Fin 6 → ℚ) (a b e : Fin 6) : ℚ :=
  (T a b e + T a e b + T b a e + T b e a + T e a b + T e b a) / 6

theorem f3_perm_sum (T : Fin 6 → Fin 6 → Fin 6 → ℚ) (z : Z) :
    f3 (fun a b e => T a e b) z = f3 T z ∧ f3 (fun a b e => T b a e) z = f3 T z ∧
    f3 (fun a b e => T b e a) z = f3 T z ∧ f3 (fun a b e => T e a b) z = f3 T z ∧
    f3 (fun a b e => T e b a) z = f3 T z := by
  unfold f3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun e _ => by ring
  · -- (a,b,e) ↦ T b e a : rename
    calc ∑ a, ∑ b, ∑ e, (T b e a : ℝ) * (z a * z b * z e)
        = ∑ b, ∑ a, ∑ e, (T b e a : ℝ) * (z a * z b * z e) := Finset.sum_comm
      _ = ∑ b, ∑ e, ∑ a, (T b e a : ℝ) * (z a * z b * z e) :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ =>
          Finset.sum_congr rfl fun a _ => by ring
  · calc ∑ a, ∑ b, ∑ e, (T e a b : ℝ) * (z a * z b * z e)
        = ∑ a, ∑ e, ∑ b, (T e a b : ℝ) * (z a * z b * z e) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ e, ∑ a, ∑ b, (T e a b : ℝ) * (z a * z b * z e) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => by ring
  · calc ∑ a, ∑ b, ∑ e, (T e b a : ℝ) * (z a * z b * z e)
        = ∑ a, ∑ e, ∑ b, (T e b a : ℝ) * (z a * z b * z e) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ e, ∑ a, ∑ b, (T e b a : ℝ) * (z a * z b * z e) := Finset.sum_comm
      _ = ∑ e, ∑ b, ∑ a, (T e b a : ℝ) * (z a * z b * z e) :=
          Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun a _ => by ring

theorem f3_sym3 (T : Fin 6 → Fin 6 → Fin 6 → ℚ) (z : Z) : f3 (sym3 T) z = f3 T z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := f3_perm_sum T z
  have e : f3 (sym3 T) z = (1 / 6 : ℚ) * (f3 T z + f3 (fun a b e => T a e b) z +
      f3 (fun a b e => T b a e) z + f3 (fun a b e => T b e a) z + f3 (fun a b e => T e a b) z +
      f3 (fun a b e => T e b a) z) := by
    unfold sym3 f3
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun e _ => ?_
    push_cast; ring
  rw [e, h1, h2, h3, h4, h5]; push_cast; ring

theorem f2_sym (Q : Fin 6 → Fin 6 → ℚ) (z : Z) :
    f2 (fun a b => (Q a b + Q b a) / 2) z = f2 Q z := by
  have h : f2 (fun a b => Q b a) z = f2 Q z := by
    unfold f2; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have e : f2 (fun a b => (Q a b + Q b a) / 2) z = (1 / 2 : ℚ) * (f2 Q z + f2 (fun a b => Q b a) z) := by
    unfold f2; simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast; ring
  rw [e, h]; push_cast; ring

/-! ## 2. Bounds of forms on boxes -/

theorem abs_f1_le (B : Fin 6 → ℚ) (z : Z) (m : Fin 6 → ℝ) (hz : ∀ a, |z a| ≤ m a) :
    |f1 B z| ≤ ∑ a, |(B a : ℝ)| * m a := by
  unfold f1
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz a) (abs_nonneg _)

theorem abs_f2_le (Q : Fin 6 → Fin 6 → ℚ) (z : Z) (m : Fin 6 → ℝ) (hz : ∀ a, |z a| ≤ m a) :
    |f2 Q z| ≤ ∑ a, ∑ b, |(Q a b : ℝ)| * (m a * m b) := by
  unfold f2
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hz a) (hz b) (abs_nonneg _)
    (le_trans (abs_nonneg _) (hz a))) (abs_nonneg _)

theorem abs_f3_le (T : Fin 6 → Fin 6 → Fin 6 → ℚ) (z : Z) (m : Fin 6 → ℝ) (hz : ∀ a, |z a| ≤ m a) :
    |f3 T z| ≤ ∑ a, ∑ b, ∑ e, |(T a b e : ℝ)| * (m a * m b * m e) := by
  unfold f3
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun e _ => ?_)
  have h0 : ∀ a, 0 ≤ m a := fun a => le_trans (abs_nonneg _) (hz a)
  rw [abs_mul, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact mul_le_mul (mul_le_mul (hz a) (hz b) (abs_nonneg _) (h0 a)) (hz e) (abs_nonneg _)
    (mul_nonneg (h0 a) (h0 b))

/-- the cubic coupling: |f3 T z| ≤ Σ_a w_a |z_a| with w_a = Σ_{b,e} |T a b e| m_b m_e -/
theorem abs_f3_le_w (T : Fin 6 → Fin 6 → Fin 6 → ℚ) (z : Z) (m : Fin 6 → ℝ) (hz : ∀ a, |z a| ≤ m a) :
    |f3 T z| ≤ ∑ a, (∑ b, ∑ e, |(T a b e : ℝ)| * (m b * m e)) * |z a| := by
  unfold f3
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
  rw [Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun e _ => ?_)
  have h0 : ∀ a, 0 ≤ m a := fun a => le_trans (abs_nonneg _) (hz a)
  rw [abs_mul, abs_mul, abs_mul]
  have := mul_le_mul (hz b) (hz e) (abs_nonneg _) (h0 b)
  have ha := abs_nonneg (z a)
  have hT := abs_nonneg ((T a b e : ℚ) : ℝ)
  nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hT ha)]

theorem abs_mul_le_half (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

/-- coupling of a product of two "absolute linear" bounds into squares:
    (Σ u_a |z_a|)(Σ w_b |z_b|) ≤ ((Σ w) Σ u_a z_a² + (Σ u) Σ w_b z_b²)/2 for u, w ≥ 0 -/
theorem prod_abs_le (u w : Fin 6 → ℝ) (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, 0 ≤ w a) (z : Z) :
    (∑ a, u a * |z a|) * (∑ b, w b * |z b|) ≤
      ((∑ b, w b) * ∑ a, u a * z a ^ 2 + (∑ a, u a) * ∑ b, w b * z b ^ 2) / 2 := by
  rw [Finset.sum_mul_sum]
  have h : ∀ a b, u a * |z a| * (w b * |z b|) ≤ u a * w b * ((z a ^ 2 + z b ^ 2) / 2) := by
    intro a b
    have := abs_mul_le_half (z a) (z b)
    rw [abs_mul] at this
    have := mul_le_mul_of_nonneg_left this (mul_nonneg (hu a) (hw b))
    nlinarith
  refine le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b) (le_of_eq ?_)
  have e1 : ∀ a b, u a * w b * ((z a ^ 2 + z b ^ 2) / 2) =
      (w b * (u a * z a ^ 2)) / 2 + (u a * (w b * z b ^ 2)) / 2 := fun a b => by ring
  simp only [e1, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun a b => w b * (u a * z a ^ 2))]
  rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
  ring

/-! ## 3. Sparse cubic coefficients (grouped by the first index) -/

abbrev Ent := Fin 6 × Fin 6 × ℚ

/-- dense view of sparse cubic coefficients: `T a` lists the entries `(b, e, t)` of index `a` -/
def scat (T : Fin 6 → List Ent) (a b e : Fin 6) : ℚ :=
  ((T a).map (fun t => if t.1 = b then (if t.2.1 = e then t.2.2 else 0) else 0)).sum

/-- per-box cubic weight: w_a = Σ_{(b,e,t) ∈ T a} |t| m_b m_e -/
def wl (T : Fin 6 → List Ent) (m : Fin 6 → ℚ) (a : Fin 6) : ℚ :=
  ((T a).map (fun t => |t.2.2| * (m t.1 * m t.2.1))).sum

/-- total absolute mass -/
def lmass (T : Fin 6 → List Ent) : ℚ := ∑ a, ((T a).map (fun t => |t.2.2|)).sum

theorem sum_single2 (t : Ent) (F : Fin 6 → Fin 6 → ℝ) :
    ∑ b, ∑ e, |((if t.1 = b then (if t.2.1 = e then t.2.2 else 0) else 0 : ℚ) : ℝ)| * F b e =
      |(t.2.2 : ℝ)| * F t.1 t.2.1 := by
  rw [Finset.sum_eq_single t.1]
  · rw [Finset.sum_eq_single t.2.1]
    · simp
    · intro e _ he; simp [Ne.symm he]
    · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem scat_abs_le (T : Fin 6 → List Ent) (a : Fin 6) (F : Fin 6 → Fin 6 → ℝ) (hF : ∀ b e, 0 ≤ F b e) :
    ∑ b, ∑ e, |(scat T a b e : ℝ)| * F b e ≤ ((T a).map (fun t => |(t.2.2 : ℝ)| * F t.1 t.2.1)).sum := by
  unfold scat
  generalize T a = l
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : ∀ b e, |((((if t.1 = b then (if t.2.1 = e then t.2.2 else 0) else 0) +
        (l.map (fun t => if t.1 = b then (if t.2.1 = e then t.2.2 else 0) else 0)).sum : ℚ)) : ℝ)| * F b e ≤
        |((if t.1 = b then (if t.2.1 = e then t.2.2 else 0) else 0 : ℚ) : ℝ)| * F b e +
        |(((l.map (fun t => if t.1 = b then (if t.2.1 = e then t.2.2 else 0) else 0)).sum : ℚ) : ℝ)| * F b e := by
      intro b e
      rw [Rat.cast_add, ← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hF b e)
    refine le_trans (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun e _ => h1 b e) ?_
    simp only [Finset.sum_add_distrib]
    rw [sum_single2]
    linarith

theorem wl_bound (T : Fin 6 → List Ent) (m : Fin 6 → ℚ) (hm : ∀ a, 0 ≤ m a) (a : Fin 6) :
    ∑ b, ∑ e, |(scat T a b e : ℝ)| * ((m b : ℝ) * (m e : ℝ)) ≤ (wl T m a : ℝ) := by
  refine le_trans (scat_abs_le T a (fun b e => (m b : ℝ) * (m e : ℝ))
    (fun b e => mul_nonneg (by exact_mod_cast hm b) (by exact_mod_cast hm e))) (le_of_eq ?_)
  unfold wl
  generalize T a = l
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]; push_cast; ring

/-! ## 4. Witness polynomials and the per-contact expansion -/

structure WP where
  a : ℚ
  B : Fin 6 → ℚ
  Q : Fin 6 → Fin 6 → ℚ
  T : Fin 6 → List Ent

def WP.ev (w : WP) (z : Z) : ℝ := (w.a : ℝ) + f1 w.B z + f2 w.Q z + f3 (scat w.T) z

theorem sq4_lower (al l q t : ℝ) :
    al ^ 2 + 2 * al * l + l ^ 2 + 2 * al * q + 2 * l * q + 2 * al * t + 2 * l * t ≤ (al + l + q + t) ^ 2 := by
  nlinarith [sq_nonneg (q + t)]

/-- unit vector of a local index -/
def uv (c : Fin 6) (a : Fin 6) : ℚ := if a = c then 1 else 0

theorem f1_uv (c : Fin 6) (z : Z) : f1 (uv c) z = z c := by
  unfold f1 uv
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- linear part of `w - (x0c + z c)` -/
def beta (w : WP) (c : Fin 6) (a : Fin 6) : ℚ := w.B a - uv c a

theorem ev_sub (w : WP) (x0c : ℚ) (c : Fin 6) (z : Z) :
    w.ev z - ((x0c : ℝ) + z c) =
      ((w.a - x0c : ℚ) : ℝ) + f1 (beta w c) z + f2 w.Q z + f3 (scat w.T) z := by
  have h : f1 (beta w c) z = f1 w.B z - z c := by
    rw [← f1_uv c z]
    unfold f1 beta
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast; ring
  unfold WP.ev; rw [h]; push_cast; ring

/-- degree parts of the lower bound for one component -/
def P0 (w : WP) (x0c : ℚ) : ℚ := (w.a - x0c) ^ 2
def P1 (w : WP) (x0c : ℚ) (c : Fin 6) (a : Fin 6) : ℚ := 2 * (w.a - x0c) * beta w c a
def P2 (w : WP) (x0c : ℚ) (c : Fin 6) (a b : Fin 6) : ℚ :=
  beta w c a * beta w c b + 2 * (w.a - x0c) * w.Q a b
def P3 (w : WP) (x0c : ℚ) (c : Fin 6) (a b e : Fin 6) : ℚ :=
  2 * beta w c a * w.Q b e + 2 * (w.a - x0c) * scat w.T a b e

theorem comp_lower (w : WP) (x0c : ℚ) (c : Fin 6) (z : Z) :
    (P0 w x0c : ℝ) + f1 (P1 w x0c c) z + f2 (P2 w x0c c) z + f3 (P3 w x0c c) z +
        2 * f1 (beta w c) z * f3 (scat w.T) z ≤ (w.ev z - ((x0c : ℝ) + z c)) ^ 2 := by
  rw [ev_sub]
  have e1 : f1 (P1 w x0c c) z = 2 * ((w.a - x0c : ℚ) : ℝ) * f1 (beta w c) z := by
    have := f1_smul (2 * (w.a - x0c)) (beta w c) z
    unfold P1; rw [this]; push_cast; ring
  have e2 : f2 (P2 w x0c c) z = (f1 (beta w c) z) ^ 2 + 2 * ((w.a - x0c : ℚ) : ℝ) * f2 w.Q z := by
    have h1 := f2_add (fun a b => beta w c a * beta w c b) (fun a b => 2 * (w.a - x0c) * w.Q a b) z
    have h2 := f2_smul (2 * (w.a - x0c)) w.Q z
    have h3 := f1_mul_f1 (beta w c) (beta w c) z
    unfold P2; rw [h1, h2, ← h3]; push_cast; ring
  have e3 : f3 (P3 w x0c c) z = 2 * f1 (beta w c) z * f2 w.Q z +
      2 * ((w.a - x0c : ℚ) : ℝ) * f3 (scat w.T) z := by
    have h1 := f3_add (fun a b e => 2 * (beta w c a * w.Q b e))
      (fun a b e => 2 * (w.a - x0c) * scat w.T a b e) z
    have h2 := f3_smul (2 * (w.a - x0c)) (scat w.T) z
    have h3 := f3_smul 2 (fun a b e => beta w c a * w.Q b e) z
    have h4 := f1_mul_f2 (beta w c) w.Q z
    have h5 : P3 w x0c c = fun a b e => 2 * (beta w c a * w.Q b e) + 2 * (w.a - x0c) * scat w.T a b e := by
      funext a b e; unfold P3; ring
    rw [h5, h1, h2, h3, ← h4]; push_cast; ring
  have e0 : (P0 w x0c : ℝ) = ((w.a - x0c : ℚ) : ℝ) ^ 2 := by unfold P0; push_cast; ring
  rw [e0, e1, e2, e3]
  have := sq4_lower ((w.a - x0c : ℚ) : ℝ) (f1 (beta w c) z) (f2 w.Q z) (f3 (scat w.T) z)
  linarith

/-! ## 5. Local ↔ global embedding -/

def sel (inv : Fin 16 → Option (Fin 6)) (f : Fin 6 → ℚ) (i : Fin 16) : ℚ :=
  match inv i with
  | some a => f a
  | none => 0

def InvOK (g : Fin 6 → Fin 16) (inv : Fin 16 → Option (Fin 6)) : Prop := ∀ i a, inv i = some a ↔ g a = i

instance (g : Fin 6 → Fin 16) (inv : Fin 16 → Option (Fin 6)) : Decidable (InvOK g inv) := by
  unfold InvOK; infer_instance

theorem sel_eq (g : Fin 6 → Fin 16) (inv : Fin 16 → Option (Fin 6)) (h : InvOK g inv)
    (f : Fin 6 → ℚ) (i : Fin 16) : sel inv f i = ∑ a, if g a = i then f a else 0 := by
  unfold sel
  cases hi : inv i with
  | none =>
    symm; apply Finset.sum_eq_zero; intro a _
    have : g a ≠ i := fun hg => by rw [(h i a).2 hg] at hi; exact absurd hi (by simp)
    simp [this]
  | some a0 =>
    have hg0 : g a0 = i := (h i a0).1 hi
    rw [Finset.sum_eq_single a0]
    · simp [hg0]
    · intro a _ ha
      have : g a ≠ i := fun hg => ha (by rw [(h i a).2 hg] at hi; exact Option.some.inj hi)
      simp [this]
    · simp

theorem sel_sum (g : Fin 6 → Fin 16) (inv : Fin 16 → Option (Fin 6)) (h : InvOK g inv)
    (f : Fin 6 → ℚ) (X : Fin 16 → ℝ) :
    ∑ i, (sel inv f i : ℝ) * X i = ∑ a, (f a : ℝ) * X (g a) := by
  have e : ∀ i, (sel inv f i : ℝ) * X i = ∑ a, (if g a = i then (f a : ℝ) * X (g a) else 0) := by
    intro i
    rw [sel_eq g inv h, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : g a = i
    · subst ha; simp
    · simp [ha]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem sum_rot {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℝ) :
    ∑ i, ∑ j, ∑ l, F i j l = ∑ j, ∑ l, ∑ i, F i j l := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem sum4_swap {α : Type*} [Fintype α] (F : α → α → α → α → ℝ) :
    ∑ b, ∑ c, ∑ a, ∑ a', F b c a a' = ∑ a, ∑ a', ∑ b, ∑ c, F b c a a' := by
  calc ∑ b, ∑ c, ∑ a, ∑ a', F b c a a' = ∑ b, ∑ a, ∑ c, ∑ a', F b c a a' :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ a', F b c a a' := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ a', ∑ c, F b c a a' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ a', ∑ b, ∑ c, F b c a a' := Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- the absolute version (for coupling bounds) -/
theorem sel_abs_sum (g : Fin 6 → Fin 16) (inv : Fin 16 → Option (Fin 6)) (h : InvOK g inv)
    (f : Fin 6 → ℚ) (X : Fin 16 → ℝ) :
    ∑ i, (sel inv f i : ℝ) * X i = ∑ a, (f a : ℝ) * X (g a) := sel_sum g inv h f X

def emb1 (inv : Fin 16 → Option (Fin 6)) (B : Fin 6 → ℚ) (i : Fin 16) : ℚ := sel inv B i
def emb2 (inv : Fin 16 → Option (Fin 6)) (Q : Fin 6 → Fin 6 → ℚ) (i j : Fin 16) : ℚ :=
  sel inv (fun a => sel inv (fun b => Q a b) j) i
def emb3 (inv : Fin 16 → Option (Fin 6)) (T : Fin 6 → Fin 6 → Fin 6 → ℚ) (i j l : Fin 16) : ℚ :=
  sel inv (fun a => sel inv (fun b => sel inv (fun e => T a b e) l) j) i

def F1 (u : Fin 16 → ℚ) (d : V) : ℝ := ∑ i, (u i : ℝ) * d i
def F2 (M : Fin 16 → Fin 16 → ℚ) (d : V) : ℝ := ∑ i, ∑ j, (M i j : ℝ) * (d i * d j)
def F3 (C : Fin 16 → Fin 16 → Fin 16 → ℚ) (d : V) : ℝ :=
  ∑ i, ∑ j, ∑ l, (C i j l : ℝ) * (d i * d j * d l)

theorem F1_emb (g : Fin 6 → Fin 16) (inv : Fin 16 → Option (Fin 6)) (h : InvOK g inv)
    (B : Fin 6 → ℚ) (d : V) : F1 (emb1 inv B) d = f1 B (fun a => d (g a)) := by
  unfold F1 emb1 f1; exact sel_sum g inv h B d

theorem F2_emb (g : Fin 6 → Fin 16) (inv : Fin 16 → Option (Fin 6)) (h : InvOK g inv)
    (Q : Fin 6 → Fin 6 → ℚ) (d : V) : F2 (emb2 inv Q) d = f2 Q (fun a => d (g a)) := by
  unfold F2 emb2 f2
  have e1 : ∀ i, ∑ j, (sel inv (fun a => sel inv (fun b => Q a b) j) i : ℝ) * (d i * d j) =
      ∑ j, (sel inv (fun a => sel inv (fun b => Q a b) j) i : ℝ) * d i * d j := fun i =>
    Finset.sum_congr rfl fun j _ => by ring
  simp only [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ j, ∑ i, (sel inv (fun a => sel inv (fun b => Q a b) j) i : ℝ) * d i * d j =
      ∑ a, (sel inv (fun b => Q a b) j : ℝ) * d (g a) * d j := by
    intro j
    rw [← Finset.sum_mul, sel_sum g inv h, Finset.sum_mul]
  simp only [e2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e3 : ∑ j, (sel inv (fun b => Q a b) j : ℝ) * d (g a) * d j =
      ∑ j, (sel inv (fun b => Q a b) j : ℝ) * (d (g a) * d j) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [e3, sel_sum g inv h]

theorem F3_emb (g : Fin 6 → Fin 16) (inv : Fin 16 → Option (Fin 6)) (h : InvOK g inv)
    (T : Fin 6 → Fin 6 → Fin 6 → ℚ) (d : V) : F3 (emb3 inv T) d = f3 T (fun a => d (g a)) := by
  unfold F3 emb3 f3
  rw [sum_rot]
  have hB : ∀ j l, ∑ i, (sel inv (fun a => sel inv (fun b => sel inv (fun e => T a b e) l) j) i : ℝ) *
      (d i * d j * d l) =
      ∑ a, (sel inv (fun b => sel inv (fun e => T a b e) l) j : ℝ) * (d (g a) * d j * d l) :=
    fun j l => sel_sum g inv h (fun a => sel inv (fun b => sel inv (fun e => T a b e) l) j)
      (fun i => d i * d j * d l)
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => hB j l]
  rw [← sum_rot (fun a j l => (sel inv (fun b => sel inv (fun e => T a b e) l) j : ℝ) *
      (d (g a) * d j * d l))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have hC : ∀ l, ∑ j, (sel inv (fun b => sel inv (fun e => T a b e) l) j : ℝ) * (d (g a) * d j * d l) =
      ∑ b, (sel inv (fun e => T a b e) l : ℝ) * (d (g a) * d (g b) * d l) :=
    fun l => sel_sum g inv h (fun b => sel inv (fun e => T a b e) l) (fun j => d (g a) * d j * d l)
  rw [Finset.sum_congr rfl fun l _ => hC l]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact sel_sum g inv h (fun e => T a b e) (fun l => d (g a) * d (g b) * d l)

/-! ## 6. Positive-semidefiniteness certificates (LDLᵀ with residual) -/

def nsq (x : V) : ℝ := ∑ i, x i ^ 2

theorem nsq_nonneg (x : V) : 0 ≤ nsq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

def ldlRes (M : Fin 16 → Fin 16 → ℚ) (lam : ℚ) (L : Fin 16 → Fin 16 → ℚ) (D : Fin 16 → ℚ)
    (i j : Fin 16) : ℚ :=
  M i j - (if i = j then lam else 0) - ∑ k, L i k * D k * L j k

/-- `M ⪰ (lam - eps) I`, certified by `M = lam I + L D Lᵀ + R`, `D ≥ 0`, `Σ |R| ≤ eps`. -/
def psdOK (M : Fin 16 → Fin 16 → ℚ) (lam : ℚ) (L : Fin 16 → Fin 16 → ℚ) (D : Fin 16 → ℚ) (eps : ℚ) :
    Bool :=
  (List.finRange 16).all (fun k => decide (0 ≤ D k)) &&
  decide (∑ i, ∑ j, |ldlRes M lam L D i j| ≤ eps)

theorem F2_crude (R : Fin 16 → Fin 16 → ℚ) (x : V) :
    |F2 R x| ≤ ((∑ i, ∑ j, |R i j| : ℚ) : ℝ) * nsq x := by
  unfold F2
  push_cast
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi : x i ^ 2 ≤ nsq x := Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hj : x j ^ 2 ≤ nsq x := Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ j)
  nlinarith [abs_mul_le_half (x i) (x j)]

theorem F2_ldl (L : Fin 16 → Fin 16 → ℚ) (D : Fin 16 → ℚ) (x : V) :
    F2 (fun i j => ∑ k, L i k * D k * L j k) x = ∑ k, (D k : ℝ) * (∑ i, (L i k : ℝ) * x i) ^ 2 := by
  unfold F2
  push_cast
  calc ∑ i, ∑ j, (∑ k, (L i k : ℝ) * D k * L j k) * (x i * x j)
      = ∑ i, ∑ j, ∑ k, (D k : ℝ) * ((L i k : ℝ) * x i) * ((L j k : ℝ) * x j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k, ∑ i, ∑ j, (D k : ℝ) * ((L i k : ℝ) * x i) * ((L j k : ℝ) * x j) :=
        (sum_rot (fun k i j => (D k : ℝ) * ((L i k : ℝ) * x i) * ((L j k : ℝ) * x j))).symm
    _ = ∑ k, (D k : ℝ) * (∑ i, (L i k : ℝ) * x i) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem F2_diag (c : ℚ) (x : V) : F2 (fun i j => if i = j then c else 0) x = (c : ℝ) * nsq x := by
  unfold F2 nsq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [show ((fun i j => if i = j then c else (0 : ℚ)) i i) = c from by simp]; ring
  · intro j _ hj; simp [Ne.symm hj]
  · simp

theorem psd_sound (M : Fin 16 → Fin 16 → ℚ) (lam : ℚ) (L : Fin 16 → Fin 16 → ℚ) (D : Fin 16 → ℚ)
    (eps : ℚ) (h : psdOK M lam L D eps = true) (x : V) :
    ((lam - eps : ℚ) : ℝ) * nsq x ≤ F2 M x := by
  simp only [psdOK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  obtain ⟨hD, hR⟩ := h
  have hsplit : F2 M x = (lam : ℝ) * nsq x + ∑ k, (D k : ℝ) * (∑ i, (L i k : ℝ) * x i) ^ 2 +
      F2 (ldlRes M lam L D) x := by
    rw [← F2_diag, ← F2_ldl]
    unfold F2
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold ldlRes; push_cast; ring
  have hpos : 0 ≤ ∑ k, (D k : ℝ) * (∑ i, (L i k : ℝ) * x i) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast hD k) (sq_nonneg _)
  have hc := F2_crude (ldlRes M lam L D) x
  have hR' : ((∑ i, ∑ j, |ldlRes M lam L D i j| : ℚ) : ℝ) ≤ (eps : ℝ) := by exact_mod_cast hR
  have hn := nsq_nonneg x
  have h3 : -((eps : ℝ) * nsq x) ≤ F2 (ldlRes M lam L D) x := by
    have := neg_abs_le (F2 (ldlRes M lam L D) x)
    nlinarith
  rw [hsplit]; push_cast; nlinarith

/-! ## 7. Change of variables d = X u and the spectral bound of the cubic form -/

def Xmv (X : Fin 16 → Fin 16 → ℚ) (u : V) : V := fun i => ∑ a, (X i a : ℝ) * u a

theorem contr (X : Fin 16 → Fin 16 → ℚ) (K : Fin 16 → ℝ) (u : V) :
    ∑ i, K i * Xmv X u i = ∑ a, (∑ i, (X i a : ℝ) * K i) * u a := by
  unfold Xmv
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

theorem cast_sum_eq {ι : Type*} [Fintype ι] (q : ℚ) (f : ι → ℚ) (h : q = ∑ i, f i) :
    (q : ℝ) = ∑ i, (f i : ℝ) := by rw [h]; push_cast; rfl

theorem F3_X (X : Fin 16 → Fin 16 → ℚ) (Cs A1 A2 Mh : Fin 16 → Fin 16 → Fin 16 → ℚ)
    (h1 : ∀ a j l, A1 a j l = ∑ i, X i a * Cs i j l)
    (h2 : ∀ a b l, A2 a b l = ∑ j, X j b * A1 a j l)
    (h3 : ∀ a b c, Mh a b c = ∑ l, X l c * A2 a b l) (u : V) :
    F3 Cs (Xmv X u) = ∑ a, ∑ b, ∑ c, (Mh a b c : ℝ) * (u a * u b * u c) := by
  set y := Xmv X u with hy
  have s1 : ∀ j l, ∑ i, (Cs i j l : ℝ) * y i = ∑ a, (A1 a j l : ℝ) * u a := by
    intro j l; rw [hy, contr]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [cast_sum_eq _ _ (h1 a j l)]; push_cast; rfl
  have s2 : ∀ a l, ∑ j, (A1 a j l : ℝ) * y j = ∑ b, (A2 a b l : ℝ) * u b := by
    intro a l; rw [hy, contr]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cast_sum_eq _ _ (h2 a b l)]; push_cast; rfl
  have s3 : ∀ a b, ∑ l, (A2 a b l : ℝ) * y l = ∑ c, (Mh a b c : ℝ) * u c := by
    intro a b; rw [hy, contr]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [cast_sum_eq _ _ (h3 a b c)]; push_cast; rfl
  unfold F3
  calc ∑ i, ∑ j, ∑ l, (Cs i j l : ℝ) * (y i * y j * y l)
      = ∑ j, ∑ l, ∑ i, (Cs i j l : ℝ) * (y i * y j * y l) := sum_rot _
    _ = ∑ j, ∑ l, (∑ i, (Cs i j l : ℝ) * y i) * (y j * y l) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j, ∑ l, ∑ a, (A1 a j l : ℝ) * u a * (y j * y l) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [s1, Finset.sum_mul]
    _ = ∑ a, ∑ j, ∑ l, (A1 a j l : ℝ) * u a * (y j * y l) := (sum_rot _).symm
    _ = ∑ a, ∑ l, u a * y l * (∑ j, (A1 a j l : ℝ) * y j) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ a, ∑ l, ∑ b, u a * y l * ((A2 a b l : ℝ) * u b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
        rw [s2, Finset.mul_sum]
    _ = ∑ a, ∑ b, u a * u b * (∑ l, (A2 a b l : ℝ) * y l) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ a, ∑ b, ∑ c, (Mh a b c : ℝ) * (u a * u b * u c) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [s3, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring

theorem F2_X (X : Fin 16 → Fin 16 → ℚ) (Hq B XtHX : Fin 16 → Fin 16 → ℚ)
    (hB : ∀ i b, B i b = ∑ j, Hq i j * X j b)
    (hX : ∀ a b, XtHX a b = ∑ i, X i a * B i b) (u : V) :
    F2 Hq (Xmv X u) = F2 XtHX u := by
  set y := Xmv X u with hy
  have s1 : ∀ i, ∑ j, (Hq i j : ℝ) * y j = ∑ b, (B i b : ℝ) * u b := by
    intro i; rw [hy, contr]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cast_sum_eq _ _ (hB i b)]; push_cast
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  have s2 : ∀ b, ∑ i, (B i b : ℝ) * y i = ∑ a, (XtHX a b : ℝ) * u a := by
    intro b; rw [hy, contr]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [cast_sum_eq _ _ (hX a b)]; push_cast; rfl
  unfold F2
  calc ∑ i, ∑ j, (Hq i j : ℝ) * (y i * y j)
      = ∑ i, y i * (∑ j, (Hq i j : ℝ) * y j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ b, u b * ((B i b : ℝ) * y i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [s1, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ b, u b * (∑ i, (B i b : ℝ) * y i) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
    _ = ∑ a, ∑ b, (XtHX a b : ℝ) * (u a * u b) := by
        simp only [s2, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

def zvec (Mh : Fin 16 → Fin 16 → Fin 16 → ℚ) (u : V) : V :=
  fun a => ∑ b, ∑ c, (Mh a b c : ℝ) * (u b * u c)

theorem gram_pair (Mh : Fin 16 → Fin 16 → Fin 16 → ℚ) (G : Fin 16 → Fin 16 → ℚ)
    (hG : ∀ a a', G a a' = ∑ b, ∑ c, Mh a b c * Mh a' b c) (zv : V) :
    ∑ b, ∑ c, (∑ a, (Mh a b c : ℝ) * zv a) ^ 2 = F2 G zv := by
  unfold F2
  calc ∑ b, ∑ c, (∑ a, (Mh a b c : ℝ) * zv a) ^ 2
      = ∑ b, ∑ c, ∑ a, ∑ a', (Mh a b c : ℝ) * (Mh a' b c : ℝ) * (zv a * zv a') := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
    _ = ∑ a, ∑ a', ∑ b, ∑ c, (Mh a b c : ℝ) * (Mh a' b c : ℝ) * (zv a * zv a') :=
        sum4_swap (fun b c a a' => (Mh a b c : ℝ) * (Mh a' b c : ℝ) * (zv a * zv a'))
    _ = ∑ a, ∑ a', (G a a' : ℝ) * (zv a * zv a') := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
        rw [hG a a']; push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]

theorem nsq_zvec_pair (Mh : Fin 16 → Fin 16 → Fin 16 → ℚ) (u : V) :
    nsq (zvec Mh u) = ∑ b, ∑ c, (u b * u c) * (∑ a, (Mh a b c : ℝ) * zvec Mh u a) := by
  have h : ∀ zv : V, (∀ a, zv a = ∑ b, ∑ c, (Mh a b c : ℝ) * (u b * u c)) →
      ∑ a, zv a ^ 2 = ∑ b, ∑ c, (u b * u c) * (∑ a, (Mh a b c : ℝ) * zv a) := by
    intro zv hz
    calc ∑ a, zv a ^ 2 = ∑ a, zv a * ∑ b, ∑ c, (Mh a b c : ℝ) * (u b * u c) := by
          refine Finset.sum_congr rfl fun a _ => ?_; rw [sq]; congr 1; exact hz a
      _ = ∑ a, ∑ b, ∑ c, zv a * ((Mh a b c : ℝ) * (u b * u c)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
      _ = ∑ b, ∑ c, ∑ a, zv a * ((Mh a b c : ℝ) * (u b * u c)) := sum_rot _
      _ = ∑ b, ∑ c, (u b * u c) * ∑ a, (Mh a b c : ℝ) * zv a := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  exact h (zvec Mh u) (fun a => rfl)

theorem pair_cs (w y : Fin 16 → Fin 16 → ℝ) :
    (∑ b, ∑ c, w b c * y b c) ^ 2 ≤ (∑ b, ∑ c, w b c ^ 2) * (∑ b, ∑ c, y b c ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 16 × Fin 16))
    (fun p => w p.1 p.2) (fun p => y p.1 p.2)
  simp only [Fintype.sum_prod_type] at h
  exact h

theorem scalar_div (A B g : ℝ) (hB : 0 ≤ B) (hg : 0 ≤ g) (h : B ^ 2 ≤ A ^ 2 * (g * B)) :
    B ≤ g * A ^ 2 := by
  rcases eq_or_lt_of_le hB with h0 | hpos
  · rw [← h0]; positivity
  · have h2 : B * B ≤ B * (g * A ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h2 hpos

/-- Cauchy–Schwarz form of the spectral bound: if `F2 G y ≤ γ |y|²` for the Gram matrix
    `G a a' = Σ_{b,c} Mh a b c · Mh a' b c`, then `(Mh[u,u,u])² ≤ γ |u|⁶`. -/
theorem cubic_spec (Mh : Fin 16 → Fin 16 → Fin 16 → ℚ) (G : Fin 16 → Fin 16 → ℚ) (gam : ℚ)
    (hgam : 0 ≤ gam) (hG : ∀ a a', G a a' = ∑ b, ∑ c, Mh a b c * Mh a' b c)
    (hpsd : ∀ y : V, F2 G y ≤ (gam : ℝ) * nsq y) (u : V) :
    (∑ a, ∑ b, ∑ c, (Mh a b c : ℝ) * (u a * u b * u c)) ^ 2 ≤ (gam : ℝ) * nsq u ^ 3 := by
  have hS : ∑ a, ∑ b, ∑ c, (Mh a b c : ℝ) * (u a * u b * u c) = ∑ a, u a * zvec Mh u a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold zvec; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hCS1 : (∑ a, u a * zvec Mh u a) ^ 2 ≤ nsq u * nsq (zvec Mh u) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hw2 : ∑ b, ∑ c, (u b * u c) ^ 2 = nsq u ^ 2 := by
    unfold nsq; rw [sq (∑ i, u i ^ 2), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have key : nsq (zvec Mh u) ^ 2 ≤ nsq u ^ 2 * ((gam : ℝ) * nsq (zvec Mh u)) := by
    rw [nsq_zvec_pair]
    have h1 := pair_cs (fun b c => u b * u c) (fun b c => ∑ a, (Mh a b c : ℝ) * zvec Mh u a)
    rw [hw2, gram_pair Mh G hG] at h1
    have h2 := hpsd (zvec Mh u)
    rw [← nsq_zvec_pair] 
    calc nsq (zvec Mh u) ^ 2 = (∑ b, ∑ c, u b * u c * ∑ a, (Mh a b c : ℝ) * zvec Mh u a) ^ 2 := by
          rw [nsq_zvec_pair]
      _ ≤ nsq u ^ 2 * F2 G (zvec Mh u) := h1
      _ ≤ nsq u ^ 2 * ((gam : ℝ) * nsq (zvec Mh u)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hzle := scalar_div (nsq u) (nsq (zvec Mh u)) (gam : ℝ) (nsq_nonneg _) (by exact_mod_cast hgam) key
  rw [hS]
  calc (∑ a, u a * zvec Mh u a) ^ 2 ≤ nsq u * nsq (zvec Mh u) := hCS1
    _ ≤ nsq u * ((gam : ℝ) * nsq u ^ 2) := mul_le_mul_of_nonneg_left hzle (nsq_nonneg u)
    _ = (gam : ℝ) * nsq u ^ 3 := by ring

/-! ## 8. Contacts and configurations -/

structure Con where
  fs : Fin 3 → Fin 8
  nd : ℕ
  inv : Fin 16 → Option (Fin 6)
  W : Fin 2 → WP

def lidx (s : Fin 3) (c : Fin 2) : Fin 6 := ⟨2 * s.val + c.val, by omega⟩

def idx (m : Fin 8) (c : Fin 2) : Fin 16 := ⟨2 * m.val + c.val, by omega⟩

def Con.g (K : Con) (a : Fin 6) : Fin 16 :=
  ⟨2 * (K.fs ⟨a.val / 2, by omega⟩).val + a.val % 2, by
    have := (K.fs ⟨a.val / 2, by omega⟩).isLt; omega⟩

theorem Con.g_lidx (K : Con) (s : Fin 3) (c : Fin 2) : K.g (lidx s c) = idx (K.fs s) c := by
  unfold Con.g lidx idx
  have h1 : (2 * s.val + c.val) / 2 = s.val := by omega
  have h2 : (2 * s.val + c.val) % 2 = c.val := by omega
  ext; simp only [h1, h2]

def cfg (x0 : Fin 16 → ℚ) (d : V) (m : Fin 8) : RealPoint :=
  ((x0 (idx m 0) : ℝ) + d (idx m 0), (x0 (idx m 1) : ℝ) + d (idx m 1))

def zl (K : Con) (d : V) : Z := fun a => d (K.g a)

def wpt (K : Con) (d : V) : RealPoint := ((K.W 0).ev (zl K d), (K.W 1).ev (zl K d))

theorem zl_lidx (K : Con) (d : V) (s : Fin 3) (c : Fin 2) : zl K d (lidx s c) = d (idx (K.fs s) c) := by
  unfold zl; rw [K.g_lidx]

/-- squared distance from the witness to slot `s`, componentwise -/
theorem sqDist_slot (K : Con) (x0 : Fin 16 → ℚ) (d : V) (s : Fin 3) :
    sqDist (wpt K d) (cfg x0 d (K.fs s)) =
      ((K.W 0).ev (zl K d) - ((x0 (idx (K.fs s) 0) : ℝ) + zl K d (lidx s 0))) ^ 2 +
      ((K.W 1).ev (zl K d) - ((x0 (idx (K.fs s) 1) : ℝ) + zl K d (lidx s 1))) ^ 2 := by
  unfold sqDist wpt cfg; rw [zl_lidx, zl_lidx]

/-! ## 9. Lower bound for the owner (slot 0) -/

def CD0 (K : Con) (x0 : Fin 16 → ℚ) : ℚ :=
  P0 (K.W 0) (x0 (idx (K.fs 0) 0)) + P0 (K.W 1) (x0 (idx (K.fs 0) 1))
def CD1 (K : Con) (x0 : Fin 16 → ℚ) (a : Fin 6) : ℚ :=
  P1 (K.W 0) (x0 (idx (K.fs 0) 0)) (lidx 0 0) a + P1 (K.W 1) (x0 (idx (K.fs 0) 1)) (lidx 0 1) a
def CD2 (K : Con) (x0 : Fin 16 → ℚ) (a b : Fin 6) : ℚ :=
  P2 (K.W 0) (x0 (idx (K.fs 0) 0)) (lidx 0 0) a b + P2 (K.W 1) (x0 (idx (K.fs 0) 1)) (lidx 0 1) a b
def CD3 (K : Con) (x0 : Fin 16 → ℚ) (a b e : Fin 6) : ℚ :=
  P3 (K.W 0) (x0 (idx (K.fs 0) 0)) (lidx 0 0) a b e + P3 (K.W 1) (x0 (idx (K.fs 0) 1)) (lidx 0 1) a b e

def Rem (K : Con) (z : Z) : ℝ :=
  2 * f1 (beta (K.W 0) (lidx 0 0)) z * f3 (scat (K.W 0).T) z +
  2 * f1 (beta (K.W 1) (lidx 0 1)) z * f3 (scat (K.W 1).T) z

theorem owner_lower (K : Con) (x0 : Fin 16 → ℚ) (d : V) :
    (CD0 K x0 : ℝ) + f1 (CD1 K x0) (zl K d) + f2 (CD2 K x0) (zl K d) + f3 (CD3 K x0) (zl K d) +
      Rem K (zl K d) ≤ sqDist (wpt K d) (cfg x0 d (K.fs 0)) := by
  rw [sqDist_slot]
  have h0 := comp_lower (K.W 0) (x0 (idx (K.fs 0) 0)) (lidx 0 0) (zl K d)
  have h1 := comp_lower (K.W 1) (x0 (idx (K.fs 0) 1)) (lidx 0 1) (zl K d)
  have e1 := f1_add (P1 (K.W 0) (x0 (idx (K.fs 0) 0)) (lidx 0 0)) (P1 (K.W 1) (x0 (idx (K.fs 0) 1)) (lidx 0 1)) (zl K d)
  have e2 := f2_add (P2 (K.W 0) (x0 (idx (K.fs 0) 0)) (lidx 0 0)) (P2 (K.W 1) (x0 (idx (K.fs 0) 1)) (lidx 0 1)) (zl K d)
  have e3 := f3_add (P3 (K.W 0) (x0 (idx (K.fs 0) 0)) (lidx 0 0)) (P3 (K.W 1) (x0 (idx (K.fs 0) 1)) (lidx 0 1)) (zl K d)
  have hc : f1 (CD1 K x0) (zl K d) = f1 (P1 (K.W 0) (x0 (idx (K.fs 0) 0)) (lidx 0 0)) (zl K d) +
      f1 (P1 (K.W 1) (x0 (idx (K.fs 0) 1)) (lidx 0 1)) (zl K d) := e1
  have hc2 : f2 (CD2 K x0) (zl K d) = f2 (P2 (K.W 0) (x0 (idx (K.fs 0) 0)) (lidx 0 0)) (zl K d) +
      f2 (P2 (K.W 1) (x0 (idx (K.fs 0) 1)) (lidx 0 1)) (zl K d) := e2
  have hc3 : f3 (CD3 K x0) (zl K d) = f3 (P3 (K.W 0) (x0 (idx (K.fs 0) 0)) (lidx 0 0)) (zl K d) +
      f3 (P3 (K.W 1) (x0 (idx (K.fs 0) 1)) (lidx 0 1)) (zl K d) := e3
  have hc0 : (CD0 K x0 : ℝ) = (P0 (K.W 0) (x0 (idx (K.fs 0) 0)) : ℝ) + (P0 (K.W 1) (x0 (idx (K.fs 0) 1)) : ℝ) := by
    unfold CD0; push_cast; ring
  rw [hc0, hc, hc2, hc3]
  unfold Rem
  linarith

/-! ## 10. The other defining facilities: the difference polynomial E -/

def dvec (s : Fin 3) (c : Fin 2) (a : Fin 6) : ℚ := uv (lidx s c) a - uv (lidx 0 c) a
def svec (s : Fin 3) (c : Fin 2) (a : Fin 6) : ℚ := uv (lidx s c) a + uv (lidx 0 c) a

def Ee0 (w : WP) (xo xs : ℚ) : ℚ := (xs - xo) * (2 * w.a - (xo + xs))
def Ee1 (w : WP) (xo xs : ℚ) (s : Fin 3) (c : Fin 2) (a : Fin 6) : ℚ :=
  (xs - xo) * (2 * w.B a - svec s c a) + (2 * w.a - (xo + xs)) * dvec s c a
def Ee2 (w : WP) (xo xs : ℚ) (s : Fin 3) (c : Fin 2) (a b : Fin 6) : ℚ :=
  2 * (xs - xo) * w.Q a b + dvec s c a * (2 * w.B b - svec s c b)
def Ee3 (w : WP) (xo xs : ℚ) (s : Fin 3) (c : Fin 2) (a b e : Fin 6) : ℚ :=
  2 * (xs - xo) * scat w.T a b e + 2 * (dvec s c a * w.Q b e)

theorem f1_dvec (s : Fin 3) (c : Fin 2) (z : Z) : f1 (dvec s c) z = z (lidx s c) - z (lidx 0 c) := by
  have := f1_add (uv (lidx s c)) (fun a => -uv (lidx 0 c) a) z
  have h2 : f1 (fun a => -uv (lidx 0 c) a) z = -z (lidx 0 c) := by
    have := f1_smul (-1) (uv (lidx 0 c)) z
    rw [show (fun a => -uv (lidx 0 c) a) = (fun a => (-1 : ℚ) * uv (lidx 0 c) a) from by funext a; ring]
    rw [this, f1_uv]; push_cast; ring
  unfold dvec
  rw [show (fun a => uv (lidx s c) a - uv (lidx 0 c) a) = (fun a => uv (lidx s c) a + -uv (lidx 0 c) a)
    from by funext a; ring]
  rw [this, h2, f1_uv]; ring

theorem f1_svec (s : Fin 3) (c : Fin 2) (z : Z) : f1 (svec s c) z = z (lidx s c) + z (lidx 0 c) := by
  unfold svec; rw [f1_add, f1_uv, f1_uv]

/-- exact expansion of the difference of squared distances for one component -/
theorem comp_diff (w : WP) (xo xs : ℚ) (s : Fin 3) (c : Fin 2) (z : Z) :
    (w.ev z - ((xo : ℝ) + z (lidx 0 c))) ^ 2 - (w.ev z - ((xs : ℝ) + z (lidx s c))) ^ 2 =
      (Ee0 w xo xs : ℝ) + f1 (Ee1 w xo xs s c) z + f2 (Ee2 w xo xs s c) z + f3 (Ee3 w xo xs s c) z +
        2 * f1 (dvec s c) z * f3 (scat w.T) z := by
  have hd := f1_dvec s c z
  have hs := f1_svec s c z
  have h4 : f1 (fun b => 2 * w.B b - svec s c b) z = 2 * f1 w.B z - f1 (svec s c) z := by
    unfold f1; push_cast; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have e1 : f1 (Ee1 w xo xs s c) z = ((xs - xo : ℚ) : ℝ) * (2 * f1 w.B z - f1 (svec s c) z) +
      ((2 * w.a - (xo + xs) : ℚ) : ℝ) * f1 (dvec s c) z := by
    have h1 := f1_add (fun a => (xs - xo) * (2 * w.B a - svec s c a))
      (fun a => (2 * w.a - (xo + xs)) * dvec s c a) z
    have h2 := f1_smul (xs - xo) (fun a => 2 * w.B a - svec s c a) z
    have h3 := f1_smul (2 * w.a - (xo + xs)) (dvec s c) z
    unfold Ee1; rw [h1, h2, h3, h4]
  have e2 : f2 (Ee2 w xo xs s c) z = 2 * ((xs - xo : ℚ) : ℝ) * f2 w.Q z +
      f1 (dvec s c) z * (2 * f1 w.B z - f1 (svec s c) z) := by
    have h1 := f2_add (fun a b => 2 * (xs - xo) * w.Q a b) (fun a b => dvec s c a * (2 * w.B b - svec s c b)) z
    have h2 := f2_smul (2 * (xs - xo)) w.Q z
    have h3 := f1_mul_f1 (dvec s c) (fun b => 2 * w.B b - svec s c b) z
    unfold Ee2; rw [h1, h2, ← h3, h4]; push_cast; ring
  have e3 : f3 (Ee3 w xo xs s c) z = 2 * ((xs - xo : ℚ) : ℝ) * f3 (scat w.T) z +
      2 * (f1 (dvec s c) z * f2 w.Q z) := by
    have h1 := f3_add (fun a b e => 2 * (xs - xo) * scat w.T a b e) (fun a b e => 2 * (dvec s c a * w.Q b e)) z
    have h2 := f3_smul (2 * (xs - xo)) (scat w.T) z
    have h3 := f3_smul 2 (fun a b e => dvec s c a * w.Q b e) z
    have h4 := f1_mul_f2 (dvec s c) w.Q z
    unfold Ee3; rw [h1, h2, h3, ← h4]; push_cast; ring
  rw [e1, e2, e3, hs]
  rw [hd] at *
  unfold Ee0 WP.ev; push_cast; ring

/-! ## 11. Ranges of witnesses on the cube -/

def wrad (w : WP) (rho : ℚ) : ℚ :=
  (∑ a, |w.B a|) * rho + (∑ a, ∑ b, |w.Q a b|) * rho ^ 2 + lmass w.T * rho ^ 3

theorem lmass_bound (T : Fin 6 → List Ent) (z : Z) (rho : ℝ) (hz : ∀ a, |z a| ≤ rho) :
    |f3 (scat T) z| ≤ (lmass T : ℝ) * rho ^ 3 := by
  have hr : 0 ≤ rho := le_trans (abs_nonneg _) (hz 0)
  refine le_trans (abs_f3_le (scat T) z (fun _ => rho) hz) ?_
  have h : ∀ a, ∑ b, ∑ e, |(scat T a b e : ℝ)| * (rho * rho * rho) ≤
      ((((T a).map (fun t => |t.2.2|)).sum : ℚ) : ℝ) * rho ^ 3 := by
    intro a
    refine le_trans (scat_abs_le T a (fun _ _ => rho * rho * rho) (fun _ _ => by positivity)) (le_of_eq ?_)
    generalize T a = l
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_abs]
      rw [ih]; ring
  refine le_trans (Finset.sum_le_sum fun a _ => h a) (le_of_eq ?_)
  unfold lmass; rw [Rat.cast_sum, Finset.sum_mul]

theorem ev_near (w : WP) (rho : ℚ) (z : Z) (hz : ∀ a, |z a| ≤ (rho : ℝ)) :
    |w.ev z - (w.a : ℝ)| ≤ (wrad w rho : ℝ) := by
  have h1 := abs_f1_le w.B z (fun _ => (rho : ℝ)) hz
  have h2 := abs_f2_le w.Q z (fun _ => (rho : ℝ)) hz
  have h3 := lmass_bound w.T z (rho : ℝ) hz
  have e : w.ev z - (w.a : ℝ) = f1 w.B z + f2 w.Q z + f3 (scat w.T) z := by unfold WP.ev; ring
  rw [e]
  refine le_trans (abs_add_three _ _ _) ?_
  have s1 : ∑ a, |(w.B a : ℝ)| * (rho : ℝ) = ((∑ a, |w.B a| : ℚ) : ℝ) * rho := by
    push_cast; rw [Finset.sum_mul]
  have s2 : ∑ a, ∑ b, |(w.Q a b : ℝ)| * ((rho : ℝ) * rho) = ((∑ a, ∑ b, |w.Q a b| : ℚ) : ℝ) * rho ^ 2 := by
    push_cast; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [s1] at h1; rw [s2] at h2
  unfold wrad
  rw [Rat.cast_add, Rat.cast_add, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow]
  linarith

theorem gap_sq (X A R : ℝ) (h : |X - A| ≤ R) : (max 0 (|A| - R)) ^ 2 ≤ X ^ 2 := by
  rcases le_total (|A| - R) 0 with hle | hle
  · rw [max_eq_left hle]; nlinarith [sq_nonneg X]
  · rw [max_eq_right hle]
    have h1 : |A| - R ≤ |X| := by
      have := abs_sub_abs_le_abs_sub A X
      rw [abs_sub_comm] at this
      linarith
    have h2 : (|A| - R) ^ 2 ≤ |X| ^ 2 := pow_le_pow_left₀ hle h1 2
    rwa [sq_abs] at h2

/-! ## 12. Covering forces a defining facility -/

def isDef (K : Con) (q : Fin 8) : Bool :=
  (List.finRange 3).any (fun s => decide (s.val < K.nd) && decide (K.fs s = q))

def farOK (K : Con) (x0 : Fin 16 → ℚ) (rho L2 : ℚ) (q : Fin 8) : Bool :=
  decide (L2 < (max 0 (|(K.W 0).a - x0 (idx q 0)| - (wrad (K.W 0) rho + rho))) ^ 2 +
    (max 0 (|(K.W 1).a - x0 (idx q 1)| - (wrad (K.W 1) rho + rho))) ^ 2)

def inSq (K : Con) (rho : ℚ) : Bool :=
  (List.finRange 2).all (fun c => decide (0 ≤ (K.W c).a - wrad (K.W c) rho) &&
    decide ((K.W c).a + wrad (K.W c) rho ≤ 1))

def conOK (K : Con) (x0 : Fin 16 → ℚ) (rho L2 : ℚ) : Bool :=
  decide (InvOK K.g K.inv) && inSq K rho && (List.finRange 8).all (fun q => isDef K q || farOK K x0 rho L2 q)

theorem comp_unit (w : WP) (rho : ℚ) (z : Z) (hz : ∀ a, |z a| ≤ (rho : ℝ))
    (h0 : 0 ≤ w.a - wrad w rho) (h1 : w.a + wrad w rho ≤ 1) : 0 ≤ w.ev z ∧ w.ev z ≤ 1 := by
  have he := abs_le.mp (ev_near w rho z hz)
  have c0 : (0 : ℝ) ≤ (w.a : ℝ) - (wrad w rho : ℝ) := by exact_mod_cast h0
  have c1 : (w.a : ℝ) + (wrad w rho : ℝ) ≤ 1 := by exact_mod_cast h1
  constructor <;> linarith [he.1, he.2]

theorem inSq_sound (K : Con) (rho : ℚ) (h : inSq K rho = true) (d : V) (hz : ∀ a, |zl K d a| ≤ (rho : ℝ)) :
    inUnitSquare (wpt K d) := by
  simp only [inSq, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have a0 := comp_unit (K.W 0) rho (zl K d) hz (h 0).1 (h 0).2
  have a1 := comp_unit (K.W 1) rho (zl K d) hz (h 1).1 (h 1).2
  exact ⟨a0.1, a0.2, a1.1, a1.2⟩

theorem comp_far (w : WP) (rho xq : ℚ) (z : Z) (hz : ∀ a, |z a| ≤ (rho : ℝ)) (t : ℝ) (ht : |t| ≤ (rho : ℝ)) :
    (max 0 (|((w.a - xq : ℚ) : ℝ)| - ((wrad w rho + rho : ℚ) : ℝ))) ^ 2 ≤ (w.ev z - ((xq : ℝ) + t)) ^ 2 := by
  apply gap_sq
  have h1 := ev_near w rho z hz
  have e : w.ev z - ((xq : ℝ) + t) - ((w.a - xq : ℚ) : ℝ) = (w.ev z - (w.a : ℝ)) - t := by push_cast; ring
  rw [e]
  push_cast
  calc |w.ev z - (w.a : ℝ) - t| ≤ |w.ev z - (w.a : ℝ)| + |t| := abs_sub _ _
    _ ≤ _ := add_le_add h1 ht

theorem far_sound (K : Con) (x0 : Fin 16 → ℚ) (rho L2 : ℚ) (q : Fin 8) (h : farOK K x0 rho L2 q = true)
    (d : V) (hd : ∀ i, |d i| ≤ (rho : ℝ)) : (L2 : ℝ) < sqDist (wpt K d) (cfg x0 d q) := by
  simp only [farOK, decide_eq_true_eq] at h
  have hz : ∀ a, |zl K d a| ≤ (rho : ℝ) := fun a => hd _
  have g0 := comp_far (K.W 0) rho (x0 (idx q 0)) (zl K d) hz (d (idx q 0)) (hd _)
  have g1 := comp_far (K.W 1) rho (x0 (idx q 1)) (zl K d) hz (d (idx q 1)) (hd _)
  have hc : (L2 : ℝ) < (((max 0 (|(K.W 0).a - x0 (idx q 0)| - (wrad (K.W 0) rho + rho))) ^ 2 +
      (max 0 (|(K.W 1).a - x0 (idx q 1)| - (wrad (K.W 1) rho + rho))) ^ 2 : ℚ) : ℝ) := by
    exact_mod_cast h
  have e : (((max 0 (|(K.W 0).a - x0 (idx q 0)| - (wrad (K.W 0) rho + rho))) ^ 2 +
      (max 0 (|(K.W 1).a - x0 (idx q 1)| - (wrad (K.W 1) rho + rho))) ^ 2 : ℚ) : ℝ) =
      (max 0 (|((((K.W 0).a - x0 (idx q 0)) : ℚ) : ℝ)| - ((wrad (K.W 0) rho + rho : ℚ) : ℝ))) ^ 2 +
      (max 0 (|((((K.W 1).a - x0 (idx q 1)) : ℚ) : ℝ)| - ((wrad (K.W 1) rho + rho : ℚ) : ℝ))) ^ 2 := by
    rw [Rat.cast_add, Rat.cast_pow, Rat.cast_pow, Rat.cast_max, Rat.cast_max, Rat.cast_zero, Rat.cast_sub,
      Rat.cast_sub, Rat.cast_abs, Rat.cast_abs]
  rw [e] at hc
  have hs : sqDist (wpt K d) (cfg x0 d q) =
      ((K.W 0).ev (zl K d) - ((x0 (idx q 0) : ℝ) + d (idx q 0))) ^ 2 +
      ((K.W 1).ev (zl K d) - ((x0 (idx q 1) : ℝ) + d (idx q 1))) ^ 2 := by
    unfold sqDist wpt cfg; rfl
  rw [hs]; linarith

theorem legit (K : Con) (x0 : Fin 16 → ℚ) (rho L2 : ℚ) (h : conOK K x0 rho L2 = true)
    (d : V) (hd : ∀ i, |d i| ≤ (rho : ℝ)) (r : ℝ) (hr : r ^ 2 ≤ (L2 : ℝ))
    (hcov : ∀ x, inUnitSquare x → ∃ m, sqDist x (cfg x0 d m) ≤ r ^ 2) :
    ∃ s : Fin 3, s.val < K.nd ∧ sqDist (wpt K d) (cfg x0 d (K.fs s)) ≤ r ^ 2 := by
  unfold conOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨_, hsq⟩, hq⟩ := h
  rw [List.all_eq_true] at hq
  have hin := inSq_sound K rho hsq d (fun a => hd _)
  obtain ⟨m, hm⟩ := hcov _ hin
  have hqm := hq m (List.mem_finRange m)
  rw [Bool.or_eq_true] at hqm
  rcases hqm with hdef | hfar
  · unfold isDef at hdef
    rw [List.any_eq_true] at hdef
    obtain ⟨s, _, hs⟩ := hdef
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hs
    exact ⟨s, hs.1, by rw [hs.2]; exact hm⟩
  · exfalso
    have := far_sound K x0 rho L2 m hfar d hd
    linarith

/-! ## 13. The owner is within reach: the sum of differences -/

def ind (K : Con) (s : Fin 3) : ℚ := if 1 ≤ s.val ∧ s.val < K.nd then 1 else 0

theorem ind_nonneg (K : Con) (s : Fin 3) : 0 ≤ ind K s := by unfold ind; split_ifs <;> norm_num

def Ediff (K : Con) (x0 : Fin 16 → ℚ) (d : V) (s : Fin 3) : ℝ :=
  sqDist (wpt K d) (cfg x0 d (K.fs 0)) - sqDist (wpt K d) (cfg x0 d (K.fs s))

def Esum (K : Con) (x0 : Fin 16 → ℚ) (d : V) : ℝ := ∑ s, (ind K s : ℝ) * |Ediff K x0 d s|

theorem owner_reach (K : Con) (x0 : Fin 16 → ℚ) (d : V) (r : ℝ) (s : Fin 3) (hs : s.val < K.nd)
    (h : sqDist (wpt K d) (cfg x0 d (K.fs s)) ≤ r ^ 2) :
    sqDist (wpt K d) (cfg x0 d (K.fs 0)) ≤ r ^ 2 + Esum K x0 d := by
  have hnn : ∀ t, 0 ≤ (ind K t : ℝ) * |Ediff K x0 d t| := fun t =>
    mul_nonneg (by exact_mod_cast ind_nonneg K t) (abs_nonneg _)
  have hE : 0 ≤ Esum K x0 d := Finset.sum_nonneg fun t _ => hnn t
  by_cases h0 : s.val = 0
  · have : s = 0 := Fin.ext h0
    subst this; linarith
  · have hi : (ind K s : ℝ) = 1 := by
      unfold ind
      split_ifs with hc
      · norm_num
      · exact absurd ⟨by omega, hs⟩ hc
    have hle : (ind K s : ℝ) * |Ediff K x0 d s| ≤ Esum K x0 d :=
      Finset.single_le_sum (fun t _ => hnn t) (Finset.mem_univ s)
    rw [hi, one_mul] at hle
    have : sqDist (wpt K d) (cfg x0 d (K.fs 0)) = sqDist (wpt K d) (cfg x0 d (K.fs s)) + Ediff K x0 d s := by
      unfold Ediff; ring
    rw [this]
    linarith [le_abs_self (Ediff K x0 d s)]

/-! ## 14. Bounds for the differences -/

def sym2 (Q : Fin 6 → Fin 6 → ℚ) (a b : Fin 6) : ℚ := (Q a b + Q b a) / 2

/-- residual bound of a polynomial of degree ≤ 3 on the cube (symmetrized coefficients) -/
def resb (e0 : ℚ) (e1 : Fin 6 → ℚ) (e2 : Fin 6 → Fin 6 → ℚ) (e3 : Fin 6 → Fin 6 → Fin 6 → ℚ) (rho : ℚ) : ℚ :=
  |e0| + (∑ a, |e1 a|) * rho + (∑ a, ∑ b, |sym2 e2 a b|) * rho ^ 2 +
    (∑ a, ∑ b, ∑ e, |sym3 e3 a b e|) * rho ^ 3

/-- degree ≤ 3 parts of the difference polynomial, both components combined -/
def ES0 (K : Con) (x0 : Fin 16 → ℚ) (s : Fin 3) : ℚ :=
  Ee0 (K.W 0) (x0 (idx (K.fs 0) 0)) (x0 (idx (K.fs s) 0)) + Ee0 (K.W 1) (x0 (idx (K.fs 0) 1)) (x0 (idx (K.fs s) 1))
def ES1 (K : Con) (x0 : Fin 16 → ℚ) (s : Fin 3) (a : Fin 6) : ℚ :=
  Ee1 (K.W 0) (x0 (idx (K.fs 0) 0)) (x0 (idx (K.fs s) 0)) s 0 a +
    Ee1 (K.W 1) (x0 (idx (K.fs 0) 1)) (x0 (idx (K.fs s) 1)) s 1 a
def ES2 (K : Con) (x0 : Fin 16 → ℚ) (s : Fin 3) (a b : Fin 6) : ℚ :=
  Ee2 (K.W 0) (x0 (idx (K.fs 0) 0)) (x0 (idx (K.fs s) 0)) s 0 a b +
    Ee2 (K.W 1) (x0 (idx (K.fs 0) 1)) (x0 (idx (K.fs s) 1)) s 1 a b
def ES3 (K : Con) (x0 : Fin 16 → ℚ) (s : Fin 3) (a b e : Fin 6) : ℚ :=
  Ee3 (K.W 0) (x0 (idx (K.fs 0) 0)) (x0 (idx (K.fs s) 0)) s 0 a b e +
    Ee3 (K.W 1) (x0 (idx (K.fs 0) 1)) (x0 (idx (K.fs s) 1)) s 1 a b e

def eres (K : Con) (x0 : Fin 16 → ℚ) (s : Fin 3) (rho : ℚ) : ℚ :=
  resb (ES0 K x0 s) (ES1 K x0 s) (ES2 K x0 s) (ES3 K x0 s) rho

def E4 (K : Con) (s : Fin 3) (z : Z) : ℝ :=
  2 * f1 (dvec s 0) z * f3 (scat (K.W 0).T) z + 2 * f1 (dvec s 1) z * f3 (scat (K.W 1).T) z

theorem sum_abs_cast {ι : Type*} [Fintype ι] (f : ι → ℚ) : ((∑ i, |f i| : ℚ) : ℝ) = ∑ i, |(f i : ℝ)| := by
  push_cast; rfl

theorem resb_bound (e0 : ℚ) (e1 : Fin 6 → ℚ) (e2 : Fin 6 → Fin 6 → ℚ) (e3 : Fin 6 → Fin 6 → Fin 6 → ℚ)
    (rho : ℚ) (z : Z) (hz : ∀ a, |z a| ≤ (rho : ℝ)) :
    |(e0 : ℝ) + f1 e1 z + f2 e2 z + f3 e3 z| ≤ (resb e0 e1 e2 e3 rho : ℝ) := by
  have h1 := abs_f1_le e1 z (fun _ => (rho : ℝ)) hz
  have h2 := abs_f2_le (sym2 e2) z (fun _ => (rho : ℝ)) hz
  have h3 := abs_f3_le (sym3 e3) z (fun _ => (rho : ℝ)) hz
  have e2' : f2 (sym2 e2) z = f2 e2 z := f2_sym _ z
  have e3' : f3 (sym3 e3) z = f3 e3 z := f3_sym3 _ z
  rw [e2'] at h2; rw [e3'] at h3
  have s1 : ∑ a, |(e1 a : ℝ)| * (rho : ℝ) = ((∑ a, |e1 a| : ℚ) : ℝ) * rho := by
    rw [sum_abs_cast, Finset.sum_mul]
  have s2 : ∑ a, ∑ b, |(sym2 e2 a b : ℝ)| * ((rho : ℝ) * rho) =
      ((∑ a, ∑ b, |sym2 e2 a b| : ℚ) : ℝ) * rho ^ 2 := by
    push_cast; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
  have s3 : ∑ a, ∑ b, ∑ e, |(sym3 e3 a b e : ℝ)| * ((rho : ℝ) * rho * rho) =
      ((∑ a, ∑ b, ∑ e, |sym3 e3 a b e| : ℚ) : ℝ) * rho ^ 3 := by
    push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by ring
  rw [s1] at h1; rw [s2] at h2; rw [s3] at h3
  have h0 : |(e0 : ℝ)| = ((|e0| : ℚ) : ℝ) := by push_cast; rfl
  unfold resb
  rw [Rat.cast_add, Rat.cast_add, Rat.cast_add, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_pow]
  have := abs_add_three ((e0 : ℝ) + f1 e1 z) (f2 e2 z) (f3 e3 z)
  have := abs_add_le ((e0 : ℝ)) (f1 e1 z)
  rw [← h0]
  linarith

theorem Ediff_bound (K : Con) (x0 : Fin 16 → ℚ) (d : V) (s : Fin 3) (rho : ℚ)
    (hz : ∀ a, |zl K d a| ≤ (rho : ℝ)) :
    |Ediff K x0 d s| ≤ (eres K x0 s rho : ℝ) + |E4 K s (zl K d)| := by
  have h0 := comp_diff (K.W 0) (x0 (idx (K.fs 0) 0)) (x0 (idx (K.fs s) 0)) s 0 (zl K d)
  have h1 := comp_diff (K.W 1) (x0 (idx (K.fs 0) 1)) (x0 (idx (K.fs s) 1)) s 1 (zl K d)
  have a1 := f1_add (Ee1 (K.W 0) (x0 (idx (K.fs 0) 0)) (x0 (idx (K.fs s) 0)) s 0)
    (Ee1 (K.W 1) (x0 (idx (K.fs 0) 1)) (x0 (idx (K.fs s) 1)) s 1) (zl K d)
  have a2 := f2_add (Ee2 (K.W 0) (x0 (idx (K.fs 0) 0)) (x0 (idx (K.fs s) 0)) s 0)
    (Ee2 (K.W 1) (x0 (idx (K.fs 0) 1)) (x0 (idx (K.fs s) 1)) s 1) (zl K d)
  have a3 := f3_add (Ee3 (K.W 0) (x0 (idx (K.fs 0) 0)) (x0 (idx (K.fs s) 0)) s 0)
    (Ee3 (K.W 1) (x0 (idx (K.fs 0) 1)) (x0 (idx (K.fs s) 1)) s 1) (zl K d)
  have e : Ediff K x0 d s = ((ES0 K x0 s : ℝ) + f1 (ES1 K x0 s) (zl K d) + f2 (ES2 K x0 s) (zl K d) +
      f3 (ES3 K x0 s) (zl K d)) + E4 K s (zl K d) := by
    have c1 : f1 (ES1 K x0 s) (zl K d) = _ := a1
    have c2 : f2 (ES2 K x0 s) (zl K d) = _ := a2
    have c3 : f3 (ES3 K x0 s) (zl K d) = _ := a3
    have c0 : (ES0 K x0 s : ℝ) = (Ee0 (K.W 0) (x0 (idx (K.fs 0) 0)) (x0 (idx (K.fs s) 0)) : ℝ) +
        (Ee0 (K.W 1) (x0 (idx (K.fs 0) 1)) (x0 (idx (K.fs s) 1)) : ℝ) := by unfold ES0; push_cast; ring
    rw [c0, c1, c2, c3]
    unfold Ediff E4
    rw [sqDist_slot, sqDist_slot]
    linarith
  rw [e]
  have b := resb_bound (ES0 K x0 s) (ES1 K x0 s) (ES2 K x0 s) (ES3 K x0 s) rho (zl K d) hz
  unfold eres
  exact le_trans (abs_add_le _ _) (by linarith)

/-! ## 15. Quartic coupling -/

def absv (K : Con) (c : Fin 2) (a : Fin 6) : ℚ :=
  |beta (K.W c) (lidx 0 c) a| + ∑ s, ind K s * |dvec s c a|
def sabs (K : Con) (c : Fin 2) : ℚ := ∑ a, absv K c a
def wsum (K : Con) (c : Fin 2) (mz : Fin 6 → ℚ) : ℚ := ∑ a, wl (K.W c).T mz a
def pen (K : Con) (mz : Fin 6 → ℚ) (a : Fin 6) : ℚ :=
  ∑ c : Fin 2, (wsum K c mz * absv K c a + sabs K c * wl (K.W c).T mz a)

theorem wl_nonneg (T : Fin 6 → List Ent) (m : Fin 6 → ℚ) (hm : ∀ a, 0 ≤ m a) (a : Fin 6) : 0 ≤ wl T m a := by
  unfold wl
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨t, _, rfl⟩ := hx
  exact mul_nonneg (abs_nonneg _) (mul_nonneg (hm _) (hm _))

theorem quart_one (v : Fin 6 → ℚ) (T : Fin 6 → List Ent) (mz : Fin 6 → ℚ) (hm : ∀ a, 0 ≤ mz a) (z : Z)
    (hz : ∀ a, |z a| ≤ (mz a : ℝ)) :
    |2 * f1 v z * f3 (scat T) z| ≤ (∑ a, (wl T mz a : ℝ)) * ∑ a, |(v a : ℝ)| * z a ^ 2 +
      (∑ a, |(v a : ℝ)|) * ∑ a, (wl T mz a : ℝ) * z a ^ 2 := by
  have h1 : |f1 v z| ≤ ∑ a, |(v a : ℝ)| * |z a| := abs_f1_le v z (fun a => |z a|) (fun a => le_refl _)
  have h3 : |f3 (scat T) z| ≤ ∑ a, (wl T mz a : ℝ) * |z a| := by
    refine le_trans (abs_f3_le_w (scat T) z (fun a => (mz a : ℝ)) hz) ?_
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (wl_bound T mz hm a) (abs_nonneg _)
  have hp := prod_abs_le (fun a => |(v a : ℝ)|) (fun a => (wl T mz a : ℝ)) (fun a => abs_nonneg _)
    (fun a => by exact_mod_cast wl_nonneg T mz hm a) z
  rw [abs_mul, abs_mul, abs_two]
  have hn1 : 0 ≤ |f1 v z| := abs_nonneg _
  have hn3 : 0 ≤ |f3 (scat T) z| := abs_nonneg _
  have hs1 : 0 ≤ ∑ a, |(v a : ℝ)| * |z a| := Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  calc 2 * |f1 v z| * |f3 (scat T) z| ≤ 2 * (∑ a, |(v a : ℝ)| * |z a|) * (∑ a, (wl T mz a : ℝ) * |z a|) := by
        have := mul_le_mul h1 h3 hn3 hs1
        linarith
    _ ≤ _ := by linarith

theorem quart_con (K : Con) (mz : Fin 6 → ℚ) (hm : ∀ a, 0 ≤ mz a) (z : Z) (hz : ∀ a, |z a| ≤ (mz a : ℝ)) :
    ∑ s, (ind K s : ℝ) * |E4 K s z| - Rem K z ≤ ∑ a, (pen K mz a : ℝ) * z a ^ 2 := by
  have B0 := quart_one (beta (K.W 0) (lidx 0 0)) (K.W 0).T mz hm z hz
  have B1 := quart_one (beta (K.W 1) (lidx 0 1)) (K.W 1).T mz hm z hz
  have D : ∀ (s : Fin 3) (c : Fin 2), |2 * f1 (dvec s c) z * f3 (scat (K.W c).T) z| ≤
      (∑ a, (wl (K.W c).T mz a : ℝ)) * ∑ a, |(dvec s c a : ℝ)| * z a ^ 2 +
      (∑ a, |(dvec s c a : ℝ)|) * ∑ a, (wl (K.W c).T mz a : ℝ) * z a ^ 2 :=
    fun s c => quart_one (dvec s c) (K.W c).T mz hm z hz
  have hR : -Rem K z ≤ |2 * f1 (beta (K.W 0) (lidx 0 0)) z * f3 (scat (K.W 0).T) z| +
      |2 * f1 (beta (K.W 1) (lidx 0 1)) z * f3 (scat (K.W 1).T) z| := by
    unfold Rem
    have := neg_abs_le (2 * f1 (beta (K.W 0) (lidx 0 0)) z * f3 (scat (K.W 0).T) z)
    have := neg_abs_le (2 * f1 (beta (K.W 1) (lidx 0 1)) z * f3 (scat (K.W 1).T) z)
    linarith
  have hE : ∀ s, |E4 K s z| ≤ |2 * f1 (dvec s 0) z * f3 (scat (K.W 0).T) z| +
      |2 * f1 (dvec s 1) z * f3 (scat (K.W 1).T) z| := fun s => abs_add_le _ _
  have hind : ∀ s, (0 : ℝ) ≤ ind K s := fun s => by exact_mod_cast ind_nonneg K s
  have hsum : ∑ s, (ind K s : ℝ) * |E4 K s z| ≤ ∑ s, (ind K s : ℝ) *
      ((∑ a, (wl (K.W 0).T mz a : ℝ)) * ∑ a, |(dvec s 0 a : ℝ)| * z a ^ 2 +
        (∑ a, |(dvec s 0 a : ℝ)|) * ∑ a, (wl (K.W 0).T mz a : ℝ) * z a ^ 2 +
       ((∑ a, (wl (K.W 1).T mz a : ℝ)) * ∑ a, |(dvec s 1 a : ℝ)| * z a ^ 2 +
        (∑ a, |(dvec s 1 a : ℝ)|) * ∑ a, (wl (K.W 1).T mz a : ℝ) * z a ^ 2)) := by
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hind s)
    exact le_trans (hE s) (add_le_add (D s 0) (D s 1))
  have heq : ∑ a, (pen K mz a : ℝ) * z a ^ 2 =
      ((∑ a, (wl (K.W 0).T mz a : ℝ)) * ∑ a, |(beta (K.W 0) (lidx 0 0) a : ℝ)| * z a ^ 2 +
        (∑ a, |(beta (K.W 0) (lidx 0 0) a : ℝ)|) * ∑ a, (wl (K.W 0).T mz a : ℝ) * z a ^ 2) +
      ((∑ a, (wl (K.W 1).T mz a : ℝ)) * ∑ a, |(beta (K.W 1) (lidx 0 1) a : ℝ)| * z a ^ 2 +
        (∑ a, |(beta (K.W 1) (lidx 0 1) a : ℝ)|) * ∑ a, (wl (K.W 1).T mz a : ℝ) * z a ^ 2) +
      ∑ s, (ind K s : ℝ) *
      ((∑ a, (wl (K.W 0).T mz a : ℝ)) * ∑ a, |(dvec s 0 a : ℝ)| * z a ^ 2 +
        (∑ a, |(dvec s 0 a : ℝ)|) * ∑ a, (wl (K.W 0).T mz a : ℝ) * z a ^ 2 +
       ((∑ a, (wl (K.W 1).T mz a : ℝ)) * ∑ a, |(dvec s 1 a : ℝ)| * z a ^ 2 +
        (∑ a, |(dvec s 1 a : ℝ)|) * ∑ a, (wl (K.W 1).T mz a : ℝ) * z a ^ 2)) := by
    unfold pen wsum sabs absv
    push_cast
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_six]
    ring
  rw [heq]
  linarith

/-! ## 16. Linearity of the global forms in the contact weights -/

theorem F1_wsum (μ : Fin 10 → ℚ) (u : Fin 10 → Fin 16 → ℚ) (d : V) :
    F1 (fun i => ∑ k, μ k * u k i) d = ∑ k, (μ k : ℝ) * F1 (u k) d := by
  unfold F1; push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem F2_wsum (μ : Fin 10 → ℚ) (u : Fin 10 → Fin 16 → Fin 16 → ℚ) (d : V) :
    F2 (fun i j => ∑ k, μ k * u k i j) d = ∑ k, (μ k : ℝ) * F2 (u k) d := by
  unfold F2; push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [← sum_rot]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

theorem F3_wsum (μ : Fin 10 → ℚ) (u : Fin 10 → Fin 16 → Fin 16 → Fin 16 → ℚ) (d : V) :
    F3 (fun i j l => ∑ k, μ k * u k i j l) d = ∑ k, (μ k : ℝ) * F3 (u k) d := by
  unfold F3; push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  have e : ∀ i j, ∑ l, ∑ k, (μ k : ℝ) * (u k i j l : ℝ) * (d i * d j * d l) =
      ∑ k, ∑ l, (μ k : ℝ) * ((u k i j l : ℝ) * (d i * d j * d l)) := fun i j => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [e]
  rw [← sum_rot]

theorem F2_sub (A B : Fin 16 → Fin 16 → ℚ) (d : V) :
    F2 (fun i j => A i j - B i j) d = F2 A d - F2 B d := by
  unfold F2; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by push_cast; ring

/-! ## 17. Global spectral bound -/

theorem X_surj (X : Fin 16 → Fin 16 → ℚ) (hup : ∀ i j : Fin 16, j < i → X i j = 0)
    (hdg : ∀ i, X i i ≠ 0) (d : V) : ∃ u, Xmv X u = d := by
  let M : Matrix (Fin 16) (Fin 16) ℝ := fun i j => (X i j : ℝ)
  have hU : M.IsUpperTriangular := by
    intro i j hij
    simp only [M]
    rw [hup i j hij]; simp
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hU]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by simp only [M]; exact_mod_cast hdg i
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨u, hu⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit d
  refine ⟨u, ?_⟩
  rw [← hu]
  funext i
  simp only [Xmv, Matrix.mulVec, dotProduct, M]

theorem cubic_global (Hq : Fin 16 → Fin 16 → ℚ) (Cs : Fin 16 → Fin 16 → Fin 16 → ℚ)
    (X B XtHX : Fin 16 → Fin 16 → ℚ) (A1 A2 Mh : Fin 16 → Fin 16 → Fin 16 → ℚ) (G : Fin 16 → Fin 16 → ℚ)
    (gam gamp lamX epsX lamG epsG : ℚ) (LX LG : Fin 16 → Fin 16 → ℚ) (DX DG : Fin 16 → ℚ)
    (hup : ∀ i j : Fin 16, j < i → X i j = 0) (hdg : ∀ i, X i i ≠ 0)
    (hB : ∀ i b, B i b = ∑ j, Hq i j * X j b) (hX : ∀ a b, XtHX a b = ∑ i, X i a * B i b)
    (hpX : psdOK XtHX lamX LX DX epsX = true) (heta : 0 < lamX - epsX)
    (h1 : ∀ a j l, A1 a j l = ∑ i, X i a * Cs i j l)
    (h2 : ∀ a b l, A2 a b l = ∑ j, X j b * A1 a j l)
    (h3 : ∀ a b c, Mh a b c = ∑ l, X l c * A2 a b l)
    (hG : ∀ a a', G a a' = ∑ b, ∑ c, Mh a b c * Mh a' b c)
    (hpG : psdOK (fun i j => (if i = j then gam else 0) - G i j) lamG LG DG epsG = true)
    (hlG : 0 ≤ lamG - epsG) (hgam : 0 ≤ gam) (hgp : gam ≤ gamp * (lamX - epsX) ^ 3) (d : V) :
    (F3 Cs d) ^ 2 ≤ (gamp : ℝ) * (F2 Hq d) ^ 3 := by
  obtain ⟨u, rfl⟩ := X_surj X hup hdg d
  rw [F3_X X Cs A1 A2 Mh h1 h2 h3 u, F2_X X Hq B XtHX hB hX u]
  have hpsd : ∀ y : V, F2 G y ≤ (gam : ℝ) * nsq y := by
    intro y
    have := psd_sound _ lamG LG DG epsG hpG y
    rw [F2_sub, F2_diag] at this
    have hl : (0 : ℝ) ≤ ((lamG - epsG : ℚ) : ℝ) := by exact_mod_cast hlG
    have := mul_nonneg hl (nsq_nonneg y)
    linarith
  have hc := cubic_spec Mh G gam hgam hG hpsd u
  have hq := psd_sound XtHX lamX LX DX epsX hpX u
  set η : ℝ := ((lamX - epsX : ℚ) : ℝ) with hη
  have hηp : 0 < η := by rw [hη]; exact_mod_cast heta
  have hn := nsq_nonneg u
  have hgp' : (gam : ℝ) ≤ (gamp : ℝ) * η ^ 3 := by rw [hη]; exact_mod_cast hgp
  have hgamr : (0 : ℝ) ≤ gam := by exact_mod_cast hgam
  have hgpp : (0 : ℝ) ≤ gamp := by
    rcases le_or_gt 0 (gamp : ℝ) with h | h
    · exact h
    · have : (gamp : ℝ) * η ^ 3 < 0 := mul_neg_of_neg_of_pos h (by positivity)
      linarith
  have h3' : (η * nsq u) ^ 3 ≤ (F2 XtHX u) ^ 3 := pow_le_pow_left₀ (by positivity) hq 3
  calc (∑ a, ∑ b, ∑ c, (Mh a b c : ℝ) * (u a * u b * u c)) ^ 2 ≤ (gam : ℝ) * nsq u ^ 3 := hc
    _ ≤ (gamp : ℝ) * η ^ 3 * nsq u ^ 3 := mul_le_mul_of_nonneg_right hgp' (by positivity)
    _ = (gamp : ℝ) * (η * nsq u) ^ 3 := by ring
    _ ≤ (gamp : ℝ) * (F2 XtHX u) ^ 3 := mul_le_mul_of_nonneg_left h3' hgpp

/-! ## 18. Convex quadratic lower bound on a box -/

theorem min_le_lin (g a b y : ℝ) (ha : a ≤ y) (hb : y ≤ b) : min (g * a) (g * b) ≤ g * y := by
  rcases le_total 0 g with hg | hg
  · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left ha hg)
  · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hb hg)

theorem F2_expand (M : Fin 16 → Fin 16 → ℚ) (hsym : ∀ i j, M i j = M j i) (x y : V) :
    F2 M (fun i => x i + y i) = F2 M x + ∑ i, (2 * ∑ j, (M i j : ℝ) * x j) * y i + F2 M y := by
  unfold F2
  have e : ∀ i, ∑ j, (M i j : ℝ) * ((x i + y i) * (x j + y j)) =
      ∑ j, (M i j : ℝ) * (x i * x j) + (∑ j, (M i j : ℝ) * (y i * x j) + ∑ j, (M i j : ℝ) * (x i * y j)) +
        ∑ j, (M i j : ℝ) * (y i * y j) := fun i => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e, Finset.sum_add_distrib]
  have e2 : ∑ i, ∑ j, (M i j : ℝ) * (x i * y j) = ∑ i, ∑ j, (M i j : ℝ) * (y i * x j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym j i]; ring
  rw [e2]
  have e3 : ∑ i, (2 * ∑ j, (M i j : ℝ) * x j) * y i = ∑ i, ∑ j, (M i j : ℝ) * (y i * x j) +
      ∑ i, ∑ j, (M i j : ℝ) * (y i * x j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e3]

def qpVal (M : Fin 16 → Fin 16 → ℚ) (lin lo hi ds : Fin 16 → ℚ) : ℚ :=
  ∑ i, lin i * ds i + ∑ i, ∑ j, M i j * (ds i * ds j) +
    ∑ i, min ((lin i + 2 * ∑ j, M i j * ds j) * (lo i - ds i)) ((lin i + 2 * ∑ j, M i j * ds j) * (hi i - ds i))

theorem qp_bound (M : Fin 16 → Fin 16 → ℚ) (hsym : ∀ i j, M i j = M j i) (hpsd : ∀ y : V, 0 ≤ F2 M y)
    (lin lo hi ds : Fin 16 → ℚ) (d : V) (hd : ∀ i, (lo i : ℝ) ≤ d i ∧ d i ≤ hi i) :
    (qpVal M lin lo hi ds : ℝ) ≤ F1 lin d + F2 M d := by
  set x : V := fun i => (ds i : ℝ)
  set y : V := fun i => d i - ds i
  have hdxy : d = fun i => x i + y i := by funext i; simp [x, y]
  have hexp := F2_expand M hsym x y
  rw [← hdxy] at hexp
  have hF1 : F1 lin d = ∑ i, (lin i : ℝ) * ds i + ∑ i, (lin i : ℝ) * y i := by
    unfold F1; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [y]; ring
  have hy := hpsd y
  have hmin : ∑ i, min ((((lin i + 2 * ∑ j, M i j * ds j) * (lo i - ds i)) : ℚ) : ℝ)
      ((((lin i + 2 * ∑ j, M i j * ds j) * (hi i - ds i)) : ℚ) : ℝ) ≤
      ∑ i, ((lin i : ℝ) + 2 * ∑ j, (M i j : ℝ) * x j) * y i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := min_le_lin ((lin i : ℝ) + 2 * ∑ j, (M i j : ℝ) * x j) ((lo i : ℝ) - ds i) ((hi i : ℝ) - ds i) (y i)
      (by simp only [y]; linarith [(hd i).1]) (by simp only [y]; linarith [(hd i).2])
    refine le_trans (le_of_eq ?_) this
    push_cast; rfl
  have hx : F2 M x = ∑ i, ∑ j, (M i j : ℝ) * ((ds i : ℝ) * ds j) := rfl
  unfold qpVal
  push_cast
  push_cast at hmin
  rw [hF1, hexp, hx]
  have e4 : ∑ i, ((lin i : ℝ) + 2 * ∑ j, (M i j : ℝ) * x j) * y i =
      ∑ i, (lin i : ℝ) * y i + ∑ i, (2 * ∑ j, (M i j : ℝ) * x j) * y i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e4] at hmin
  linarith

/-! ## 19. The near-field certificate and its checkers -/

structure NF where
  x0 : Fin 16 → ℚ
  K : Fin 10 → Con
  mu : Fin 10 → ℚ
  rho : ℚ
  L2 : ℚ
  c0 : ℚ
  epsE : ℚ
  lin : Fin 16 → ℚ
  Hq : Fin 16 → Fin 16 → ℚ
  S3 : Fin 10 → Fin 6 → Fin 6 → Fin 6 → ℚ
  Cs : Fin 16 → Fin 16 → Fin 16 → ℚ
  lamH : ℚ
  epsH : ℚ
  LH : Fin 16 → Fin 16 → ℚ
  DH : Fin 16 → ℚ
  X : Fin 16 → Fin 16 → ℚ
  B : Fin 16 → Fin 16 → ℚ
  XtHX : Fin 16 → Fin 16 → ℚ
  lamX : ℚ
  epsX : ℚ
  LX : Fin 16 → Fin 16 → ℚ
  DX : Fin 16 → ℚ
  A1 : Fin 16 → Fin 16 → Fin 16 → ℚ
  A2 : Fin 16 → Fin 16 → Fin 16 → ℚ
  Mh : Fin 16 → Fin 16 → Fin 16 → ℚ
  G : Fin 16 → Fin 16 → ℚ
  gam : ℚ
  lamG : ℚ
  epsG : ℚ
  LG : Fin 16 → Fin 16 → ℚ
  DG : Fin 16 → ℚ
  gamp : ℚ

def all16 (p : Fin 16 → Bool) : Bool := (List.finRange 16).all p

theorem all16_spec (p : Fin 16 → Bool) (h : all16 p = true) (i : Fin 16) : p i = true := by
  unfold all16 at h; rw [List.all_eq_true] at h; exact h i (List.mem_finRange i)

def NF.chkCon (P : NF) : Bool :=
  (List.finRange 10).all fun k => conOK (P.K k) P.x0 P.rho P.L2 && decide (0 ≤ P.mu k)

def NF.chkS3 (P : NF) : Bool :=
  (List.finRange 10).all fun k => (List.finRange 6).all fun a => (List.finRange 6).all fun b =>
    (List.finRange 6).all fun e => decide (P.S3 k a b e = sym3 (CD3 (P.K k) P.x0) a b e)

def NF.chkLin (P : NF) : Bool :=
  all16 fun i => decide (P.lin i = ∑ k, P.mu k * emb1 (P.K k).inv (CD1 (P.K k) P.x0) i)

def NF.chkHq (P : NF) : Bool :=
  all16 fun i => all16 fun j => decide (P.Hq i j = ∑ k, P.mu k * emb2 (P.K k).inv (CD2 (P.K k) P.x0) i j) &&
    decide (P.Hq i j = P.Hq j i)

def NF.chkCs (P : NF) : Bool :=
  all16 fun i => all16 fun j => all16 fun l => decide (P.Cs i j l = ∑ k, P.mu k * emb3 (P.K k).inv (P.S3 k) i j l)

def NF.chkC0 (P : NF) : Bool :=
  decide (P.c0 ≤ ∑ k, P.mu k * CD0 (P.K k) P.x0 - (∑ k, P.mu k) * P.L2) &&
  decide (∑ k, P.mu k * ∑ s, ind (P.K k) s * eres (P.K k) P.x0 s P.rho ≤ P.epsE)

def NF.chkConv (P : NF) : Bool := psdOK P.Hq P.lamH P.LH P.DH P.epsH && decide (0 ≤ P.lamH - P.epsH)

def NF.chkX (P : NF) : Bool :=
  all16 (fun i => all16 fun j => decide (i ≤ j) || decide (P.X i j = 0)) && all16 (fun i => decide (P.X i i ≠ 0)) &&
  all16 (fun i => all16 fun b => decide (P.B i b = ∑ j, P.Hq i j * P.X j b)) &&
  all16 (fun a => all16 fun b => decide (P.XtHX a b = ∑ i, P.X i a * P.B i b)) &&
  psdOK P.XtHX P.lamX P.LX P.DX P.epsX && decide (0 < P.lamX - P.epsX)

def NF.chkA1 (P : NF) : Bool :=
  all16 fun a => all16 fun j => all16 fun l => decide (P.A1 a j l = ∑ i, P.X i a * P.Cs i j l)
def NF.chkA2 (P : NF) : Bool :=
  all16 fun a => all16 fun b => all16 fun l => decide (P.A2 a b l = ∑ j, P.X j b * P.A1 a j l)
def NF.chkMh (P : NF) : Bool :=
  all16 fun a => all16 fun b => all16 fun c => decide (P.Mh a b c = ∑ l, P.X l c * P.A2 a b l)

def NF.chkG (P : NF) : Bool :=
  all16 (fun a => all16 fun a' => decide (P.G a a' = ∑ b, ∑ c, P.Mh a b c * P.Mh a' b c)) &&
  psdOK (fun i j => (if i = j then P.gam else 0) - P.G i j) P.lamG P.LG P.DG P.epsG &&
  decide (0 ≤ P.lamG - P.epsG) && decide (0 ≤ P.gam) && decide (0 ≤ P.gamp) &&
  decide (P.gam ≤ P.gamp * (P.lamX - P.epsX) ^ 3)

/-- all global checks -/
def NF.ok (P : NF) : Prop :=
  P.chkCon = true ∧ P.chkS3 = true ∧ P.chkLin = true ∧ P.chkHq = true ∧ P.chkCs = true ∧
  P.chkC0 = true ∧ P.chkConv = true ∧ P.chkX = true ∧ P.chkA1 = true ∧ P.chkA2 = true ∧
  P.chkMh = true ∧ P.chkG = true

/-! ## 20. Per-box checker -/

def mvec (lo hi : Fin 16 → ℚ) (i : Fin 16) : ℚ := max |lo i| |hi i|

def NF.Pvec (P : NF) (m : Fin 16 → ℚ) (i : Fin 16) : ℚ :=
  ∑ k, P.mu k * sel (P.K k).inv (pen (P.K k) (fun a => m ((P.K k).g a))) i

def NF.rH2 (P : NF) (m : Fin 16 → ℚ) : ℚ := ∑ i, ∑ j, |P.Hq i j| * (m i * m j)

def M2 (P : NF) (kap : ℚ) (Pv : Fin 16 → ℚ) (i j : Fin 16) : ℚ :=
  (1 - kap) * P.Hq i j - (if i = j then Pv i else 0)

def NF.radOK (P : NF) (lo hi : Fin 16 → ℚ) (kap : ℚ) (ds Pv : Fin 16 → ℚ) : Bool :=
  all16 (fun i => decide (-P.rho ≤ lo i) && decide (lo i ≤ ds i) && decide (ds i ≤ hi i) &&
    decide (hi i ≤ P.rho)) &&
  decide (0 ≤ kap) && decide (kap ≤ 1) && decide (P.gamp * P.rH2 (mvec lo hi) ≤ kap ^ 2) &&
  all16 (fun i => decide (P.Pvec (mvec lo hi) i ≤ Pv i) && decide (Pv i ≤ (1 - kap) * (P.lamH - P.epsH))) &&
  decide (0 < P.c0 - P.epsE + qpVal (M2 P kap Pv) P.lin lo hi ds)

/-! ## 21. Soundness -/

theorem abs_F2_le (M : Fin 16 → Fin 16 → ℚ) (d : V) (m : Fin 16 → ℚ) (hm : ∀ i, |d i| ≤ (m i : ℝ)) :
    |F2 M d| ≤ ((∑ i, ∑ j, |M i j| * (m i * m j) : ℚ) : ℝ) := by
  unfold F2; push_cast
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact mul_le_mul (hm i) (hm j) (abs_nonneg _) (le_trans (abs_nonneg _) (hm i))

theorem F2_dg (p : Fin 16 → ℚ) (d : V) :
    F2 (fun i j => if i = j then p i else 0) d = ∑ i, (p i : ℝ) * d i ^ 2 := by
  unfold F2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [show ((fun i j => if i = j then p i else (0 : ℚ)) i i) = p i from by simp]; ring
  · intro j _ hj; simp [Ne.symm hj]
  · simp

theorem F2_M2 (P : NF) (kap : ℚ) (Pv : Fin 16 → ℚ) (d : V) :
    F2 (M2 P kap Pv) d = ((1 - kap : ℚ) : ℝ) * F2 P.Hq d - ∑ i, (Pv i : ℝ) * d i ^ 2 := by
  have h1 := F2_sub (fun i j => (1 - kap) * P.Hq i j) (fun i j => if i = j then Pv i else 0) d
  have h2 : F2 (fun i j => (1 - kap) * P.Hq i j) d = ((1 - kap : ℚ) : ℝ) * F2 P.Hq d := by
    unfold F2; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  unfold M2; rw [h1, h2, F2_dg]

theorem con_ineq (K : Con) (x0 : Fin 16 → ℚ) (rho L2 : ℚ) (hK : conOK K x0 rho L2 = true) (d : V)
    (hdr : ∀ i, |d i| ≤ (rho : ℝ)) (m : Fin 16 → ℚ) (hm0 : ∀ i, 0 ≤ m i) (hdm : ∀ i, |d i| ≤ (m i : ℝ))
    (r : ℝ) (hr : r ^ 2 ≤ (L2 : ℝ)) (hcov : ∀ x, inUnitSquare x → ∃ q, sqDist x (cfg x0 d q) ≤ r ^ 2) :
    (CD0 K x0 : ℝ) + f1 (CD1 K x0) (zl K d) + f2 (CD2 K x0) (zl K d) + f3 (CD3 K x0) (zl K d) ≤
      r ^ 2 + ∑ s, (ind K s : ℝ) * (eres K x0 s rho : ℝ) +
      ∑ a, (pen K (fun a => m (K.g a)) a : ℝ) * zl K d a ^ 2 := by
  obtain ⟨s, hs, hsd⟩ := legit K x0 rho L2 hK d hdr r hr hcov
  have hreach := owner_reach K x0 d r s hs hsd
  have hlow := owner_lower K x0 d
  have hz : ∀ a, |zl K d a| ≤ (rho : ℝ) := fun a => hdr _
  have hEs : Esum K x0 d ≤ ∑ s, (ind K s : ℝ) * (eres K x0 s rho : ℝ) +
      ∑ s, (ind K s : ℝ) * |E4 K s (zl K d)| := by
    unfold Esum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 := Ediff_bound K x0 d s rho hz
    have hi : (0 : ℝ) ≤ ind K s := by exact_mod_cast ind_nonneg _ s
    calc (ind K s : ℝ) * |Ediff K x0 d s| ≤ (ind K s : ℝ) * ((eres K x0 s rho : ℝ) + |E4 K s (zl K d)|) :=
          mul_le_mul_of_nonneg_left h1 hi
      _ = _ := mul_add _ _ _
  have hq4 := quart_con K (fun a => m (K.g a)) (fun a => hm0 _) (zl K d) (fun a => hdm _)
  linarith

theorem NF.inv_ok (P : NF) (hCon : P.chkCon = true) (k : Fin 10) :
    conOK (P.K k) P.x0 P.rho P.L2 = true ∧ 0 ≤ P.mu k ∧ InvOK (P.K k).g (P.K k).inv := by
  unfold NF.chkCon at hCon; rw [List.all_eq_true] at hCon
  have := hCon k (List.mem_finRange k)
  rw [Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨this.1, this.2, ?_⟩
  have h := this.1
  unfold conOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem NF.agg_lin (P : NF) (hCon : P.chkCon = true) (hLin : P.chkLin = true) (d : V) :
    F1 P.lin d = ∑ k, (P.mu k : ℝ) * f1 (CD1 (P.K k) P.x0) (zl (P.K k) d) := by
  have : P.lin = fun i => ∑ k, P.mu k * emb1 (P.K k).inv (CD1 (P.K k) P.x0) i := by
    funext i; have := all16_spec _ hLin i; rwa [decide_eq_true_eq] at this
  rw [this, F1_wsum]
  exact Finset.sum_congr rfl fun k _ => by rw [F1_emb _ _ (P.inv_ok hCon k).2.2]; rfl

theorem NF.agg_Hq (P : NF) (hCon : P.chkCon = true) (hHq : P.chkHq = true) (d : V) :
    F2 P.Hq d = ∑ k, (P.mu k : ℝ) * f2 (CD2 (P.K k) P.x0) (zl (P.K k) d) := by
  have : P.Hq = fun i j => ∑ k, P.mu k * emb2 (P.K k).inv (CD2 (P.K k) P.x0) i j := by
    funext i j; have := all16_spec _ (all16_spec _ hHq i) j
    rw [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  rw [this, F2_wsum]
  exact Finset.sum_congr rfl fun k _ => by rw [F2_emb _ _ (P.inv_ok hCon k).2.2]; rfl

theorem NF.Hq_sym (P : NF) (hHq : P.chkHq = true) (i j : Fin 16) : P.Hq i j = P.Hq j i := by
  have := all16_spec _ (all16_spec _ hHq i) j
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this; exact this.2

theorem NF.agg_Cs (P : NF) (hCon : P.chkCon = true) (hS3 : P.chkS3 = true) (hCs : P.chkCs = true) (d : V) :
    F3 P.Cs d = ∑ k, (P.mu k : ℝ) * f3 (CD3 (P.K k) P.x0) (zl (P.K k) d) := by
  have h1 : P.Cs = fun i j l => ∑ k, P.mu k * emb3 (P.K k).inv (P.S3 k) i j l := by
    funext i j l; have := all16_spec _ (all16_spec _ (all16_spec _ hCs i) j) l
    rwa [decide_eq_true_eq] at this
  have h2 : ∀ k, P.S3 k = sym3 (CD3 (P.K k) P.x0) := by
    intro k; funext a b e
    unfold NF.chkS3 at hS3
    simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hS3
    exact hS3 k a b e
  rw [h1, F3_wsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [F3_emb _ _ (P.inv_ok hCon k).2.2, h2 k, f3_sym3]; rfl

theorem NF.agg_pen (P : NF) (hCon : P.chkCon = true) (m : Fin 16 → ℚ) (d : V) :
    ∑ k, (P.mu k : ℝ) * ∑ a, (pen (P.K k) (fun a => m ((P.K k).g a)) a : ℝ) * zl (P.K k) d a ^ 2 =
      ∑ i, (P.Pvec m i : ℝ) * d i ^ 2 := by
  unfold NF.Pvec
  have e : ∀ i, ((∑ k, P.mu k * sel (P.K k).inv (pen (P.K k) (fun a => m ((P.K k).g a))) i : ℚ) : ℝ) * d i ^ 2 =
      ∑ k, (P.mu k : ℝ) * ((sel (P.K k).inv (pen (P.K k) (fun a => m ((P.K k).g a))) i : ℝ) * d i ^ 2) := by
    intro i; push_cast; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, sel_sum (P.K k).g (P.K k).inv (P.inv_ok hCon k).2.2 _ (fun i => d i ^ 2)]
  rfl

theorem NF.cubic (P : NF) (hX : P.chkX = true) (hA1 : P.chkA1 = true) (hA2 : P.chkA2 = true)
    (hMh : P.chkMh = true) (hG : P.chkG = true) (d : V) :
    (F3 P.Cs d) ^ 2 ≤ (P.gamp : ℝ) * (F2 P.Hq d) ^ 3 := by
  unfold NF.chkX at hX
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hX
  obtain ⟨⟨⟨⟨⟨hup, hdg⟩, hBq⟩, hXq⟩, hpX⟩, heta⟩ := hX
  unfold NF.chkG at hG
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hG
  obtain ⟨⟨⟨⟨⟨hGq, hpG⟩, hlG⟩, hgam⟩, _⟩, hgp⟩ := hG
  exact cubic_global P.Hq P.Cs P.X P.B P.XtHX P.A1 P.A2 P.Mh P.G P.gam P.gamp P.lamX P.epsX P.lamG P.epsG
    P.LX P.LG P.DX P.DG
    (fun i j hij => by
      have := all16_spec _ (all16_spec _ hup i) j
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with h | h
      · exact absurd hij (not_lt.mpr h)
      · exact h)
    (fun i => by have := all16_spec _ hdg i; simp only [decide_eq_true_eq] at this; exact this)
    (fun i b => by have := all16_spec _ (all16_spec _ hBq i) b; simp only [decide_eq_true_eq] at this; exact this)
    (fun a b => by have := all16_spec _ (all16_spec _ hXq a) b; simp only [decide_eq_true_eq] at this; exact this)
    hpX heta
    (fun a j l => by have := all16_spec _ (all16_spec _ (all16_spec _ hA1 a) j) l; simp only [decide_eq_true_eq] at this; exact this)
    (fun a b l => by have := all16_spec _ (all16_spec _ (all16_spec _ hA2 a) b) l; simp only [decide_eq_true_eq] at this; exact this)
    (fun a b c => by have := all16_spec _ (all16_spec _ (all16_spec _ hMh a) b) c; simp only [decide_eq_true_eq] at this; exact this)
    (fun a a' => by have := all16_spec _ (all16_spec _ hGq a) a'; simp only [decide_eq_true_eq] at this; exact this)
    hpG hlG hgam hgp d

theorem NF.gamp_nonneg (P : NF) (hG : P.chkG = true) : 0 ≤ P.gamp := by
  unfold NF.chkG at hG
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hG
  exact hG.1.2

theorem cubic_box (Cs : Fin 16 → Fin 16 → Fin 16 → ℚ) (Hq : Fin 16 → Fin 16 → ℚ) (gamp rH2 kap : ℚ) (d : V)
    (hcub : (F3 Cs d) ^ 2 ≤ (gamp : ℝ) * (F2 Hq d) ^ 3) (hh0 : 0 ≤ F2 Hq d) (hhr : F2 Hq d ≤ (rH2 : ℝ))
    (hk0 : 0 ≤ kap) (hgamp : 0 ≤ gamp) (hkap : gamp * rH2 ≤ kap ^ 2) :
    -((kap : ℝ) * F2 Hq d) ≤ F3 Cs d := by
  have hkr : (0 : ℝ) ≤ kap := by exact_mod_cast hk0
  have hkapr : (gamp : ℝ) * (rH2 : ℝ) ≤ (kap : ℝ) ^ 2 := by exact_mod_cast hkap
  have hgampr : (0 : ℝ) ≤ gamp := by exact_mod_cast hgamp
  have h1 : (F3 Cs d) ^ 2 ≤ ((kap : ℝ) * F2 Hq d) ^ 2 := by
    calc (F3 Cs d) ^ 2 ≤ (gamp : ℝ) * (F2 Hq d) ^ 3 := hcub
      _ = (gamp : ℝ) * F2 Hq d * (F2 Hq d) ^ 2 := by ring
      _ ≤ (gamp : ℝ) * (rH2 : ℝ) * (F2 Hq d) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left hhr hgampr
      _ ≤ (kap : ℝ) ^ 2 * (F2 Hq d) ^ 2 := mul_le_mul_of_nonneg_right hkapr (sq_nonneg _)
      _ = ((kap : ℝ) * F2 Hq d) ^ 2 := by ring
  have := abs_le_of_sq_le_sq' h1 (mul_nonneg hkr hh0)
  linarith [this.1]

theorem M2_sym (P : NF) (hHq : P.chkHq = true) (kap : ℚ) (Pv : Fin 16 → ℚ) (i j : Fin 16) :
    M2 P kap Pv i j = M2 P kap Pv j i := by
  unfold M2; rw [P.Hq_sym hHq i j]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij]

theorem M2_psd (P : NF) (kap : ℚ) (Pv : Fin 16 → ℚ) (hk1 : kap ≤ 1)
    (hHpsd : ∀ y : V, ((P.lamH - P.epsH : ℚ) : ℝ) * nsq y ≤ F2 P.Hq y)
    (hPv : ∀ i, Pv i ≤ (1 - kap) * (P.lamH - P.epsH)) (y : V) : 0 ≤ F2 (M2 P kap Pv) y := by
  rw [F2_M2]
  have h1 := hHpsd y
  have hk : (0 : ℝ) ≤ ((1 - kap : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hk1
  have h2 : ((1 - kap : ℚ) : ℝ) * (((P.lamH - P.epsH : ℚ) : ℝ) * nsq y) ≤ ((1 - kap : ℚ) : ℝ) * F2 P.Hq y :=
    mul_le_mul_of_nonneg_left h1 hk
  have h3 : ∑ i, (Pv i : ℝ) * y i ^ 2 ≤ ((1 - kap : ℚ) : ℝ) * (((P.lamH - P.epsH : ℚ) : ℝ) * nsq y) := by
    unfold nsq
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have : (Pv i : ℝ) ≤ ((1 - kap : ℚ) : ℝ) * ((P.lamH - P.epsH : ℚ) : ℝ) := by exact_mod_cast hPv i
    have := mul_le_mul_of_nonneg_right this (sq_nonneg (y i))
    linarith
  linarith

theorem box_facts (lo hi : Fin 16 → ℚ) (rho : ℚ) (d : V) (hd : ∀ i, (lo i : ℝ) ≤ d i ∧ d i ≤ hi i)
    (hbox : ∀ i, -rho ≤ lo i ∧ hi i ≤ rho) :
    (∀ i, |d i| ≤ (mvec lo hi i : ℝ)) ∧ (∀ i, |d i| ≤ (rho : ℝ)) ∧ (∀ i, 0 ≤ mvec lo hi i) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have h1 := (hd i).1; have h2 := (hd i).2
    simp only [mvec]; push_cast
    rw [abs_le]
    constructor
    · have := neg_abs_le (lo i : ℝ); have := le_max_left |(lo i : ℝ)| |(hi i : ℝ)|; linarith
    · have := le_abs_self (hi i : ℝ); have := le_max_right |(lo i : ℝ)| |(hi i : ℝ)|; linarith
  · have h1 : (-(rho : ℝ)) ≤ lo i := by exact_mod_cast (hbox i).1
    have h4 : (hi i : ℝ) ≤ rho := by exact_mod_cast (hbox i).2
    rw [abs_le]; constructor <;> linarith [(hd i).1, (hd i).2]
  · simp only [mvec]; exact le_trans (abs_nonneg _) (le_max_left _ _)

/-- MAIN THEOREM (near-field exclusion).  If the global certificate passes all checks and a box passes the
    per-box check, then no configuration with displacement in the box covers the unit square at a radius
    `r` with `r² ≤ L2`. -/
theorem radial_excl (P : NF) (hP : P.ok) (lo hi : Fin 16 → ℚ) (kap : ℚ) (ds Pv : Fin 16 → ℚ)
    (hb : P.radOK lo hi kap ds Pv = true) (d : V) (hd : ∀ i, (lo i : ℝ) ≤ d i ∧ d i ≤ hi i) (r : ℝ)
    (hr : r ^ 2 ≤ (P.L2 : ℝ)) (hcov : ∀ x, inUnitSquare x → ∃ m, sqDist x (cfg P.x0 d m) ≤ r ^ 2) :
    False := by
  obtain ⟨hCon, hS3, hLin, hHq, hCs, hC0, hConv, hX, hA1, hA2, hMh, hG⟩ := hP
  unfold NF.radOK at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨hbox, hk0⟩, hk1⟩, hkap⟩, hPv⟩, hq⟩ := hb
  have hbox' := all16_spec _ hbox
  have hPv' := all16_spec _ hPv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbox' hPv'
  obtain ⟨hdm, hdr, hm0⟩ := box_facts lo hi P.rho d hd (fun i => ⟨(hbox' i).1.1.1, (hbox' i).2⟩)
  -- per-contact inequalities, weighted
  have hcon : ∀ k, (P.mu k : ℝ) * ((CD0 (P.K k) P.x0 : ℝ) + f1 (CD1 (P.K k) P.x0) (zl (P.K k) d) +
      f2 (CD2 (P.K k) P.x0) (zl (P.K k) d) + f3 (CD3 (P.K k) P.x0) (zl (P.K k) d)) ≤
      (P.mu k : ℝ) * (r ^ 2 + ∑ s, (ind (P.K k) s : ℝ) * (eres (P.K k) P.x0 s P.rho : ℝ) +
      ∑ a, (pen (P.K k) (fun a => mvec lo hi ((P.K k).g a)) a : ℝ) * zl (P.K k) d a ^ 2) := by
    intro k
    obtain ⟨hK, hmu, _⟩ := P.inv_ok hCon k
    exact mul_le_mul_of_nonneg_left (con_ineq (P.K k) P.x0 P.rho P.L2 hK d hdr (mvec lo hi) hm0 hdm r hr hcov)
      (by exact_mod_cast hmu)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hcon k
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  rw [← P.agg_lin hCon hLin d, ← P.agg_Hq hCon hHq d, ← P.agg_Cs hCon hS3 hCs d,
    P.agg_pen hCon (mvec lo hi) d] at hsum
  -- constants
  unfold NF.chkC0 at hC0
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hC0
  obtain ⟨hc0, heps⟩ := hC0
  have hc0r : (P.c0 : ℝ) ≤ ∑ k, (P.mu k : ℝ) * (CD0 (P.K k) P.x0 : ℝ) - (∑ k, (P.mu k : ℝ)) * P.L2 := by
    exact_mod_cast hc0
  have hepsr : ∑ k, (P.mu k : ℝ) * ∑ s, (ind (P.K k) s : ℝ) * (eres (P.K k) P.x0 s P.rho : ℝ) ≤ P.epsE := by
    exact_mod_cast heps
  have hPsum : ∑ i, (P.Pvec (mvec lo hi) i : ℝ) * d i ^ 2 ≤ ∑ i, (Pv i : ℝ) * d i ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast (hPv' i).1) (sq_nonneg _)
  have hmusum : 0 ≤ ∑ k, (P.mu k : ℝ) := Finset.sum_nonneg fun k _ => by exact_mod_cast (P.inv_ok hCon k).2.1
  have hr2 : ∑ k, (P.mu k : ℝ) * r ^ 2 ≤ (∑ k, (P.mu k : ℝ)) * P.L2 := by
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_left hr hmusum
  -- convexity and the cubic term
  unfold NF.chkConv at hConv
  rw [Bool.and_eq_true, decide_eq_true_eq] at hConv
  have hHpsd : ∀ y : V, ((P.lamH - P.epsH : ℚ) : ℝ) * nsq y ≤ F2 P.Hq y := psd_sound _ _ _ _ _ hConv.1
  have hh0 : 0 ≤ F2 P.Hq d :=
    le_trans (mul_nonneg (by exact_mod_cast hConv.2) (nsq_nonneg d)) (hHpsd d)
  have hhr : F2 P.Hq d ≤ (P.rH2 (mvec lo hi) : ℝ) := le_trans (le_abs_self _) (abs_F2_le P.Hq d _ hdm)
  have hC3 := cubic_box P.Cs P.Hq P.gamp (P.rH2 (mvec lo hi)) kap d (P.cubic hX hA1 hA2 hMh hG d) hh0 hhr hk0
    (P.gamp_nonneg hG) hkap
  have hqp := qp_bound (M2 P kap Pv) (M2_sym P hHq kap Pv) (M2_psd P kap Pv hk1 hHpsd (fun i => (hPv' i).2))
    P.lin lo hi ds d hd
  rw [F2_M2] at hqp
  have hqr : (0 : ℝ) < (P.c0 : ℝ) - P.epsE + (qpVal (M2 P kap Pv) P.lin lo hi ds : ℝ) := by exact_mod_cast hq
  have hk1' : ((1 - kap : ℚ) : ℝ) = 1 - (kap : ℝ) := by push_cast; ring
  rw [hk1'] at hqp
  have e1 : (1 - (kap : ℝ)) * F2 P.Hq d = F2 P.Hq d - (kap : ℝ) * F2 P.Hq d := by ring
  rw [e1] at hqp
  linarith

end P8Rad
