import Mathlib

/-!
# Generic p-center foundations for the p = 8 attainment problem (stages S00–S02)

All objects are p-generic; the p = 8 statements `P8_ATT` / `P8_NONATT` are
specialisations.

* `Pt := ℝ × ℝ`.  WARNING: Mathlib's `dist` on `ℝ × ℝ` is the sup-metric, so it is
  never used here; Euclidean distance is defined explicitly (`sqd`, `edist2`).
* `Q` is the closed unit square.
* `Cover S F r` : `0 ≤ r` and every `v ∈ S` has some center with `sqd v (F i) ≤ r ^ 2`.
* `rho p S` : infimum of the radii `r` for which some `F : Fin p → Pt` with all centers
  in `Q` covers `S` at radius `r` (handoff §1.1, "least nonnegative R").
* `rhoIS p S` : the literal inf–sup–min formula of handoff §1.1, proved equal to
  `rho p S` for `0 < p`, `S ⊆ Q` (`rho_eq_rhoIS`).
-/

namespace PC

open Set

/-- Points of the plane. -/
abbrev Pt := ℝ × ℝ

/-- Squared Euclidean distance. -/
def sqd (u v : Pt) : ℝ := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2

/-- Euclidean distance. -/
noncomputable def edist2 (u v : Pt) : ℝ := Real.sqrt (sqd u v)

/-- The closed unit square `[0,1]²`. -/
def Q : Set Pt := {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1}

/-- `F` covers `S` with closed disks of radius `r`. -/
def Cover {p : ℕ} (S : Set Pt) (F : Fin p → Pt) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ v ∈ S, ∃ i, sqd v (F i) ≤ r ^ 2

/-- Feasible radii, centers constrained to `Q`. -/
def Feas (p : ℕ) (S : Set Pt) : Set ℝ :=
  {r | ∃ F : Fin p → Pt, (∀ i, F i ∈ Q) ∧ Cover S F r}

/-- Feasible radii, centers anywhere in the plane. -/
def FeasR2 (p : ℕ) (S : Set Pt) : Set ℝ :=
  {r | ∃ F : Fin p → Pt, Cover S F r}

/-- The p-center radius of `S` (centers in `Q`). -/
noncomputable def rho (p : ℕ) (S : Set Pt) : ℝ := sInf (Feas p S)

/-- Nearest-center distance `min_i ‖v - F i‖`. -/
noncomputable def nearest {p : ℕ} (F : Fin p → Pt) (v : Pt) : ℝ := ⨅ i, edist2 v (F i)

/-- `rad_p(S,F) = sup_{v ∈ S} min_i ‖v - F i‖` (equal to `0` for empty `S`). -/
noncomputable def rad {p : ℕ} (S : Set Pt) (F : Fin p → Pt) : ℝ := ⨆ v : S, nearest F v

/-- The literal inf–sup formula `rho_p(S) = inf_{F ∈ Q^p} rad_p(S,F)`. -/
noncomputable def rhoIS (p : ℕ) (S : Set Pt) : ℝ :=
  ⨅ F : {F : Fin p → Pt // ∀ i, F i ∈ Q}, rad S F.1

/-- **P8-ATT**: some finite subset of the square attains the area 8-center radius. -/
def P8_ATT : Prop := ∃ V : Finset Pt, (∀ v ∈ V, v ∈ Q) ∧ rho 8 (V : Set Pt) = rho 8 Q

/-- **P8-NONATT**: every finite subset of the square has strictly smaller 8-center radius. -/
def P8_NONATT : Prop := ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 8 (V : Set Pt) < rho 8 Q

/-! ## S01: elementary metric facts -/

lemma sqd_nonneg (u v : Pt) : 0 ≤ sqd u v := by
  unfold sqd; positivity

lemma sqd_comm (u v : Pt) : sqd u v = sqd v u := by
  unfold sqd; ring

lemma edist2_nonneg (u v : Pt) : 0 ≤ edist2 u v := Real.sqrt_nonneg _

lemma edist2_le_iff {u v : Pt} {r : ℝ} (hr : 0 ≤ r) : edist2 u v ≤ r ↔ sqd u v ≤ r ^ 2 :=
  Real.sqrt_le_left hr

lemma edist2_sq (u v : Pt) : edist2 u v ^ 2 = sqd u v :=
  Real.sq_sqrt (sqd_nonneg u v)

lemma sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 ≤ b ^ 2 ↔ a ≤ b :=
  pow_le_pow_iff_left₀ ha hb two_ne_zero

/-- The center of the square. -/
noncomputable def ctr : Pt := (1 / 2, 1 / 2)

lemma ctr_mem : ctr ∈ Q := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [ctr]

lemma sqd_ctr_le {v : Pt} (hv : v ∈ Q) : sqd v ctr ≤ 1 / 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  unfold sqd ctr; nlinarith

/-! ### Clipping centers into the square -/

/-- Clamp a real into `[0,1]`. -/
noncomputable def clip1 (t : ℝ) : ℝ := max 0 (min t 1)

/-- Coordinatewise clamp of a point into `Q`. -/
noncomputable def clip (c : Pt) : Pt := (clip1 c.1, clip1 c.2)

lemma clip1_mem (t : ℝ) : 0 ≤ clip1 t ∧ clip1 t ≤ 1 := by
  unfold clip1
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma clip_mem (c : Pt) : clip c ∈ Q := by
  obtain ⟨a, b⟩ := clip1_mem c.1
  obtain ⟨d, e⟩ := clip1_mem c.2
  exact ⟨a, b, d, e⟩

lemma sq_sub_clip1_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (t : ℝ) :
    (a - clip1 t) ^ 2 ≤ (a - t) ^ 2 := by
  unfold clip1
  rcases le_total t 0 with h | h
  · rw [min_eq_left (by linarith), max_eq_left h]
    nlinarith
  · rcases le_total t 1 with h' | h'
    · rw [min_eq_left h', max_eq_right h]
    · rw [min_eq_right h', max_eq_right zero_le_one]
      nlinarith

/-- Clipping a center into `Q` never increases its distance to a point of `Q`. -/
lemma sqd_clip_le {v : Pt} (hv : v ∈ Q) (c : Pt) : sqd v (clip c) ≤ sqd v c := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  unfold sqd clip
  have := sq_sub_clip1_le h1 h2 c.1
  have := sq_sub_clip1_le h3 h4 c.2
  simp only
  linarith

/-- Centers may equivalently range over the whole plane (handoff §1.1). -/
theorem feas_eq_feasR2 {p : ℕ} {S : Set Pt} (hS : S ⊆ Q) : Feas p S = FeasR2 p S := by
  ext r
  constructor
  · rintro ⟨F, -, hF⟩
    exact ⟨F, hF⟩
  · rintro ⟨F, hr, hF⟩
    refine ⟨fun i => clip (F i), fun i => clip_mem _, hr, fun v hv => ?_⟩
    obtain ⟨i, hi⟩ := hF v hv
    exact ⟨i, (sqd_clip_le (hS hv) _).trans hi⟩

/-! ### Compactness: the feasible set is closed, so the infimum is attained -/

lemma isClosed_Q : IsClosed Q := by
  have h1 : IsClosed {x : Pt | 0 ≤ x.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {x : Pt | x.1 ≤ 1} := isClosed_le continuous_fst continuous_const
  have h3 : IsClosed {x : Pt | 0 ≤ x.2} := isClosed_le continuous_const continuous_snd
  have h4 : IsClosed {x : Pt | x.2 ≤ 1} := isClosed_le continuous_snd continuous_const
  have : Q = {x : Pt | 0 ≤ x.1} ∩ {x : Pt | x.1 ≤ 1} ∩ {x : Pt | 0 ≤ x.2} ∩ {x : Pt | x.2 ≤ 1} := by
    ext x; simp only [Q, Set.mem_ofPred_eq, mem_inter_iff, and_assoc]
  rw [this]
  exact ((h1.inter h2).inter h3).inter h4

lemma isCompact_Q : IsCompact Q := by
  have : Q = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext x; simp only [Q, Set.mem_ofPred_eq, mem_prod, mem_Icc, and_assoc]
  rw [this]
  exact isCompact_Icc.prod isCompact_Icc

instance : CompactSpace Q := isCompact_iff_compactSpace.mp isCompact_Q

lemma continuous_sqd_right (v : Pt) : Continuous fun c : Pt => sqd v c := by
  unfold sqd; fun_prop

/-- The set of feasible radii is closed (for every `S`, every `p`). -/
theorem isClosed_feas (p : ℕ) (S : Set Pt) : IsClosed (Feas p S) := by
  let C : Set ((Fin p → Q) × ℝ) :=
    {x | 0 ≤ x.2} ∩ ⋂ v ∈ S, ⋃ i : Fin p, {x | sqd v (x.1 i : Pt) ≤ x.2 ^ 2}
  have hC : IsClosed C := by
    refine (isClosed_le continuous_const continuous_snd).inter ?_
    refine isClosed_biInter fun v _ => isClosed_iUnion_of_finite fun i => ?_
    refine isClosed_le ?_ (continuous_snd.pow 2)
    exact (continuous_sqd_right v).comp
      (continuous_subtypeVal.comp ((continuous_apply i).comp continuous_fst))
  have himg : Prod.snd '' C = Feas p S := by
    ext r
    constructor
    · rintro ⟨⟨F, r'⟩, ⟨hr, hcov⟩, rfl⟩
      refine ⟨fun i => (F i : Pt), fun i => (F i).2, hr, fun v hv => ?_⟩
      have := mem_iInter₂.mp hcov v hv
      obtain ⟨i, hi⟩ := mem_iUnion.mp this
      exact ⟨i, hi⟩
    · rintro ⟨F, hFQ, hr, hcov⟩
      refine ⟨⟨fun i => ⟨F i, hFQ i⟩, r⟩, ⟨hr, ?_⟩, rfl⟩
      refine mem_iInter₂.mpr fun v hv => mem_iUnion.mpr ?_
      obtain ⟨i, hi⟩ := hcov v hv
      exact ⟨i, hi⟩
  rw [← himg]
  exact isClosedMap_snd_of_compactSpace C hC

lemma feas_bddBelow (p : ℕ) (S : Set Pt) : BddBelow (Feas p S) :=
  ⟨0, fun _ ⟨_, _, hr, _⟩ => hr⟩

lemma feas_nonempty {p : ℕ} (hp : 0 < p) {S : Set Pt} (hS : S ⊆ Q) : (Feas p S).Nonempty := by
  refine ⟨1, fun _ => ctr, fun _ => ctr_mem, zero_le_one, fun v hv => ⟨⟨0, hp⟩, ?_⟩⟩
  have := sqd_ctr_le (hS hv)
  norm_num; linarith

lemma rho_nonneg (p : ℕ) (S : Set Pt) : 0 ≤ rho p S :=
  Real.sInf_nonneg fun _ ⟨_, _, hr, _⟩ => hr

/-- Optimal centers exist for every `S ⊆ Q` (in particular finite `V` and `Q` itself). -/
theorem rho_attained {p : ℕ} (hp : 0 < p) {S : Set Pt} (hS : S ⊆ Q) :
    ∃ F : Fin p → Pt, (∀ i, F i ∈ Q) ∧ Cover S F (rho p S) :=
  (isClosed_feas p S).csInf_mem (feas_nonempty hp hS) (feas_bddBelow p S)

/-! ### Monotonicity -/

lemma Cover.mono_radius {p : ℕ} {S : Set Pt} {F : Fin p → Pt} {r s : ℝ}
    (h : Cover S F r) (hrs : r ≤ s) : Cover S F s := by
  refine ⟨h.1.trans hrs, fun v hv => ?_⟩
  obtain ⟨i, hi⟩ := h.2 v hv
  exact ⟨i, hi.trans (pow_le_pow_left₀ h.1 hrs 2)⟩

lemma Cover.mono_set {p : ℕ} {S T : Set Pt} {F : Fin p → Pt} {r : ℝ}
    (h : Cover T F r) (hST : S ⊆ T) : Cover S F r :=
  ⟨h.1, fun v hv => h.2 v (hST hv)⟩

/-- Set monotonicity `A ⊆ B ⊆ Q → rho_p(A) ≤ rho_p(B)`. -/
theorem rho_mono {p : ℕ} (hp : 0 < p) {A B : Set Pt} (hAB : A ⊆ B) (hB : B ⊆ Q) :
    rho p A ≤ rho p B :=
  csInf_le_csInf (feas_bddBelow p A) (feas_nonempty hp hB)
    fun _ ⟨F, hFQ, hc⟩ => ⟨F, hFQ, hc.mono_set hAB⟩

/-- Finite-demand monotonicity `rho_p(V) ≤ rho_p(Q)`. -/
theorem rho_le_rho_Q {p : ℕ} (hp : 0 < p) {S : Set Pt} (hS : S ⊆ Q) : rho p S ≤ rho p Q :=
  rho_mono hp hS subset_rfl

/-! ## S02: upper/lower bound principles and the certificate sandwich -/

/-- A covering certificate is an upper bound. -/
theorem rho_le_of_cover {p : ℕ} {S : Set Pt} {F : Fin p → Pt} (hFQ : ∀ i, F i ∈ Q) {R : ℝ}
    (h : Cover S F R) : rho p S ≤ R :=
  csInf_le (feas_bddBelow p S) ⟨F, hFQ, h⟩

/-- A finite obstruction (`≥ R²`, not `> R²`) is a lower bound. -/
theorem le_rho_of_obstruction {p : ℕ} (hp : 0 < p) {S : Set Pt} (hS : S ⊆ Q) {R : ℝ}
    (hR : 0 ≤ R)
    (hobs : ∀ G : Fin p → Pt, (∀ i, G i ∈ Q) → ∃ v ∈ S, ∀ i, R ^ 2 ≤ sqd v (G i)) :
    R ≤ rho p S := by
  refine le_csInf (feas_nonempty hp hS) ?_
  rintro r ⟨G, hGQ, hr, hcov⟩
  obtain ⟨v, hv, hfar⟩ := hobs G hGQ
  obtain ⟨i, hi⟩ := hcov v hv
  exact (sq_le_sq_of_nonneg hR hr).mp ((hfar i).trans hi)

/-- **Certificate sandwich** (handoff §1.3, p-generic): an area covering at radius `R`
together with a finite-set obstruction to every radius `< R` pins down both radii. -/
theorem sandwich {p : ℕ} (hp : 0 < p) {V : Set Pt} (hV : V ⊆ Q) {R : ℝ}
    {C : Fin p → Pt} (hCQ : ∀ i, C i ∈ Q) (hcov : Cover Q C R)
    (hobs : ∀ G : Fin p → Pt, (∀ i, G i ∈ Q) → ∃ v ∈ V, ∀ i, R ^ 2 ≤ sqd v (G i)) :
    rho p Q = R ∧ rho p V = R := by
  have h1 : rho p Q ≤ R := rho_le_of_cover hCQ hcov
  have h2 : R ≤ rho p V := le_rho_of_obstruction hp hV hcov.1 hobs
  have h3 : rho p V ≤ rho p Q := rho_le_rho_Q hp hV
  exact ⟨le_antisymm h1 (h2.trans h3), le_antisymm (h3.trans h1) h2⟩

/-- Generic attainment / non-attainment dichotomy. -/
theorem att_iff_not_nonatt (p : ℕ) (hp : 0 < p) :
    (∃ V : Finset Pt, (∀ v ∈ V, v ∈ Q) ∧ rho p (V : Set Pt) = rho p Q) ↔
      ¬ ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho p (V : Set Pt) < rho p Q := by
  constructor
  · rintro ⟨V, hV, heq⟩ hall
    exact (hall V hV).ne heq
  · intro h
    push Not at h
    obtain ⟨V, hV, hge⟩ := h
    exact ⟨V, hV, le_antisymm (rho_le_rho_Q hp fun v hv => hV v hv) hge⟩

theorem P8_ATT_iff_not_NONATT : P8_ATT ↔ ¬ P8_NONATT :=
  att_iff_not_nonatt 8 (by norm_num)

/-! ### Fidelity: `rho` equals the literal inf–sup–min formula -/

lemma nearest_nonneg {p : ℕ} (F : Fin p → Pt) (v : Pt) : 0 ≤ nearest F v :=
  Real.iInf_nonneg fun _ => edist2_nonneg _ _

lemma exists_nearest {p : ℕ} (hp : 0 < p) (F : Fin p → Pt) (v : Pt) :
    ∃ i, edist2 v (F i) = nearest F v := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  exact exists_eq_ciInf_of_finite

lemma nearest_le {p : ℕ} (F : Fin p → Pt) (v : Pt) (i : Fin p) : nearest F v ≤ edist2 v (F i) :=
  ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact edist2_nonneg _ _⟩ i

lemma nearest_le_iff {p : ℕ} (hp : 0 < p) (F : Fin p → Pt) (v : Pt) {r : ℝ} (hr : 0 ≤ r) :
    nearest F v ≤ r ↔ ∃ i, sqd v (F i) ≤ r ^ 2 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_nearest hp F v
    exact ⟨i, (edist2_le_iff hr).mp (hi ▸ h)⟩
  · rintro ⟨i, hi⟩
    exact (nearest_le F v i).trans ((edist2_le_iff hr).mpr hi)

lemma rad_nonneg {p : ℕ} (S : Set Pt) (F : Fin p → Pt) : 0 ≤ rad S F :=
  Real.iSup_nonneg fun _ => nearest_nonneg _ _

lemma nearest_le_two {p : ℕ} (hp : 0 < p) (F : Fin p → Pt) (hF : ∀ i, F i ∈ Q) {v : Pt}
    (hv : v ∈ Q) : nearest F v ≤ 2 := by
  refine (nearest_le_iff hp F v (by norm_num)).mpr ⟨⟨0, hp⟩, ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hv
  obtain ⟨b1, b2, b3, b4⟩ := hF ⟨0, hp⟩
  unfold sqd; nlinarith

lemma rad_le_iff {p : ℕ} (hp : 0 < p) {S : Set Pt} (hS : S ⊆ Q) (F : Fin p → Pt)
    (hF : ∀ i, F i ∈ Q) {r : ℝ} (hr : 0 ≤ r) : rad S F ≤ r ↔ Cover S F r := by
  constructor
  · intro h
    refine ⟨hr, fun v hv => (nearest_le_iff hp F v hr).mp ?_⟩
    refine le_trans ?_ h
    exact le_ciSup (f := fun w : S => nearest F w)
      ⟨2, by rintro _ ⟨w, rfl⟩; exact nearest_le_two hp F hF (hS w.2)⟩ ⟨v, hv⟩
  · intro h
    exact Real.iSup_le (fun w => (nearest_le_iff hp F w hr).mpr (h.2 w w.2)) hr

/-- **Statement fidelity**: for `0 < p` and `S ⊆ Q`, `rho p S` is exactly
`inf_{F ∈ Q^p} sup_{v ∈ S} min_i ‖v - F i‖` (with the convention `sup ∅ = 0`). -/
theorem rho_eq_rhoIS {p : ℕ} (hp : 0 < p) {S : Set Pt} (hS : S ⊆ Q) : rho p S = rhoIS p S := by
  have : Nonempty {F : Fin p → Pt // ∀ i, F i ∈ Q} := ⟨⟨fun _ => ctr, fun _ => ctr_mem⟩⟩
  have hbdd : BddBelow (Set.range fun G : {F : Fin p → Pt // ∀ i, F i ∈ Q} => rad S G.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨G, rfl⟩
    exact rad_nonneg S G.1
  unfold rhoIS
  apply le_antisymm
  · refine le_ciInf fun F => ?_
    exact csInf_le (feas_bddBelow p S)
      ⟨F.1, F.2, (rad_le_iff hp hS F.1 F.2 (rad_nonneg S F.1)).mp le_rfl⟩
  · refine le_csInf (feas_nonempty hp hS) ?_
    rintro r ⟨F, hFQ, hcov⟩
    have h1 : (⨅ G : {F : Fin p → Pt // ∀ i, F i ∈ Q}, rad S G.1) ≤ rad S F :=
      ciInf_le (f := fun G : {F : Fin p → Pt // ∀ i, F i ∈ Q} => rad S G.1) hbdd ⟨F, hFQ⟩
    exact h1.trans ((rad_le_iff hp hS F hFQ hcov.1).mpr hcov)

/-! ## Weighted-variance edge certificates (handoff §3.2) -/

/-- Weighted mean of finitely many points. -/
def wmean {ι : Type*} (s : Finset ι) (w : ι → ℝ) (v : ι → Pt) : Pt :=
  (∑ k ∈ s, w k * (v k).1, ∑ k ∈ s, w k * (v k).2)

/-- Weighted variance `W = Σ w_k ‖v_k‖² - ‖m‖²`. -/
def wvar {ι : Type*} (s : Finset ι) (w : ι → ℝ) (v : ι → Pt) : ℝ :=
  ∑ k ∈ s, w k * ((v k).1 ^ 2 + (v k).2 ^ 2) - ((wmean s w v).1 ^ 2 + (wmean s w v).2 ^ 2)

/-- The weighted variance identity, valid for every center `c`. -/
theorem wvar_identity {ι : Type*} (s : Finset ι) (w : ι → ℝ) (v : ι → Pt)
    (hw : ∑ k ∈ s, w k = 1) (c : Pt) :
    ∑ k ∈ s, w k * sqd (v k) c = sqd c (wmean s w v) + wvar s w v := by
  have key : ∀ k ∈ s, w k * sqd (v k) c =
      w k * ((v k).1 ^ 2 + (v k).2 ^ 2) - 2 * c.1 * (w k * (v k).1)
        - 2 * c.2 * (w k * (v k).2) + (c.1 ^ 2 + c.2 ^ 2) * w k := by
    intro k _; unfold sqd; ring
  rw [Finset.sum_congr rfl key]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
  unfold wvar wmean sqd
  ring

/-- **Edge soundness**: nonnegative weights summing to one with `W ≥ R²` force, for every
center `c`, some point of the edge at squared distance `≥ R²` from `c`. -/
theorem edge_far {ι : Type*} (s : Finset ι) (w : ι → ℝ) (v : ι → Pt)
    (hw0 : ∀ k ∈ s, 0 ≤ w k) (hw : ∑ k ∈ s, w k = 1) {R : ℝ}
    (hW : R ^ 2 ≤ wvar s w v) (c : Pt) : ∃ k ∈ s, R ^ 2 ≤ sqd (v k) c := by
  by_contra hcon
  push Not at hcon
  have hpos : ∃ k ∈ s, 0 < w k := by
    by_contra h
    push Not at h
    have : ∑ k ∈ s, w k ≤ 0 := Finset.sum_nonpos h
    linarith
  have hlt : ∑ k ∈ s, w k * sqd (v k) c < ∑ k ∈ s, w k * R ^ 2 := by
    refine Finset.sum_lt_sum (fun k hk => ?_) ?_
    · exact mul_le_mul_of_nonneg_left (hcon k hk).le (hw0 k hk)
    · obtain ⟨k, hk, hwk⟩ := hpos
      exact ⟨k, hk, mul_lt_mul_of_pos_left (hcon k hk) hwk⟩
  rw [← Finset.sum_mul, hw, one_mul, wvar_identity s w v hw c] at hlt
  have := sqd_nonneg c (wmean s w v)
  linarith

/-! ## Hypergraph obstruction soundness (handoff §3.2, "soundness without Helly") -/

/-- A hyperedge `e` of demand indices is *far at `R`* if no center is within `< R` of all of it. -/
def FarEdge {n : ℕ} (v : Fin n → Pt) (R : ℝ) (e : Finset (Fin n)) : Prop :=
  ∀ c : Pt, ∃ k ∈ e, R ^ 2 ≤ sqd (v k) c

/-- `col` makes some edge of `E` monochromatic. -/
def HasMono {n p : ℕ} (E : List (Finset (Fin n))) (col : Fin n → Fin p) : Prop :=
  ∃ e ∈ E, ∃ j : Fin p, ∀ k ∈ e, col k = j

/-- If every `p`-coloring has a monochromatic far edge, every `p` centers leave some demand
point at squared distance `≥ R²` from all of them. -/
theorem obstruction_of_noncolorable {n p : ℕ} (hp : 0 < p) (v : Fin n → Pt) (R : ℝ)
    (E : List (Finset (Fin n))) (hE : ∀ e ∈ E, FarEdge v R e)
    (hcol : ∀ col : Fin n → Fin p, HasMono E col) :
    ∀ G : Fin p → Pt, ∃ k, ∀ i, R ^ 2 ≤ sqd (v k) (G i) := by
  intro G
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  have hmin : ∀ k : Fin n, ∃ i ∈ (Finset.univ : Finset (Fin p)),
      ∀ i' ∈ (Finset.univ : Finset (Fin p)), sqd (v k) (G i) ≤ sqd (v k) (G i') :=
    fun k => Finset.exists_min_image _ _ hne
  choose col _ hcolmin using hmin
  obtain ⟨e, he, j, hj⟩ := hcol col
  obtain ⟨k, hk, hfar⟩ := hE e he (G j)
  refine ⟨k, fun i => ?_⟩
  have h1 := hcolmin k i (Finset.mem_univ _)
  rw [hj k hk] at h1
  exact hfar.trans h1

/-- Finite-witness lower bound from a non-colorable far-edge hypergraph. -/
theorem le_rho_of_noncolorable {n p : ℕ} (hp : 0 < p) (v : Fin n → Pt) (hvQ : ∀ k, v k ∈ Q)
    {R : ℝ} (hR : 0 ≤ R) (E : List (Finset (Fin n))) (hE : ∀ e ∈ E, FarEdge v R e)
    (hcol : ∀ col : Fin n → Fin p, HasMono E col) :
    R ≤ rho p (Set.range v) := by
  refine le_rho_of_obstruction hp (by rintro _ ⟨k, rfl⟩; exact hvQ k) hR fun G _ => ?_
  obtain ⟨k, hk⟩ := obstruction_of_noncolorable hp v R E hE hcol G
  exact ⟨v k, ⟨k, rfl⟩, hk⟩

end PC

/-! ## Elaborated statements (for fidelity review) -/
#check @PC.P8_ATT
#print PC.P8_ATT
#print PC.P8_NONATT
#print PC.rho
#print PC.Feas
#print PC.Cover
#print PC.sqd
#print PC.Q
#check @PC.rho_eq_rhoIS
#check @PC.sandwich
#check @PC.P8_ATT_iff_not_NONATT
