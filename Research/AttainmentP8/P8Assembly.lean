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

/-! # Part II — the Melissen–Schuur (1996) symmetric eight-disk family

Configurations `msC a b c d` (two reflection axes): a 4-orbit `(a,b)`, the axis pairs
`(c,1/2),(1-c,1/2)` and `(1/2,d),(1/2,1-d)`.  `MSFam a b c d R` is a small parameter box
together with the four contact inequalities of Fig. 3b:

* corner            `(0,0)`      within `R` of `(a,b)`:   `a² + b² ≤ R²`
* left-edge point   `(0,2b)`     within `R` of `(c,1/2)`: `c² + (2b-1/2)² ≤ R²`
* bottom-edge point `(2a,0)`     within `R` of `(1/2,d)`: `(2a-1/2)² + d² ≤ R²`
* axis point        `(c+R,1/2)`  within `R` of `(1/2,d)`: `(c+R-1/2)² + (1/2-d)² ≤ R²`

`R_MS` is the least radius of the family (it exists by compactness).  No degree-28
algebra is used anywhere: tight contacts enter only through these inequalities.
-/

namespace P8F

open PC

/-- Orientation (twice the signed area) of `p q x`. -/
def orient (p q x : Pt) : ℝ := (q.1 - p.1) * (x.2 - p.2) - (q.2 - p.2) * (x.1 - p.1)

lemma orient_swap (V q x : Pt) : orient q V x = - orient V q x := by
  unfold orient; ring

lemma tri_sum (V p q x : Pt) :
    orient p q x + orient q V x + orient V p x = orient V p q := by
  unfold orient; ring

lemma tri_fst (V p q x : Pt) :
    orient V p q * x.1 = orient p q x * V.1 + orient q V x * p.1 + orient V p x * q.1 := by
  unfold orient; ring

lemma tri_snd (V p q x : Pt) :
    orient V p q * x.2 = orient p q x * V.2 + orient q V x * p.2 + orient V p x * q.2 := by
  unfold orient; ring

/-- Scaled barycentric (weighted-variance) identity for a triangle. -/
lemma tri_identity (V p q x C : Pt) :
    orient V p q * (orient p q x * sqd V C + orient q V x * sqd p C + orient V p x * sqd q C)
      - orient V p q ^ 2 * sqd x C
    = orient p q x * orient q V x * sqd V p + orient q V x * orient V p x * sqd p q
      + orient V p x * orient p q x * sqd q V := by
  unfold orient sqd; ring

/-- **Strict fan-triangle lemma.**  Let `(V,p,q)` be a counterclockwise triangle containing `x`.
If `V` lies strictly inside the closed `R`-disk about `C` and `p, q` lie in it, then `x`
lies strictly inside, unless `x` is one of the outer vertices `p`, `q`. -/
lemma fan_tri {V p q x C : Pt} {R : ℝ}
    (hD : 0 < orient V p q) (hwV : 0 ≤ orient p q x) (hwp : 0 ≤ orient q V x)
    (hwq : 0 ≤ orient V p x) (hV : sqd V C < R ^ 2) (hp : sqd p C ≤ R ^ 2)
    (hq : sqd q C ≤ R ^ 2) : sqd x C < R ^ 2 ∨ x = p ∨ x = q := by
  have hsum := tri_sum V p q x
  have hid := tri_identity V p q x C
  have h1 := tri_fst V p q x
  have h2 := tri_snd V p q x
  have sVp := sqd_nonneg V p
  have spq := sqd_nonneg p q
  have sqV := sqd_nonneg q V
  have hpC : orient q V x * sqd p C ≤ orient q V x * R ^ 2 := mul_le_mul_of_nonneg_left hp hwp
  have hqC : orient V p x * sqd q C ≤ orient V p x * R ^ 2 := mul_le_mul_of_nonneg_left hq hwq
  rcases hwV.lt_or_eq with hV0 | hV0
  · left
    have hVC : orient p q x * sqd V C < orient p q x * R ^ 2 := mul_lt_mul_of_pos_left hV hV0
    have hS : orient p q x * sqd V C + orient q V x * sqd p C + orient V p x * sqd q C
        < orient V p q * R ^ 2 := by
      rw [← hsum]; linarith
    have hP : 0 ≤ orient p q x * orient q V x * sqd V p + orient q V x * orient V p x * sqd p q
        + orient V p x * orient p q x * sqd q V := by positivity
    have key : orient V p q ^ 2 * sqd x C < orient V p q ^ 2 * R ^ 2 := by
      have := mul_lt_mul_of_pos_left hS hD
      nlinarith
    exact lt_of_mul_lt_mul_left key (sq_nonneg _)
  · rcases hwp.lt_or_eq with hp0 | hp0
    · rcases hwq.lt_or_eq with hq0 | hq0
      · left
        have hpq : 0 < sqd p q := by
          rcases (sqd_nonneg p q).lt_or_eq with h | h
          · exact h
          · exfalso
            have hz : sqd p q = 0 := h.symm
            unfold sqd at hz
            have e1 : (p.1 - q.1) ^ 2 = 0 := by
              nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
            have e2 : (p.2 - q.2) ^ 2 = 0 := by
              nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
            have f1 : p.1 = q.1 := by
              have := (pow_eq_zero_iff two_ne_zero).mp e1; linarith
            have f2 : p.2 = q.2 := by
              have := (pow_eq_zero_iff two_ne_zero).mp e2; linarith
            have : orient V p q = 0 := by unfold orient; rw [f1, f2]; ring
            linarith
        have hS : orient q V x * sqd p C + orient V p x * sqd q C ≤ orient V p q * R ^ 2 := by
          rw [← hsum, ← hV0]; linarith
        have hP : 0 < orient q V x * orient V p x * sqd p q := by positivity
        have key : orient V p q ^ 2 * sqd x C < orient V p q ^ 2 * R ^ 2 := by
          have := mul_le_mul_of_nonneg_left hS hD.le
          rw [← hV0] at hid
          nlinarith
        exact lt_of_mul_lt_mul_left key (sq_nonneg _)
      · -- weight of `q` vanishes: `x = p`
        right; left
        have hw : orient q V x = orient V p q := by linarith
        apply Prod.ext
        · have : orient V p q * x.1 = orient V p q * p.1 := by
            rw [h1, ← hV0, ← hq0, hw]; ring
          exact mul_left_cancel₀ hD.ne' this
        · have : orient V p q * x.2 = orient V p q * p.2 := by
            rw [h2, ← hV0, ← hq0, hw]; ring
          exact mul_left_cancel₀ hD.ne' this
    · -- weight of `p` vanishes: `x = q`
      right; right
      have hw : orient V p x = orient V p q := by linarith
      apply Prod.ext
      · have : orient V p q * x.1 = orient V p q * q.1 := by
          rw [h1, ← hV0, ← hp0, hw]; ring
        exact mul_left_cancel₀ hD.ne' this
      · have : orient V p q * x.2 = orient V p q * q.2 := by
          rw [h2, ← hV0, ← hp0, hw]; ring
        exact mul_left_cancel₀ hD.ne' this

/-- Cyclic sign lemma for a seven-ray fan whose rays positively span the plane. -/
lemma fan7 {s0 s1 s2 s3 s4 s5 s6 : ℝ}
    (hsum : 2 / 15 * s0 + 1 / 5 * s2 + 2 / 5 * s3 + 4 / 15 * s5 = 0) :
    (0 ≤ s0 ∧ s1 ≤ 0) ∨ (0 ≤ s1 ∧ s2 ≤ 0) ∨ (0 ≤ s2 ∧ s3 ≤ 0) ∨ (0 ≤ s3 ∧ s4 ≤ 0) ∨
      (0 ≤ s4 ∧ s5 ≤ 0) ∨ (0 ≤ s5 ∧ s6 ≤ 0) ∨ (0 ≤ s6 ∧ s0 ≤ 0) := by
  by_contra hcon
  simp only [not_or, not_and, not_le] at hcon
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hcon
  rcases le_or_gt 0 s0 with H | H
  · have g1 := h0 H
    have g2 := h1 g1.le
    have g3 := h2 g2.le
    have g4 := h3 g3.le
    have g5 := h4 g4.le
    linarith
  · have n6 : s6 < 0 := by
      by_contra hc; push Not at hc; linarith [h6 hc]
    have n5 : s5 < 0 := by
      by_contra hc; push Not at hc; linarith [h5 hc]
    have n4 : s4 < 0 := by
      by_contra hc; push Not at hc; linarith [h4 hc]
    have n3 : s3 < 0 := by
      by_contra hc; push Not at hc; linarith [h3 hc]
    have n2 : s2 < 0 := by
      by_contra hc; push Not at hc; linarith [h2 hc]
    linarith

/-- The Melissen–Schuur symmetric configuration. -/
noncomputable def msC (a b c d : ℝ) : Fin 8 → Pt :=
  ![(a, b), (1 - a, b), (a, 1 - b), (1 - a, 1 - b), (c, 1 / 2), (1 - c, 1 / 2), (1 / 2, d),
    (1 / 2, 1 - d)]

/-- The Melissen–Schuur family: parameter box and the four contact inequalities. -/
def MSFam (a b c d R : ℝ) : Prop :=
  1 / 5 ≤ a ∧ a ≤ 11 / 50 ∧ 3 / 20 ≤ b ∧ b ≤ 4 / 25 ∧ 17 / 100 ≤ c ∧ c ≤ 19 / 100 ∧
  49 / 200 ≤ d ∧ d ≤ 1 / 4 ∧ 13 / 50 ≤ R ∧ R ≤ 261 / 1000 ∧
  a ^ 2 + b ^ 2 ≤ R ^ 2 ∧ c ^ 2 + (2 * b - 1 / 2) ^ 2 ≤ R ^ 2 ∧
  (2 * a - 1 / 2) ^ 2 + d ^ 2 ≤ R ^ 2 ∧ (c + R - 1 / 2) ^ 2 + (1 / 2 - d) ^ 2 ≤ R ^ 2

/-- Common apex of the seven fan triangles in the quarter square. -/
noncomputable def fanV : Pt := (3 / 10, 1 / 3)

/-- Generic sector step: from the two sign conditions of a fan sector to `fan_tri`. -/
lemma sector {V p q x C : Pt} {R : ℝ} (hD : 0 < orient V p q) (hw : 0 ≤ orient p q x)
    (s0 : 0 ≤ orient V p x) (s1 : orient V q x ≤ 0) (hV : sqd V C < R ^ 2)
    (hp : sqd p C ≤ R ^ 2) (hq : sqd q C ≤ R ^ 2) : sqd x C < R ^ 2 ∨ x = p ∨ x = q :=
  fan_tri hD hw (by rw [orient_swap]; linarith) s0 hV hp hq

/-- Strict vertex facts of the fan (uniform over the parameter box). -/
lemma fan_strict {a b c d R : ℝ} (h : MSFam a b c d R) :
    sqd fanV (a, b) < R ^ 2 ∧ sqd fanV (c, 1 / 2) < R ^ 2 ∧ sqd fanV (1 / 2, d) < R ^ 2 ∧
    sqd ((1 / 2 : ℝ), (0 : ℝ)) (1 / 2, d) < R ^ 2 ∧
    sqd ((1 / 2 : ℝ), (1 / 2 : ℝ)) (1 / 2, d) < R ^ 2 ∧
    sqd ((0 : ℝ), (1 / 2 : ℝ)) (c, 1 / 2) < R ^ 2 := by
  obtain ⟨ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, hR1, -⟩ := h
  have hRR : (13 / 50 : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by norm_num) hR1 2
  have ka := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 ha2)
  have kb := mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hb2)
  have kc := mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hc2)
  have kd := mul_nonneg (sub_nonneg.2 hd1) (sub_nonneg.2 hd2)
  simp only [sqd, fanV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Quarter-square lemma.**  Every point of `[0,1/2]²` is strictly inside one of the disks
about `(a,b)`, `(c,1/2)`, `(1/2,d)`, or is one of the four contact points. -/
lemma quarter {a b c d R : ℝ} (h : MSFam a b c d R) {x : Pt}
    (hx1 : 0 ≤ x.1) (hx2 : x.1 ≤ 1 / 2) (hy1 : 0 ≤ x.2) (hy2 : x.2 ≤ 1 / 2) :
    sqd x (a, b) < R ^ 2 ∨ sqd x (c, 1 / 2) < R ^ 2 ∨ sqd x (1 / 2, d) < R ^ 2 ∨
      x = (0, 0) ∨ x = (0, 2 * b) ∨ x = (2 * a, 0) ∨ x = (c + R, 1 / 2) := by
  obtain ⟨vA, vL, vB, pB2, pB3, pL5⟩ := fan_strict h
  obtain ⟨ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, hR1, hR2, I1, I2, I3, I4⟩ := h
  -- closed-disk facts at the boundary vertices of the fan
  have pA0 : sqd ((0 : ℝ), (0 : ℝ)) (a, b) ≤ R ^ 2 := by simp only [sqd]; linarith
  have pA1 : sqd (2 * a, (0 : ℝ)) (a, b) ≤ R ^ 2 := by simp only [sqd]; linarith
  have pA6 : sqd ((0 : ℝ), 2 * b) (a, b) ≤ R ^ 2 := by simp only [sqd]; linarith
  have pB1 : sqd (2 * a, (0 : ℝ)) (1 / 2, d) ≤ R ^ 2 := by simp only [sqd]; linarith
  have pB4 : sqd (c + R, (1 / 2 : ℝ)) (1 / 2, d) ≤ R ^ 2 := by simp only [sqd]; linarith
  have pL4 : sqd (c + R, (1 / 2 : ℝ)) (c, 1 / 2) ≤ R ^ 2 := by simp only [sqd]; linarith
  have pL6 : sqd ((0 : ℝ), 2 * b) (c, 1 / 2) ≤ R ^ 2 := by simp only [sqd]; linarith
  -- the seven fan sectors around `fanV`
  have hsum : 2 / 15 * orient fanV (0, 0) x + 1 / 5 * orient fanV (1 / 2, 0) x
      + 2 / 5 * orient fanV (1 / 2, 1 / 2) x + 4 / 15 * orient fanV (0, 1 / 2) x = 0 := by
    simp only [orient, fanV]; ring
  rcases fan7 (s1 := orient fanV (2 * a, 0) x) (s4 := orient fanV (c + R, 1 / 2) x)
      (s6 := orient fanV (0, 2 * b) x) hsum with
    ⟨s0, s1⟩ | ⟨s0, s1⟩ | ⟨s0, s1⟩ | ⟨s0, s1⟩ | ⟨s0, s1⟩ | ⟨s0, s1⟩ | ⟨s0, s1⟩
  · -- sector (0,0) → (2a,0), disk about (a,b)
    have hD : 0 < orient fanV (0, 0) (2 * a, 0) := by simp only [orient, fanV]; linarith
    have hw : 0 ≤ orient (0, 0) (2 * a, 0) x := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * a) hy1
      simp only [orient]; linarith
    rcases sector hD hw s0 s1 vA pA0 pA1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · -- sector (2a,0) → (1/2,0), disk about (1/2,d)
    have hD : 0 < orient fanV (2 * a, 0) (1 / 2, 0) := by simp only [orient, fanV]; linarith
    have hw : 0 ≤ orient (2 * a, 0) (1 / 2, 0) x := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - 2 * a) hy1
      simp only [orient]; linarith
    rcases sector hD hw s0 s1 vB pB1 pB2.le with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · subst h; exact Or.inr (Or.inr (Or.inl pB2))
  · -- sector (1/2,0) → (1/2,1/2), disk about (1/2,d)
    have hD : 0 < orient fanV (1 / 2, 0) (1 / 2, 1 / 2) := by simp only [orient, fanV]; norm_num
    have hw : 0 ≤ orient (1 / 2, 0) (1 / 2, 1 / 2) x := by simp only [orient]; linarith
    rcases sector hD hw s0 s1 vB pB2.le pB3.le with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · subst h; exact Or.inr (Or.inr (Or.inl pB2))
    · subst h; exact Or.inr (Or.inr (Or.inl pB3))
  · -- sector (1/2,1/2) → (c+R,1/2), disk about (1/2,d)
    have hD : 0 < orient fanV (1 / 2, 1 / 2) (c + R, 1 / 2) := by
      simp only [orient, fanV]; linarith
    have hw : 0 ≤ orient (1 / 2, 1 / 2) (c + R, 1 / 2) x := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - c - R) (by linarith : (0 : ℝ) ≤ 1 / 2 - x.2)
      simp only [orient]; linarith
    rcases sector hD hw s0 s1 vB pB3.le pB4 with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · subst h; exact Or.inr (Or.inr (Or.inl pB3))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · -- sector (c+R,1/2) → (0,1/2), disk about (c,1/2)
    have hD : 0 < orient fanV (c + R, 1 / 2) (0, 1 / 2) := by
      simp only [orient, fanV]; linarith
    have hw : 0 ≤ orient (c + R, 1 / 2) (0, 1 / 2) x := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ c + R) (by linarith : (0 : ℝ) ≤ 1 / 2 - x.2)
      simp only [orient]; linarith
    rcases sector hD hw s0 s1 vL pL4 pL5.le with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · subst h; exact Or.inr (Or.inl pL5)
  · -- sector (0,1/2) → (0,2b), disk about (c,1/2)
    have hD : 0 < orient fanV (0, 1 / 2) (0, 2 * b) := by simp only [orient, fanV]; linarith
    have hw : 0 ≤ orient (0, 1 / 2) (0, 2 * b) x := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - 2 * b) hx1
      simp only [orient]; linarith
    rcases sector hD hw s0 s1 vL pL5.le pL6 with h | h | h
    · exact Or.inr (Or.inl h)
    · subst h; exact Or.inr (Or.inl pL5)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · -- sector (0,2b) → (0,0), disk about (a,b)
    have hD : 0 < orient fanV (0, 2 * b) (0, 0) := by simp only [orient, fanV]; linarith
    have hw : 0 ≤ orient (0, 2 * b) (0, 0) x := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * b) hx1
      simp only [orient]; linarith
    rcases sector hD hw s0 s1 vA pA6 pA0 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- Folding a point of `Q` into the quarter `[0,1/2]²` by the two reflections; the
reflections permute the eight centers of every symmetric configuration. -/
lemma fold {x : Pt} (hx : x ∈ Q) : ∃ y : Pt, (0 ≤ y.1 ∧ y.1 ≤ 1 / 2 ∧ 0 ≤ y.2 ∧ y.2 ≤ 1 / 2) ∧
    ∃ iA iL iB : Fin 8, ∀ a b c d : ℝ, sqd x (msC a b c d iA) = sqd y (a, b) ∧
      sqd x (msC a b c d iL) = sqd y (c, 1 / 2) ∧ sqd x (msC a b c d iB) = sqd y (1 / 2, d) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  rcases le_total x.1 (1 / 2) with hx1 | hx1 <;> rcases le_total x.2 (1 / 2) with hx2 | hx2
  · refine ⟨x, ⟨h1, hx1, h3, hx2⟩, 0, 4, 6, fun a b c d => ⟨?_, ?_, ?_⟩⟩ <;> simp [msC]
  · refine ⟨(x.1, 1 - x.2), ⟨h1, hx1, by linarith, by linarith⟩, 2, 4, 7,
      fun a b c d => ⟨?_, ?_, ?_⟩⟩ <;> simp [msC, sqd] <;> ring
  · refine ⟨(1 - x.1, x.2), ⟨by linarith, by linarith, h3, hx2⟩, 1, 5, 6,
      fun a b c d => ⟨?_, ?_, ?_⟩⟩ <;> simp [msC, sqd] <;> ring
  · refine ⟨(1 - x.1, 1 - x.2), ⟨by linarith, by linarith, by linarith, by linarith⟩, 3, 5, 7,
      fun a b c d => ⟨?_, ?_, ?_⟩⟩ <;> simp [msC, sqd] <;> ring

lemma MSFam.R_pos {a b c d R : ℝ} (h : MSFam a b c d R) : 0 < R := by
  obtain ⟨-, -, -, -, -, -, -, -, hR1, -⟩ := h
  linarith

/-- The centers of every family member lie in `Q`. -/
lemma msC_mem {a b c d R : ℝ} (h : MSFam a b c d R) (i : Fin 8) : msC a b c d i ∈ Q := by
  obtain ⟨ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, -⟩ := h
  fin_cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [msC] <;> linarith

/-- **Upper bound.**  Every member of the family covers the unit square at radius `R`. -/
theorem ms_cover {a b c d R : ℝ} (h : MSFam a b c d R) : Cover Q (msC a b c d) R := by
  refine ⟨h.R_pos.le, fun x hx => ?_⟩
  obtain ⟨y, ⟨hy1, hy2, hy3, hy4⟩, iA, iL, iB, hmap⟩ := fold hx
  obtain ⟨eA, eL, eB⟩ := hmap a b c d
  have I := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, I1, I2, I3, I4⟩ := I
  rcases quarter h hy1 hy2 hy3 hy4 with hA | hL | hB | rfl | rfl | rfl | rfl
  · exact ⟨iA, by rw [eA]; exact hA.le⟩
  · exact ⟨iL, by rw [eL]; exact hL.le⟩
  · exact ⟨iB, by rw [eB]; exact hB.le⟩
  · exact ⟨iA, by rw [eA]; simp only [sqd]; linarith⟩
  · exact ⟨iA, by rw [eA]; simp only [sqd]; linarith⟩
  · exact ⟨iB, by rw [eB]; simp only [sqd]; linarith⟩
  · exact ⟨iB, by rw [eB]; simp only [sqd]; linarith⟩

/-- Elementary step for moving a disk by `ε` towards/away from a strictly covered point. -/
lemma small_step {S R ε t : ℝ} (hε : 0 < ε) (e1 : ε < 1) (e2 : ε < (R ^ 2 - S) / 3)
    (ht : t ≤ 1) : S + 2 * ε * t + ε ^ 2 < R ^ 2 := by
  have k1 : ε * t ≤ ε * 1 := mul_le_mul_of_nonneg_left ht hε.le
  have k2 : ε * ε ≤ ε * 1 := mul_le_mul_of_nonneg_left e1.le hε.le
  nlinarith

/-- **Pointwise strict improvement.**  The symmetric perturbation
`(a,b,c,d) ↦ (a-ε, b, c+ε, d-ε)` eventually covers each fixed point of `Q` strictly. -/
theorem ms_pointwise {a b c d R : ℝ} (h : MSFam a b c d R) (x : Pt) (hx : x ∈ Q) :
    ∃ ε0 > 0, ∀ ε : ℝ, 0 < ε → ε < ε0 →
      ∃ i, sqd x (msC (a - ε) b (c + ε) (d - ε) i) < R ^ 2 := by
  obtain ⟨y, ⟨hy1, hy2, hy3, hy4⟩, iA, iL, iB, hmap⟩ := fold hx
  have hR := h.R_pos
  have I := h
  obtain ⟨ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, hR1, hR2, I1, I2, I3, I4⟩ := I
  rcases quarter h hy1 hy2 hy3 hy4 with hA | hL | hB | rfl | rfl | rfl | rfl
  · refine ⟨min 1 ((R ^ 2 - sqd y (a, b)) / 3), lt_min one_pos (by linarith),
      fun ε hε hlt => ⟨iA, ?_⟩⟩
    rw [(hmap (a - ε) b (c + ε) (d - ε)).1]
    have : sqd y (a - ε, b) = sqd y (a, b) + 2 * ε * (y.1 - a) + ε ^ 2 := by
      simp only [sqd]; ring
    rw [this]
    exact small_step hε (lt_of_lt_of_le hlt (min_le_left _ _))
      (lt_of_lt_of_le hlt (min_le_right _ _)) (by linarith)
  · refine ⟨min 1 ((R ^ 2 - sqd y (c, 1 / 2)) / 3), lt_min one_pos (by linarith),
      fun ε hε hlt => ⟨iL, ?_⟩⟩
    rw [(hmap (a - ε) b (c + ε) (d - ε)).2.1]
    have : sqd y (c + ε, 1 / 2) = sqd y (c, 1 / 2) + 2 * ε * (c - y.1) + ε ^ 2 := by
      simp only [sqd]; ring
    rw [this]
    exact small_step hε (lt_of_lt_of_le hlt (min_le_left _ _))
      (lt_of_lt_of_le hlt (min_le_right _ _)) (by linarith)
  · refine ⟨min 1 ((R ^ 2 - sqd y (1 / 2, d)) / 3), lt_min one_pos (by linarith),
      fun ε hε hlt => ⟨iB, ?_⟩⟩
    rw [(hmap (a - ε) b (c + ε) (d - ε)).2.2]
    have : sqd y (1 / 2, d - ε) = sqd y (1 / 2, d) + 2 * ε * (y.2 - d) + ε ^ 2 := by
      simp only [sqd]; ring
    rw [this]
    exact small_step hε (lt_of_lt_of_le hlt (min_le_left _ _))
      (lt_of_lt_of_le hlt (min_le_right _ _)) (by linarith)
  · -- corner `(0,0)`: the disk about `(a,b)` moves towards it
    refine ⟨2 * a, by linarith, fun ε hε hlt => ⟨iA, ?_⟩⟩
    rw [(hmap (a - ε) b (c + ε) (d - ε)).1]
    have := mul_pos hε (sub_pos.2 hlt)
    simp only [sqd]; linarith
  · -- left-edge point `(0,2b)`: the disk about `(a,b)` moves towards it
    refine ⟨2 * a, by linarith, fun ε hε hlt => ⟨iA, ?_⟩⟩
    rw [(hmap (a - ε) b (c + ε) (d - ε)).1]
    have := mul_pos hε (sub_pos.2 hlt)
    simp only [sqd]; linarith
  · -- bottom-edge point `(2a,0)`: the disk about `(1/2,d)` moves towards it
    refine ⟨2 * d, by linarith, fun ε hε hlt => ⟨iB, ?_⟩⟩
    rw [(hmap (a - ε) b (c + ε) (d - ε)).2.2]
    have := mul_pos hε (sub_pos.2 hlt)
    simp only [sqd]; linarith
  · -- axis point `(c+R,1/2)`: the disk about `(c,1/2)` moves towards it
    refine ⟨2 * R, by linarith, fun ε hε hlt => ⟨iL, ?_⟩⟩
    rw [(hmap (a - ε) b (c + ε) (d - ε)).2.1]
    have := mul_pos hε (sub_pos.2 hlt)
    simp only [sqd]; linarith

/-- Generic slack lemma: if a family of center tuples eventually covers each point of `Q`
strictly, then every finite `V ⊆ Q` has p-center radius `< R`. -/
theorem rho_lt_of_pointwise {p : ℕ} (V : Finset Pt) (hV : ∀ v ∈ V, v ∈ Q) {R : ℝ} (hR : 0 < R)
    (G : ℝ → Fin p → Pt)
    (h : ∀ x ∈ Q, ∃ ε0 > 0, ∀ ε : ℝ, 0 < ε → ε < ε0 → ∃ i, sqd x (G ε i) < R ^ 2) :
    rho p (V : Set Pt) < R := by
  classical
  have step1 : ∀ s : Finset Pt, (∀ v ∈ s, v ∈ Q) → ∃ ε1 > 0, ∀ ε : ℝ, 0 < ε → ε < ε1 →
      ∀ v ∈ s, ∃ i, sqd v (G ε i) < R ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨1, one_pos, fun ε _ _ v hv => absurd hv (Finset.notMem_empty v)⟩
    | insert x s hxs ih =>
      intro hs
      obtain ⟨ε1, hε1, h1⟩ := ih (fun v hv => hs v (Finset.mem_insert_of_mem hv))
      obtain ⟨ε0, hε0, h0⟩ := h x (hs x (Finset.mem_insert_self x s))
      refine ⟨min ε0 ε1, lt_min hε0 hε1, fun ε hε hlt v hv => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact h0 ε hε (lt_of_lt_of_le hlt (min_le_left _ _))
      · exact h1 ε hε (lt_of_lt_of_le hlt (min_le_right _ _)) v hv
  obtain ⟨ε1, hε1, hall⟩ := step1 V hV
  have hε : ∀ v ∈ V, ∃ i, sqd v (G (ε1 / 2) i) < R ^ 2 :=
    hall (ε1 / 2) (by linarith) (by linarith)
  have step2 : ∀ s : Finset Pt, (∀ v ∈ s, ∃ i, sqd v (G (ε1 / 2) i) < R ^ 2) →
      ∃ m, 0 ≤ m ∧ m < R ^ 2 ∧ ∀ v ∈ s, ∃ i, sqd v (G (ε1 / 2) i) ≤ m := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, le_rfl, by positivity, fun v hv => absurd hv (Finset.notMem_empty v)⟩
    | insert x s hxs ih =>
      intro hs
      obtain ⟨m, hm0, hmR, hm⟩ := ih (fun v hv => hs v (Finset.mem_insert_of_mem hv))
      obtain ⟨i, hi⟩ := hs x (Finset.mem_insert_self x s)
      refine ⟨max m (sqd x (G (ε1 / 2) i)), le_max_of_le_left hm0, max_lt hmR hi,
        fun v hv => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ⟨i, le_max_right _ _⟩
      · obtain ⟨j, hj⟩ := hm v hv
        exact ⟨j, hj.trans (le_max_left _ _)⟩
  obtain ⟨m, hm0, hmR, hm⟩ := step2 V hε
  have hr : Real.sqrt m < R := (Real.sqrt_lt' hR).mpr hmR
  have hfeas : Real.sqrt m ∈ Feas p (V : Set Pt) := by
    rw [feas_eq_feasR2 (fun v hv => hV v (Finset.mem_coe.mp hv))]
    refine ⟨G (ε1 / 2), Real.sqrt_nonneg _, fun v hv => ?_⟩
    obtain ⟨i, hi⟩ := hm v (Finset.mem_coe.mp hv)
    exact ⟨i, by rw [Real.sq_sqrt hm0]; exact hi⟩
  exact lt_of_le_of_lt (csInf_le (feas_bddBelow p _) hfeas) hr

/-- **No finite certificate.**  For every member of the family and every finite `V ⊆ Q`,
`rho_8(V) < R`. -/
theorem ms_finite {a b c d R : ℝ} (h : MSFam a b c d R) (V : Finset Pt)
    (hV : ∀ v ∈ V, v ∈ Q) : rho 8 (V : Set Pt) < R :=
  rho_lt_of_pointwise V hV h.R_pos (fun ε => msC (a - ε) b (c + ε) (d - ε)) (ms_pointwise h)

/-- A rational member of the family at radius `R_hi = 0.260300105886524943670508646552`. -/
theorem ms_witness :
    MSFam (104301726073515497134030433102145614571321329/500000000000000000000000000000000000000000000)
      (155694395778645313765166016268711023205879543/1000000000000000000000000000000000000000000000)
      (179393303036420326585049225294941200436022537/1000000000000000000000000000000000000000000000)
      (24678218823076248595573624228358774155270037/100000000000000000000000000000000000000000000)
      (260300105886524943670508646552 / 1000000000000000000000000000000) := by
  unfold MSFam; norm_num

/-- **Lagrangian lower bound.**  No member of the family has radius `≤ R_lo = 0.260300105886524943670508646551`. -/
theorem ms_lower {a b c d R : ℝ} (h : MSFam a b c d R) : (260300105886524943670508646551 / 1000000000000000000000000000000) < R := by
  obtain ⟨-, -, -, -, -, -, -, -, hR1, -, I1, I2, I3, I4⟩ := h
  by_contra hcon
  push Not at hcon
  linarith [sq_nonneg (a - 142500723296152378410086548257680477/683117761616489906971634637888066660),
    sq_nonneg (b - 7205489132201064936962457218208924/46279694886675897298490121408037823),
    sq_nonneg (c + 84671222465970762902478067753488641/226270242155374820828708299411390946 * (2 * R - 1)),
    sq_nonneg (d - 205730561847511473847550093128824006/833652393320768252293396488393977339),
    mul_nonneg (sub_nonneg.2 hR1) (sub_nonneg.2 hcon)]

/-- Radii realised by the family. -/
def msRadii : Set ℝ := {R | ∃ a b c d, MSFam a b c d R}

/-- **The Melissen–Schuur radius**: least radius of the family. -/
noncomputable def R_MS : ℝ := sInf msRadii

lemma msRadii_compact : IsCompact msRadii := by
  let K : Set (ℝ × ℝ × ℝ × ℝ × ℝ) := {z | MSFam z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2}
  have hbox : IsCompact (Set.Icc (1 / 5 : ℝ) (11 / 50) ×ˢ (Set.Icc (3 / 20 : ℝ) (4 / 25) ×ˢ
      (Set.Icc (17 / 100 : ℝ) (19 / 100) ×ˢ (Set.Icc (49 / 200 : ℝ) (1 / 4) ×ˢ
        Set.Icc (13 / 50 : ℝ) (261 / 1000))))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hcl : IsClosed K := by
    simp only [K, MSFam, Set.ofPred_and]
    repeat' apply IsClosed.inter
    all_goals exact isClosed_le (by fun_prop) (by fun_prop)
  have hsub : K ⊆ Set.Icc (1 / 5 : ℝ) (11 / 50) ×ˢ (Set.Icc (3 / 20 : ℝ) (4 / 25) ×ˢ
      (Set.Icc (17 / 100 : ℝ) (19 / 100) ×ˢ (Set.Icc (49 / 200 : ℝ) (1 / 4) ×ˢ
        Set.Icc (13 / 50 : ℝ) (261 / 1000)))) := by
    rintro ⟨a, b, c, d, R⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩, ⟨h9, h10⟩⟩
  have hK : IsCompact K := hbox.of_isClosed_subset hcl hsub
  have himg : msRadii = (fun z : ℝ × ℝ × ℝ × ℝ × ℝ => z.2.2.2.2) '' K := by
    ext R
    constructor
    · rintro ⟨a, b, c, d, h⟩
      exact ⟨(a, b, c, d, R), h, rfl⟩
    · rintro ⟨⟨a, b, c, d, R'⟩, h, rfl⟩
      exact ⟨a, b, c, d, h⟩
  rw [himg]
  exact hK.image (by fun_prop)

/-- The least radius is attained by a member of the family. -/
theorem R_MS_spec : ∃ a b c d, MSFam a b c d R_MS :=
  msRadii_compact.sInf_mem ⟨_, _, _, _, _, ms_witness⟩

theorem R_MS_le_hi : R_MS ≤ (260300105886524943670508646552 / 1000000000000000000000000000000) :=
  csInf_le msRadii_compact.bddBelow ⟨_, _, _, _, ms_witness⟩

theorem lo_lt_R_MS : (260300105886524943670508646551 / 1000000000000000000000000000000) < R_MS := by
  obtain ⟨a, b, c, d, h⟩ := R_MS_spec
  exact ms_lower h

theorem R_MS_least {a b c d R : ℝ} (h : MSFam a b c d R) : R_MS ≤ R :=
  csInf_le msRadii_compact.bddBelow ⟨a, b, c, d, h⟩

/-- **Main theorem (p = 8).**
`R_lo < R_MS ≤ R_hi` (an interval of width `10⁻³⁰`), the family's optimal configuration covers the
square at radius `R_MS`, and **no finite subset of the square attains `R_MS`**. -/
theorem main :
    (260300105886524943670508646551 / 1000000000000000000000000000000) < R_MS ∧ R_MS ≤ (260300105886524943670508646552 / 1000000000000000000000000000000) ∧
      rho 8 Q ≤ R_MS ∧
      ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 8 (V : Set Pt) < R_MS := by
  obtain ⟨a, b, c, d, h⟩ := R_MS_spec
  exact ⟨lo_lt_R_MS, R_MS_le_hi, rho_le_of_cover (msC_mem h) (ms_cover h),
    fun V hV => ms_finite h V hV⟩

/-- Finite attainment forces the area optimum strictly below the Melissen–Schuur radius. -/
theorem att_lt : P8_ATT → rho 8 Q < R_MS := by
  rintro ⟨V, hV, heq⟩
  rw [← heq]
  exact main.2.2.2 V hV

/-- If the Melissen–Schuur radius is the area optimum, then finite attainment fails. -/
theorem nonatt_of_eq : rho 8 Q = R_MS → P8_NONATT := by
  intro h V hV
  rw [h]
  exact main.2.2.2 V hV

/-- More generally: if any member of the family is area-optimal, finite attainment fails. -/
theorem nonatt_of_fam (h : ∃ a b c d, MSFam a b c d (rho 8 Q)) : P8_NONATT := by
  obtain ⟨a, b, c, d, h⟩ := h
  intro V hV
  exact ms_finite h V hV

/-- Packaged headline statement. -/
theorem headline :
    ((260300105886524943670508646551 / 1000000000000000000000000000000) < R_MS ∧ R_MS ≤ (260300105886524943670508646552 / 1000000000000000000000000000000)) ∧
      rho 8 Q ≤ R_MS ∧
      (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 8 (V : Set Pt) < R_MS) ∧
      (P8_ATT → rho 8 Q < R_MS) ∧ (rho 8 Q = R_MS → P8_NONATT) :=
  ⟨⟨main.1, main.2.1⟩, main.2.2.1, main.2.2.2, att_lt, nonatt_of_eq⟩

/-! ## Fidelity link with the published radius polynomial -/

/-- The Melissen–Schuur (1996) degree-28 radius polynomial, coefficients as in the handoff
`reference/p8_radius_polynomial.json` (checked against the paper, pp. 4–5). -/
noncomputable def P28 (r : ℝ) : ℝ :=
  16 - 448 * r + 5312 * r ^ 2 - 42400 * r ^ 3 + 275368 * r ^ 4 - 1149520 * r ^ 5
    + 1983264 * r ^ 6 + 1454904 * r ^ 7 - 9608359 * r ^ 8 + 40979416 * r ^ 9
    - 156419796 * r ^ 10 - 85939696 * r ^ 11 + 1520647364 * r ^ 12 - 1614074304 * r ^ 13
    - 2118065856 * r ^ 14 + 4165942016 * r ^ 15 - 20361006976 * r ^ 16 + 48683897856 * r ^ 17
    + 60092338176 * r ^ 18 - 266335027200 * r ^ 19 + 25000870912 * r ^ 20
    + 495949447168 * r ^ 21 - 104762015744 * r ^ 22 - 583206961152 * r ^ 23
    - 187925004288 * r ^ 24 + 974294876160 * r ^ 25 - 69986156544 * r ^ 26
    - 684913065984 * r ^ 27 + 309841625088 * r ^ 28

/-- The published polynomial has a root in the same width-`10⁻³⁰` interval as `R_MS`. -/
theorem P28_root : ∃ r : ℝ, (260300105886524943670508646551 / 1000000000000000000000000000000 : ℝ) < r ∧ r < 260300105886524943670508646552 / 1000000000000000000000000000000 ∧ P28 r = 0 := by
  have hc : ContinuousOn P28 (Set.Icc (260300105886524943670508646551 / 1000000000000000000000000000000 : ℝ) (260300105886524943670508646552 / 1000000000000000000000000000000)) := by
    unfold P28; fun_prop
  have h1 : 0 < P28 (260300105886524943670508646551 / 1000000000000000000000000000000) := by unfold P28; norm_num
  have h2 : P28 (260300105886524943670508646552 / 1000000000000000000000000000000) < 0 := by unfold P28; norm_num
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := intermediate_value_Icc' (by norm_num) hc ⟨h2.le, h1.le⟩
  refine ⟨r, lt_of_le_of_ne hr1 ?_, lt_of_le_of_ne hr2 ?_, hr⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- **Fidelity.**  `R_MS` is within `10⁻³⁰` of a root of the published degree-28 polynomial. -/
theorem fidelity : ∃ r : ℝ, P28 r = 0 ∧ |R_MS - r| < 1 / 1000000000000000000000000000000 := by
  obtain ⟨r, hr1, hr2, hr⟩ := P28_root
  have h1 := lo_lt_R_MS
  have h2 := R_MS_le_hi
  refine ⟨r, hr, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩

end P8F

/-! # S04: robust (unsymmetric) non-rigidity near the Melissen–Schuur configuration

Generic part (ported from the audited p = 6 development `P6Robust.lean`, adapted to eight
facilities, fourteen contact types and the `PC` definitions): exact rational interval
primitives, a quadtree certificate checker with a soundness theorem, the local-maximum
escape lemma and the second-order improvement lemma.

Instance: rational boxes of half-width `1/400` around the eight Melissen–Schuur centers.
EVERY configuration `F` in these boxes (no symmetry, optimality or contact-structure
assumption) that covers `Q` at some radius `R ≤ 0.2604` satisfies `ρ₈(V) < R` for every
finite `V ⊆ Q`.  Consequently, if some optimal covering of `Q` lies, up to a symmetry of the
square and a relabeling, in these boxes, then P8-NONATT holds.

The quadtree was produced by an untrusted generator (`discovery/robustgen.py`) and is
checked here by kernel evaluation (`decide +kernel`). -/

namespace P8R

open PC P8F Filter Topology

/-- A closed axis-parallel rectangle with rational corners. -/
structure Rect where
  x0 : ℚ
  x1 : ℚ
  y0 : ℚ
  y1 : ℚ

def inRect (r : Rect) (x : Pt) : Prop :=
  (r.x0 : ℝ) ≤ x.1 ∧ x.1 ≤ (r.x1 : ℝ) ∧ (r.y0 : ℝ) ≤ x.2 ∧ x.2 ≤ (r.y1 : ℝ)

/-- Upper bound for |x - f| when x ∈ [a0,a1], f ∈ [b0,b1]. -/
def maxAbs (a0 a1 b0 b1 : ℚ) : ℚ := max (a1 - b0) (b1 - a0)

/-- Lower bound for |x - f| when x ∈ [a0,a1], f ∈ [b0,b1]. -/
def minGap (a0 a1 b0 b1 : ℚ) : ℚ := max 0 (max (a0 - b1) (b0 - a1))

/-- Lower bound for w*(x - f) when x ∈ [a0,a1], f ∈ [b0,b1]. -/
def minLin (w a0 a1 b0 b1 : ℚ) : ℚ := min (w * (a0 - b1)) (w * (a1 - b0))

def maxSq (r b : Rect) : ℚ :=
  maxAbs r.x0 r.x1 b.x0 b.x1 ^ 2 + maxAbs r.y0 r.y1 b.y0 b.y1 ^ 2

def minSq (r b : Rect) : ℚ :=
  minGap r.x0 r.x1 b.x0 b.x1 ^ 2 + minGap r.y0 r.y1 b.y0 b.y1 ^ 2

def minDot (w : ℚ × ℚ) (r b : Rect) : ℚ :=
  minLin w.1 r.x0 r.x1 b.x0 b.x1 + minLin w.2 r.y0 r.y1 b.y0 b.y1

theorem maxAbs_sound (a0 a1 b0 b1 : ℚ) (x f : ℝ)
    (hx0 : (a0 : ℝ) ≤ x) (hx1 : x ≤ (a1 : ℝ))
    (hf0 : (b0 : ℝ) ≤ f) (hf1 : f ≤ (b1 : ℝ)) :
    (x - f) ^ 2 ≤ ((maxAbs a0 a1 b0 b1 : ℚ) : ℝ) ^ 2 := by
  unfold maxAbs
  push_cast
  set m := max ((a1 : ℝ) - b0) ((b1 : ℝ) - a0) with hm
  have h1 : x - f ≤ m := le_trans (by linarith) (le_max_left _ _)
  have h2 : f - x ≤ m := le_trans (by linarith) (le_max_right _ _)
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ m + (x - f) by linarith)]

theorem minGap_sound (a0 a1 b0 b1 : ℚ) (x f : ℝ)
    (hx0 : (a0 : ℝ) ≤ x) (hx1 : x ≤ (a1 : ℝ))
    (hf0 : (b0 : ℝ) ≤ f) (hf1 : f ≤ (b1 : ℝ)) :
    ((minGap a0 a1 b0 b1 : ℚ) : ℝ) ^ 2 ≤ (x - f) ^ 2 := by
  unfold minGap
  push_cast
  set g := max (0 : ℝ) (max ((a0 : ℝ) - b1) ((b0 : ℝ) - a1)) with hg
  have hg0 : 0 ≤ g := le_max_left _ _
  have hgle : g ≤ |x - f| := by
    apply max_le (abs_nonneg _)
    apply max_le
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (show (b0 : ℝ) - a1 ≤ -(x - f) by linarith) (neg_le_abs _)
  have h := pow_le_pow_left₀ hg0 hgle 2
  rwa [sq_abs] at h

theorem minLin_sound (w a0 a1 b0 b1 : ℚ) (x f : ℝ)
    (hx0 : (a0 : ℝ) ≤ x) (hx1 : x ≤ (a1 : ℝ))
    (hf0 : (b0 : ℝ) ≤ f) (hf1 : f ≤ (b1 : ℝ)) :
    ((minLin w a0 a1 b0 b1 : ℚ) : ℝ) ≤ (w : ℝ) * (x - f) := by
  unfold minLin
  push_cast
  rcases le_total 0 (w : ℝ) with hw | hw
  · exact le_trans (min_le_left _ _)
      (mul_le_mul_of_nonneg_left (by linarith) hw)
  · exact le_trans (min_le_right _ _)
      (mul_le_mul_of_nonpos_left (by linarith) hw)

theorem maxSq_sound (r b : Rect) (x f : Pt)
    (hx : inRect r x) (hf : inRect b f) :
    sqd x f ≤ ((maxSq r b : ℚ) : ℝ) := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hx
  obtain ⟨hf0, hf1, hg0, hg1⟩ := hf
  have h1 := maxAbs_sound r.x0 r.x1 b.x0 b.x1 x.1 f.1 hx0 hx1 hf0 hf1
  have h2 := maxAbs_sound r.y0 r.y1 b.y0 b.y1 x.2 f.2 hy0 hy1 hg0 hg1
  unfold sqd maxSq
  push_cast
  linarith

theorem minSq_sound (r b : Rect) (x f : Pt)
    (hx : inRect r x) (hf : inRect b f) :
    ((minSq r b : ℚ) : ℝ) ≤ sqd x f := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hx
  obtain ⟨hf0, hf1, hg0, hg1⟩ := hf
  have h1 := minGap_sound r.x0 r.x1 b.x0 b.x1 x.1 f.1 hx0 hx1 hf0 hf1
  have h2 := minGap_sound r.y0 r.y1 b.y0 b.y1 x.2 f.2 hy0 hy1 hg0 hg1
  unfold sqd minSq
  push_cast
  linarith

theorem minDot_sound (w : ℚ × ℚ) (r b : Rect) (x f : Pt)
    (hx : inRect r x) (hf : inRect b f) :
    ((minDot w r b : ℚ) : ℝ) ≤
      (w.1 : ℝ) * (x.1 - f.1) + (w.2 : ℝ) * (x.2 - f.2) := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hx
  obtain ⟨hf0, hf1, hg0, hg1⟩ := hf
  have h1 := minLin_sound w.1 r.x0 r.x1 b.x0 b.x1 x.1 f.1 hx0 hx1 hf0 hf1
  have h2 := minLin_sound w.2 r.y0 r.y1 b.y0 b.y1 x.2 f.2 hy0 hy1 hg0 hg1
  unfold minDot
  push_cast
  linarith

/-! ## Quadtree certificates -/

/-- Certificate data: rational boxes for the eight facilities, the owner facility and
active set for each of fourteen contact types, an escape direction `wv k` for each contact
type, the improving direction `dv i` for each facility, and three rational thresholds. -/
structure CertData where
  box : Fin 8 → Rect
  owner : Fin 14 → Fin 8
  act : Fin 14 → List (Fin 8)
  wv : Fin 14 → ℚ × ℚ
  dv : Fin 8 → ℚ × ℚ
  r2lo : ℚ
  rhi2 : ℚ
  kappa : ℚ

/-- Per-facility test at a contact leaf. -/
def jOK (D : CertData) (r : Rect) (k : Fin 14) (j : Fin 8) : Bool :=
  if j = D.owner k then decide (D.kappa ≤ minDot (D.dv j) r (D.box j))
  else if j ∈ D.act k then decide (0 < minDot (D.wv k) r (D.box j))
  else decide (D.rhi2 < minSq r (D.box j))

/-- The escape direction keeps points of the cell inside the square for small positive
steps. -/
def inwardOK (w : ℚ × ℚ) (r : Rect) : Bool :=
  (decide (0 ≤ w.1) || decide (0 < r.x0)) &&
  (decide (w.1 ≤ 0) || decide (r.x1 < 1)) &&
  (decide (0 ≤ w.2) || decide (0 < r.y0)) &&
  (decide (w.2 ≤ 0) || decide (r.y1 < 1))

def contactOK (D : CertData) (r : Rect) (k : Fin 14) : Bool :=
  inwardOK (D.wv k) r && (List.finRange 8).all (jOK D r k)

def strictOK (D : CertData) (r : Rect) (i : Fin 8) : Bool :=
  decide (maxSq r (D.box i) < D.r2lo)

inductive QT where
  | S : Fin 8 → QT
  | C : Fin 14 → QT
  | N : QT → QT → QT → QT → QT

def Rect.q00 (r : Rect) : Rect := ⟨r.x0, (r.x0 + r.x1) / 2, r.y0, (r.y0 + r.y1) / 2⟩
def Rect.q10 (r : Rect) : Rect := ⟨(r.x0 + r.x1) / 2, r.x1, r.y0, (r.y0 + r.y1) / 2⟩
def Rect.q01 (r : Rect) : Rect := ⟨r.x0, (r.x0 + r.x1) / 2, (r.y0 + r.y1) / 2, r.y1⟩
def Rect.q11 (r : Rect) : Rect := ⟨(r.x0 + r.x1) / 2, r.x1, (r.y0 + r.y1) / 2, r.y1⟩

def check (D : CertData) : QT → Rect → Bool
  | .S i, r => strictOK D r i
  | .C k, r => contactOK D r k
  | .N a b c d, r =>
      check D a r.q00 && check D b r.q10 && check D c r.q01 && check D d r.q11

theorem inRect_children (r : Rect) (x : Pt) (hx : inRect r x) :
    inRect r.q00 x ∨ inRect r.q10 x ∨ inRect r.q01 x ∨ inRect r.q11 x := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  simp only [inRect, Rect.q00, Rect.q10, Rect.q01, Rect.q11]
  push_cast
  rcases le_total x.1 (((r.x0 : ℝ) + r.x1) / 2) with hx | hx <;>
    rcases le_total x.2 (((r.y0 : ℝ) + r.y1) / 2) with hy | hy
  · exact Or.inl ⟨h0, hx, h2, hy⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h0, hx, hy, h3⟩))
  · exact Or.inr (Or.inl ⟨hx, h1, h2, hy⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hx, h1, hy, h3⟩))

/-- Soundness of the quadtree: every point of the root rectangle lies in a leaf whose test
succeeded. -/
theorem check_sound (D : CertData) (t : QT) :
    ∀ r : Rect, check D t r = true → ∀ x : Pt, inRect r x →
      (∃ i r', inRect r' x ∧ strictOK D r' i = true) ∨
      (∃ k r', inRect r' x ∧ contactOK D r' k = true) := by
  induction t with
  | S i =>
      intro r h x hx
      exact Or.inl ⟨i, r, hx, h⟩
  | C k =>
      intro r h x hx
      exact Or.inr ⟨k, r, hx, h⟩
  | N a b c d iha ihb ihc ihd =>
      intro r h x hx
      simp only [check, Bool.and_eq_true] at h
      obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h
      rcases inRect_children r x hx with h1 | h1 | h1 | h1
      · exact iha _ ha x h1
      · exact ihb _ hb x h1
      · exact ihc _ hc x h1
      · exact ihd _ hd x h1

def BoxesHold (D : CertData) (F : Fin 8 → Pt) : Prop :=
  ∀ i : Fin 8, inRect (D.box i) (F i)

theorem strict_leaf_real (D : CertData) (F : Fin 8 → Pt)
    (hF : BoxesHold D F) (r : Rect) (i : Fin 8)
    (h : strictOK D r i = true) (x : Pt) (hx : inRect r x) :
    sqd x (F i) < (D.r2lo : ℝ) := by
  have h1 := maxSq_sound r (D.box i) x (F i) hx (hF i)
  have h2 : maxSq r (D.box i) < D.r2lo := by
    simpa [strictOK] using h
  have h3 : ((maxSq r (D.box i) : ℚ) : ℝ) < (D.r2lo : ℝ) := by
    exact_mod_cast h2
  linarith

/-- Real-valued consequences of a successful contact leaf. -/
theorem contact_leaf_real (D : CertData) (F : Fin 8 → Pt)
    (hF : BoxesHold D F) (r : Rect) (k : Fin 14)
    (h : contactOK D r k = true) (x : Pt) (hx : inRect r x) :
    inwardOK (D.wv k) r = true ∧
    ((D.kappa : ℝ) ≤
      ((D.dv (D.owner k)).1 : ℝ) * (x.1 - (F (D.owner k)).1) +
      ((D.dv (D.owner k)).2 : ℝ) * (x.2 - (F (D.owner k)).2)) ∧
    (∀ j : Fin 8, j ≠ D.owner k → j ∈ D.act k →
      0 < ((D.wv k).1 : ℝ) * (x.1 - (F j).1) +
          ((D.wv k).2 : ℝ) * (x.2 - (F j).2)) ∧
    (∀ j : Fin 8, j ≠ D.owner k → j ∉ D.act k →
      (D.rhi2 : ℝ) < sqd x (F j)) := by
  simp only [contactOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hin, hall⟩ := h
  refine ⟨hin, ?_, ?_, ?_⟩
  · have hj := hall (D.owner k) (List.mem_finRange _)
    simp [jOK] at hj
    have hc : ((D.kappa : ℚ) : ℝ) ≤ ((minDot (D.dv (D.owner k)) r
        (D.box (D.owner k)) : ℚ) : ℝ) := by exact_mod_cast hj
    exact le_trans hc (minDot_sound _ _ _ x _ hx (hF _))
  · intro j hjne hjact
    have hj := hall j (List.mem_finRange _)
    simp [jOK, hjne, hjact] at hj
    have hc : ((0 : ℚ) : ℝ) < ((minDot (D.wv k) r (D.box j) : ℚ) : ℝ) := by
      exact_mod_cast hj
    have := minDot_sound (D.wv k) r (D.box j) x (F j) hx (hF j)
    push_cast at hc
    linarith
  · intro j hjne hjact
    have hj := hall j (List.mem_finRange _)
    simp [jOK, hjne, hjact] at hj
    have hc : ((D.rhi2 : ℚ) : ℝ) < ((minSq r (D.box j) : ℚ) : ℝ) := by
      exact_mod_cast hj
    have := minSq_sound r (D.box j) x (F j) hx (hF j)
    linarith

/-! ## Escape (local maximum) and improvement lemmas -/

/-- One coordinate stays in [0,1] for small positive steps. -/
theorem coord_eventually (z w : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hneg : w < 0 → 0 < z) (hpos : 0 < w → z < 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ z + s * w ∧ z + s * w ≤ 1 := by
  have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s :=
    eventually_nhdsWithin_of_forall (fun s hs => hs)
  have hcont : Tendsto (fun s : ℝ => z + s * w) (𝓝[>] 0) (𝓝 z) := by
    have h0 : Tendsto (fun s : ℝ => z + s * w) (𝓝 0) (𝓝 (z + 0 * w)) :=
      tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    simpa using h0.mono_left nhdsWithin_le_nhds
  rcases lt_trichotomy w 0 with hw | hw | hw
  · have h1 := hcont.eventually_const_lt (hneg hw)
    filter_upwards [h1, hs] with s hs1 hs2
    exact ⟨hs1.le, by nlinarith⟩
  · subst hw
    filter_upwards with s
    simp only [mul_zero, add_zero]
    exact ⟨hz0, hz1⟩
  · have h1 := hcont.eventually_lt_const (hpos hw)
    filter_upwards [h1, hs] with s hs1 hs2
    exact ⟨by nlinarith, hs1.le⟩

/-- A point at which every facility is either strictly farther than `R` or recedes along
a feasible direction `w` cannot be critical for a covering of `Q` at radius `R`: moving
along `w` would produce an uncovered point of the square. -/
theorem escape_contradiction (F : Fin 8 → Pt) (R : ℝ)
    (hcover : ∀ y ∈ Q, ∃ i : Fin 8, sqd y (F i) ≤ R ^ 2)
    (x : Pt) (hcrit : ∀ i : Fin 8, R ^ 2 ≤ sqd x (F i)) (w : Pt)
    (hin : ∀ᶠ s in 𝓝[>] (0 : ℝ), ((x.1 + s * w.1, x.2 + s * w.2) : Pt) ∈ Q)
    (hj : ∀ j : Fin 8, R ^ 2 < sqd x (F j) ∨
      0 < w.1 * (x.1 - (F j).1) + w.2 * (x.2 - (F j).2)) : False := by
  have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s :=
    eventually_nhdsWithin_of_forall (fun s hs => hs)
  have hid : ∀ (s : ℝ) (j : Fin 8),
      sqd (x.1 + s * w.1, x.2 + s * w.2) (F j) =
        sqd x (F j) + 2 * s * (w.1 * (x.1 - (F j).1) + w.2 * (x.2 - (F j).2)) +
          s ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by
    intro s j
    unfold sqd
    ring
  have hall : ∀ j : Fin 8, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      R ^ 2 < sqd (x.1 + s * w.1, x.2 + s * w.2) (F j) := by
    intro j
    rcases hj j with hfar | hesc
    · set p := w.1 * (x.1 - (F j).1) + w.2 * (x.2 - (F j).2) with hp
      have hm : 0 < sqd x (F j) - R ^ 2 := by linarith
      have ht : Tendsto (fun s : ℝ => 2 * s * |p|) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun s : ℝ => 2 * s * |p|) (𝓝 0) (𝓝 (2 * 0 * |p|)) :=
          (tendsto_const_nhds.mul tendsto_id).mul tendsto_const_nhds
        simpa using h0.mono_left nhdsWithin_le_nhds
      have hev := ht.eventually_lt_const hm
      filter_upwards [hev, hs] with s hs1 hs2
      rw [hid s j]
      have hpa : -|p| ≤ p := neg_abs_le p
      have h2 : 2 * s * (-|p|) ≤ 2 * s * p :=
        mul_le_mul_of_nonneg_left hpa (by linarith)
      have h3 : 0 ≤ s ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by positivity
      nlinarith
    · filter_upwards [hs] with s hs1
      rw [hid s j]
      have h2 : 0 < 2 * s * (w.1 * (x.1 - (F j).1) + w.2 * (x.2 - (F j).2)) := by
        positivity
      have h3 : 0 ≤ s ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by positivity
      have h4 := hcrit j
      linarith
  have hev := (eventually_all.2 hall).and hin
  obtain ⟨s, hs1, hs2⟩ := hev.exists
  obtain ⟨i, hi⟩ := hcover _ hs2
  have := hs1 i
  linarith

/-- Second-order expansion along a straight center motion. -/
theorem move_improves (x f : Pt) (d1 d2 R t κ : ℝ)
    (hf : sqd x f ≤ R ^ 2)
    (hκ : κ ≤ d1 * (x.1 - f.1) + d2 * (x.2 - f.2))
    (ht : 0 < t)
    (hsmall : t * (d1 ^ 2 + d2 ^ 2) < 2 * κ) :
    sqd x (f.1 + t * d1, f.2 + t * d2) < R ^ 2 := by
  have hid : sqd x (f.1 + t * d1, f.2 + t * d2) =
      sqd x f - 2 * t * (d1 * (x.1 - f.1) + d2 * (x.2 - f.2)) +
        t * (t * (d1 ^ 2 + d2 ^ 2)) := by
    unfold sqd
    ring
  rw [hid]
  have h1 : 2 * t * κ ≤ 2 * t * (d1 * (x.1 - f.1) + d2 * (x.2 - f.2)) :=
    mul_le_mul_of_nonneg_left hκ (by linarith)
  have h2 : t * (t * (d1 ^ 2 + d2 ^ 2)) < t * (2 * κ) :=
    mul_lt_mul_of_pos_left hsmall ht
  nlinarith

/-- A strict covering persists under small straight center motions. -/
theorem strict_persists (x f : Pt) (d1 d2 R : ℝ) (hf : sqd x f < R ^ 2) :
    ∃ ε0 > 0, ∀ ε : ℝ, 0 < ε → ε < ε0 → sqd x (f.1 + ε * d1, f.2 + ε * d2) < R ^ 2 := by
  have hcont : Continuous fun ε : ℝ => sqd x (f.1 + ε * d1, f.2 + ε * d2) := by
    simp only [sqd]
    fun_prop
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), sqd x (f.1 + ε * d1, f.2 + ε * d2) < R ^ 2 := by
    have h0 : sqd x (f.1 + 0 * d1, f.2 + 0 * d2) < R ^ 2 := by simpa using hf
    exact hcont.continuousAt.eventually_lt continuousAt_const h0
  obtain ⟨ε0, hε0, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε0, hε0, fun ε hε hεlt => hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hε]
  exact hεlt

/-! ## The generic robust theorem -/

/-- Boolean side conditions on the certificate data. -/
def dataOK (D : CertData) : Bool :=
  decide (0 < D.kappa) && decide (0 < D.r2lo) &&
  (List.finRange 8).all (fun i =>
    decide (-2 ≤ (D.dv i).1) && decide ((D.dv i).1 ≤ 2) &&
    decide (-2 ≤ (D.dv i).2) && decide ((D.dv i).2 ≤ 2))

theorem dataOK_spec (D : CertData) (h : dataOK D = true) :
    (0 : ℝ) < (D.kappa : ℝ) ∧ (0 : ℝ) < (D.r2lo : ℝ) ∧
    ∀ i : Fin 8,
      (-2 : ℝ) ≤ ((D.dv i).1 : ℝ) ∧ ((D.dv i).1 : ℝ) ≤ 2 ∧
      (-2 : ℝ) ≤ ((D.dv i).2 : ℝ) ∧ ((D.dv i).2 : ℝ) ≤ 2 := by
  simp only [dataOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hk, hr⟩, hall⟩ := h
  refine ⟨by exact_mod_cast hk, by exact_mod_cast hr, ?_⟩
  intro i
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hall i (List.mem_finRange i)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [exact_mod_cast h1; exact_mod_cast h2;
    exact_mod_cast h3; exact_mod_cast h4]

/-- A successful `inwardOK` test keeps cell points of the square inside the square for
small positive steps along the escape direction. -/
theorem inward_eventually (w : ℚ × ℚ) (r : Rect) (h : inwardOK w r = true)
    (x : Pt) (hx : inRect r x) (hQ : x ∈ Q) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ((x.1 + s * (w.1 : ℝ), x.2 + s * (w.2 : ℝ)) : Pt) ∈ Q := by
  simp only [inwardOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hx
  obtain ⟨q0, q1, q2, q3⟩ := hQ
  have e1 := coord_eventually x.1 (w.1 : ℝ) q0 q1
    (fun hw => by
      rcases h1 with h | h
      · exact absurd (show (0 : ℝ) ≤ w.1 by exact_mod_cast h) (not_le.mpr hw)
      · have : (0 : ℝ) < r.x0 := by exact_mod_cast h
        linarith)
    (fun hw => by
      rcases h2 with h | h
      · exact absurd (show (w.1 : ℝ) ≤ 0 by exact_mod_cast h) (not_le.mpr hw)
      · have : (r.x1 : ℝ) < 1 := by exact_mod_cast h
        linarith)
  have e2 := coord_eventually x.2 (w.2 : ℝ) q2 q3
    (fun hw => by
      rcases h3 with h | h
      · exact absurd (show (0 : ℝ) ≤ w.2 by exact_mod_cast h) (not_le.mpr hw)
      · have : (0 : ℝ) < r.y0 := by exact_mod_cast h
        linarith)
    (fun hw => by
      rcases h4 with h | h
      · exact absurd (show (w.2 : ℝ) ≤ 0 by exact_mod_cast h) (not_le.mpr hw)
      · have : (r.y1 : ℝ) < 1 := by exact_mod_cast h
        linarith)
  filter_upwards [e1, e2] with s hs1 hs2
  exact ⟨hs1.1, hs1.2, hs2.1, hs2.2⟩

/-- The root rectangle of every certificate is the closed unit square. -/
def unitRect : Rect := ⟨0, 1, 0, 1⟩

theorem mem_Q_inRect (x : Pt) (hx : x ∈ Q) : inRect unitRect x := by
  obtain ⟨a, b, c, d⟩ := hx
  simp only [inRect, unitRect]
  push_cast
  exact ⟨a, b, c, d⟩

/-- The moved configuration: every facility moves along its improving direction. -/
def moved (D : CertData) (F : Fin 8 → Pt) (ε : ℝ) : Fin 8 → Pt :=
  fun i => ((F i).1 + ε * ((D.dv i).1 : ℝ), (F i).2 + ε * ((D.dv i).2 : ℝ))

/-- ROBUST POINTWISE IMPROVEMENT.  If the certificate data pass `dataOK` and the quadtree
passes `check` on the unit square, then for EVERY configuration `F` in the facility boxes
covering `Q` at a radius `R` with `r2lo ≤ R² ≤ rhi2`, every point of `Q` is strictly covered
by the moved configuration `moved D F ε` for all sufficiently small `ε > 0`. -/
theorem robust_pointwise (D : CertData) (hD : dataOK D = true) (T : QT)
    (hT : check D T unitRect = true)
    (F : Fin 8 → Pt) (hF : BoxesHold D F) (R : ℝ)
    (hlo : (D.r2lo : ℝ) ≤ R ^ 2) (hhi : R ^ 2 ≤ (D.rhi2 : ℝ))
    (hcover : ∀ y ∈ Q, ∃ i : Fin 8, sqd y (F i) ≤ R ^ 2) :
    ∀ x ∈ Q, ∃ ε0 > 0, ∀ ε : ℝ, 0 < ε → ε < ε0 → ∃ i, sqd x (moved D F ε i) < R ^ 2 := by
  obtain ⟨hκ, -, hdb⟩ := dataOK_spec D hD
  intro x hxQ
  by_cases hstr : ∃ i : Fin 8, sqd x (F i) < R ^ 2
  · obtain ⟨i, hi⟩ := hstr
    obtain ⟨ε0, hε0, h⟩ := strict_persists x (F i) ((D.dv i).1 : ℝ) ((D.dv i).2 : ℝ) R hi
    exact ⟨ε0, hε0, fun ε hε hεlt => ⟨i, h ε hε hεlt⟩⟩
  push Not at hstr
  have hcrit : ∀ i : Fin 8, R ^ 2 ≤ sqd x (F i) := hstr
  rcases check_sound D T unitRect hT x (mem_Q_inRect x hxQ) with
    ⟨i, r', hxr, hs⟩ | ⟨k, r', hxr, hc⟩
  · exfalso
    have h1 := strict_leaf_real D F hF r' i hs x hxr
    have h2 := hcrit i
    linarith
  · obtain ⟨hin, hown, hesc, hfar⟩ := contact_leaf_real D F hF r' k hc x hxr
    have hσ : sqd x (F (D.owner k)) ≤ R ^ 2 := by
      by_contra hnot
      push Not at hnot
      apply escape_contradiction F R hcover x hcrit
        (((D.wv k).1 : ℝ), ((D.wv k).2 : ℝ))
      · exact inward_eventually (D.wv k) r' hin x hxr hxQ
      · intro j
        by_cases hj : j = D.owner k
        · left
          rw [hj]
          exact hnot
        · by_cases hja : j ∈ D.act k
          · right
            exact hesc j hj hja
          · left
            have := hfar j hj hja
            linarith
    set κ : ℝ := (D.kappa : ℝ) with hκdef
    obtain ⟨d1, d2, d3, d4⟩ := hdb (D.owner k)
    have hsq : ((D.dv (D.owner k)).1 : ℝ) ^ 2 + ((D.dv (D.owner k)).2 : ℝ) ^ 2 ≤ 8 := by
      nlinarith
    refine ⟨κ / 8, by positivity, fun ε hε hεlt => ⟨D.owner k, ?_⟩⟩
    have hsmall : ε * (((D.dv (D.owner k)).1 : ℝ) ^ 2 +
        ((D.dv (D.owner k)).2 : ℝ) ^ 2) < 2 * κ := by
      have : ε * (((D.dv (D.owner k)).1 : ℝ) ^ 2 +
          ((D.dv (D.owner k)).2 : ℝ) ^ 2) ≤ ε * 8 :=
        mul_le_mul_of_nonneg_left hsq hε.le
      linarith
    exact move_improves x (F (D.owner k)) _ _ R ε κ hσ hown hε hsmall

/-- ROBUST FINITE NON-ATTAINMENT (generic form). -/
theorem robust_finite (D : CertData) (hD : dataOK D = true) (T : QT)
    (hT : check D T unitRect = true)
    (F : Fin 8 → Pt) (hF : BoxesHold D F) (R : ℝ)
    (hlo : (D.r2lo : ℝ) ≤ R ^ 2) (hhi : R ^ 2 ≤ (D.rhi2 : ℝ))
    (hcov : Cover Q F R) :
    ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 8 (V : Set Pt) < R := by
  intro V hV
  obtain ⟨-, hr, -⟩ := dataOK_spec D hD
  have hR2 : 0 < R ^ 2 := lt_of_lt_of_le hr hlo
  have hR : 0 < R := by
    rcases hcov.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hR2
      norm_num at hR2
  exact rho_lt_of_pointwise V hV hR (moved D F)
    (robust_pointwise D hD T hT F hF R hlo hhi hcov.2)

/-- A point that every facility box keeps at squared distance at least `r2lo` forces the
radius of any covering by a boxed configuration up to `r2lo`. -/
theorem point_forces_lo (D : CertData) (F : Fin 8 → Pt) (hF : BoxesHold D F)
    (p : ℚ × ℚ) (hp : (((p.1 : ℝ), (p.2 : ℝ)) : Pt) ∈ Q)
    (hmin : (List.finRange 8).all
      (fun i => decide (D.r2lo ≤ minSq ⟨p.1, p.1, p.2, p.2⟩ (D.box i))) = true)
    (R : ℝ) (hcover : ∀ y ∈ Q, ∃ i : Fin 8, sqd y (F i) ≤ R ^ 2) :
    (D.r2lo : ℝ) ≤ R ^ 2 := by
  obtain ⟨i, hi⟩ := hcover _ hp
  simp only [List.all_eq_true, decide_eq_true_eq] at hmin
  have h1 := hmin i (List.mem_finRange i)
  have h2 : ((D.r2lo : ℚ) : ℝ) ≤ ((minSq ⟨p.1, p.1, p.2, p.2⟩ (D.box i) : ℚ) : ℝ) := by
    exact_mod_cast h1
  have hpr : inRect ⟨p.1, p.1, p.2, p.2⟩ ((p.1 : ℝ), (p.2 : ℝ)) := by
    simp only [inRect]
    exact ⟨le_refl _, le_refl _, le_refl _, le_refl _⟩
  have h3 := minSq_sound _ (D.box i) _ (F i) hpr (hF i)
  linarith

/-! ## The Melissen–Schuur instance

Center order as in `P8F.msC`: 0 = (a,b), 1 = (1-a,b), 2 = (a,1-b), 3 = (1-a,1-b),
4 = (c,1/2), 5 = (1-c,1/2), 6 = (1/2,d), 7 = (1/2,1-d), with a, b, c, d the
Melissen–Schuur parameters rounded to six decimals (a = 0.208603, b = 0.155694,
c = 0.179393, d = 0.246782; the 80-digit values are in `discovery/optimum_hp.json`).
Boxes have half-width 1/400 in each coordinate.

Contact types: corners 0–3; left/right side points (0,2b),(1,2b),(0,1-2b),(1,1-2b) = 4–7;
bottom/top points (2a,0),(1-2a,0),(2a,1),(1-2a,1) = 8–11; middle triple points
(c+R,1/2), (1-c-R,1/2) = 12, 13. -/

def msCenter : Fin 8 → ℚ × ℚ :=
  ![((208603 / 1000000 : ℚ), (155694 / 1000000 : ℚ)),
    ((791397 / 1000000 : ℚ), (155694 / 1000000 : ℚ)),
    ((208603 / 1000000 : ℚ), (844306 / 1000000 : ℚ)),
    ((791397 / 1000000 : ℚ), (844306 / 1000000 : ℚ)),
    ((179393 / 1000000 : ℚ), (1 / 2 : ℚ)),
    ((820607 / 1000000 : ℚ), (1 / 2 : ℚ)),
    ((1 / 2 : ℚ), (246782 / 1000000 : ℚ)),
    ((1 / 2 : ℚ), (753218 / 1000000 : ℚ))]

def boxHalf : ℚ := 1 / 400

def msBox (i : Fin 8) : Rect :=
  ⟨(msCenter i).1 - boxHalf, (msCenter i).1 + boxHalf,
   (msCenter i).2 - boxHalf, (msCenter i).2 + boxHalf⟩

/-- Owner facility of each contact type. -/
def msOwner : Fin 14 → Fin 8 := ![0, 1, 2, 3, 0, 1, 2, 3, 6, 6, 7, 7, 4, 5]

/-- Active facility sets of the fourteen contact types. -/
def msAct : Fin 14 → List (Fin 8) :=
  ![[0], [1], [2], [3], [0, 4], [1, 5], [2, 4], [3, 5], [0, 6], [1, 6], [2, 7], [3, 7],
    [4, 6, 7], [5, 6, 7]]

/-- Escape directions used in the local-maximum argument. -/
def msW : Fin 14 → ℚ × ℚ :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, -1), (0, -1), (0, 1), (0, 1),
    (1, 0), (-1, 0), (1, 0), (-1, 0), (-1, 0), (1, 0)]

/-- Improving facility directions: corner disks move horizontally outward, side disks move
inward, bottom/top disks move toward their sides. -/
def msD : Fin 8 → ℚ × ℚ :=
  ![(-1, 0), (1, 0), (-1, 0), (1, 0), (1, 0), (-1, 0), (0, -1), (0, 1)]

/-- 0.2568 -/
def Rlo : ℚ := 321 / 1250
/-- 0.2604 -/
def Rhi : ℚ := 651 / 2500

def msData : CertData where
  box := msBox
  owner := msOwner
  act := msAct
  wv := msW
  dv := msD
  r2lo := Rlo ^ 2
  rhi2 := Rhi ^ 2
  kappa := 1 / 20

/-- Robust quadtree: strict leaves and contact leaves (112 leaves). -/
def msTree : QT :=
  (.N (.N (.N (.C 0) (.S 0) (.S 0) (.S 0)) (.N (.S 0) (.C 8) (.S 0) (.S 6)) (.N (.C 4) (.S 0) (.S
  4) (.S 4)) (.N (.N (.S 0) (.S 0) (.S 0) (.S 6)) (.S 6) (.S 4) (.N (.S 6) (.S 6) (.C 12) (.N (.S
  6) (.S 6) (.C 12) (.N (.S 6) (.S 6) (.C 12) (.S 6)))))) (.N (.N (.C 9) (.S 1) (.S 6) (.S 1)) (.N
  (.S 1) (.C 1) (.S 1) (.S 1)) (.N (.S 6) (.N (.S 1) (.S 1) (.S 6) (.S 1)) (.N (.S 6) (.S 6) (.N
  (.S 6) (.S 6) (.N (.S 6) (.S 6) (.S 6) (.C 13)) (.C 13)) (.C 13)) (.S 5)) (.N (.S 1) (.C 5) (.S
  5) (.S 5))) (.N (.N (.S 4) (.S 4) (.C 6) (.S 2)) (.N (.S 4) (.N (.C 12) (.N (.C 12) (.N (.C 12)
  (.S 7) (.S 7) (.S 7)) (.S 7) (.S 7)) (.S 7) (.S 7)) (.N (.S 2) (.S 7) (.S 2) (.S 2)) (.S 7)) (.N
  (.S 2) (.S 2) (.C 2) (.S 2)) (.N (.S 2) (.S 7) (.S 2) (.C 10))) (.N (.N (.N (.N (.N (.S 7) (.C
  13) (.S 7) (.S 7)) (.C 13) (.S 7) (.S 7)) (.C 13) (.S 7) (.S 7)) (.S 5) (.S 7) (.N (.S 7) (.S 3)
  (.S 3) (.S 3))) (.N (.S 5) (.S 5) (.S 3) (.C 7)) (.N (.S 7) (.S 3) (.C 11) (.S 3)) (.N (.S 3)
  (.S 3) (.S 3) (.C 3))))

theorem msData_ok : dataOK msData = true := by decide +kernel

theorem msTree_ok : check msData msTree unitRect = true := by decide +kernel

/-- The corner (0,0) is at squared distance at least `Rlo²` from every facility box. -/
theorem msCorner_ok : (List.finRange 8).all
    (fun i => decide (msData.r2lo ≤ minSq ⟨0, 0, 0, 0⟩ (msData.box i))) = true := by
  decide +kernel

/-- **Robust non-rigidity near Melissen–Schuur.**  Every configuration with each center
within `1/400` (in each coordinate) of the corresponding rounded Melissen–Schuur center,
covering the closed unit square at a radius `R ≤ 0.2604`, satisfies `ρ₈(V) < R` for every
finite `V ⊆ Q`.  No symmetry, optimality or contact structure of `F` is assumed. -/
theorem ms_robust (F : Fin 8 → Pt) (hF : ∀ i, inRect (msBox i) (F i)) (R : ℝ)
    (hR : R ≤ (Rhi : ℝ)) (hcov : Cover Q F R) :
    ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 8 (V : Set Pt) < R := by
  have hB : BoxesHold msData F := hF
  have hlo : ((msData.r2lo : ℚ) : ℝ) ≤ R ^ 2 :=
    point_forces_lo msData F hB (0, 0) (by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp) msCorner_ok R hcov.2
  have hhi : R ^ 2 ≤ ((msData.rhi2 : ℚ) : ℝ) := by
    have h0 := hcov.1
    have : ((msData.rhi2 : ℚ) : ℝ) = (Rhi : ℝ) ^ 2 := by
      simp [msData]
    rw [this]
    exact pow_le_pow_left₀ h0 hR 2
  exact robust_finite msData msData_ok msTree msTree_ok F hB R hlo hhi hcov

/-! ## Symmetries of the square and the conditional non-attainment theorem -/

/-- The eight symmetries of the closed unit square. -/
def dsym (g : Fin 8) (x : Pt) : Pt :=
  (![(x.1, x.2), (1 - x.1, x.2), (x.1, 1 - x.2), (1 - x.1, 1 - x.2),
     (x.2, x.1), (1 - x.2, x.1), (x.2, 1 - x.1), (1 - x.2, 1 - x.1)] : Fin 8 → Pt) g

/-- Inverse symmetry. -/
def dinv (g : Fin 8) : Fin 8 := (![0, 1, 2, 3, 4, 6, 5, 7] : Fin 8 → Fin 8) g

theorem dsym_sqd (g : Fin 8) (x y : Pt) : sqd (dsym g x) (dsym g y) = sqd x y := by
  fin_cases g <;> simp [dsym, sqd] <;> ring

theorem dsym_mem (g : Fin 8) {x : Pt} (hx : x ∈ Q) : dsym g x ∈ Q := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  fin_cases g <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [dsym] <;> linarith

theorem dsym_dinv (g : Fin 8) (y : Pt) : dsym g (dsym (dinv g) y) = y := by
  fin_cases g <;> simp [dsym, dinv]

/-- Coverings of the square are invariant under symmetries and relabelings. -/
theorem cover_transfer (F : Fin 8 → Pt) (R : ℝ) (hcov : Cover Q F R) (g : Fin 8)
    (π : Equiv.Perm (Fin 8)) : Cover Q (fun i => dsym g (F (π i))) R := by
  refine ⟨hcov.1, fun y hy => ?_⟩
  obtain ⟨i, hi⟩ := hcov.2 (dsym (dinv g) y) (dsym_mem _ hy)
  refine ⟨π.symm i, ?_⟩
  simp only [Equiv.apply_symm_apply]
  rw [← dsym_dinv g y, dsym_sqd]
  exact hi

/-- An optimal covering in the robust boxes forces P8-NONATT. -/
theorem nonatt_of_boxed_opt
    (h : ∃ F : Fin 8 → Pt, (∀ i, inRect (msBox i) (F i)) ∧ Cover Q F (rho 8 Q)) :
    P8_NONATT := by
  obtain ⟨F, hF, hcov⟩ := h
  have hR : rho 8 Q ≤ (Rhi : ℝ) := by
    have h1 := P8F.main.2.2.1
    have h2 := P8F.main.2.1
    have h3 : ((260300105886524943670508646552 / 1000000000000000000000000000000 : ℝ)) ≤
        ((Rhi : ℚ) : ℝ) := by
      simp only [Rhi]
      norm_num
    linarith
  exact ms_robust F hF (rho 8 Q) hR hcov

/-- **Localization hypothesis.**  Every optimal covering of the square lies, after a
symmetry of the square and a relabeling of its centers, in the robust boxes. -/
def LocHyp : Prop :=
  ∀ F : Fin 8 → Pt, (∀ i, F i ∈ Q) → Cover Q F (rho 8 Q) →
    ∃ (g : Fin 8) (π : Equiv.Perm (Fin 8)), ∀ i, inRect (msBox i) (dsym g (F (π i)))

/-- **Conditional non-attainment.**  The localization hypothesis implies P8-NONATT. -/
theorem nonatt_of_loc (hloc : LocHyp) : P8_NONATT := by
  obtain ⟨F, hFQ, hcov⟩ := rho_attained (p := 8) (by norm_num) (subset_refl Q)
  obtain ⟨g, π, hbox⟩ := hloc F hFQ hcov
  exact nonatt_of_boxed_opt ⟨_, hbox, cover_transfer F _ hcov g π⟩

/-- The rational family member at `R_hi` (from `P8F.ms_witness`) lies in the robust boxes,
so the boxes contain the Melissen–Schuur configuration (sanity check of the instance). -/
theorem witness_in_boxes :
    ∀ i, inRect (msBox i) (msC
      (104301726073515497134030433102145614571321329/500000000000000000000000000000000000000000000)
      (155694395778645313765166016268711023205879543/1000000000000000000000000000000000000000000000)
      (179393303036420326585049225294941200436022537/1000000000000000000000000000000000000000000000)
      (24678218823076248595573624228358774155270037/100000000000000000000000000000000000000000000)
      i) := by
  intro i
  fin_cases i <;> simp only [inRect, msBox, msCenter, boxHalf, msC] <;> norm_num

end P8R


/-!
# P8Loc: p = 8 localization certificate checker (Lean pilot, 2026-12-01)

Port of the AXIOM-AUDITED p = 6 checker `Research/NonAttainmentP6/P6Loc.lean` (namespace `P6X`) to eight
facilities (16 coordinates), generated by `parts/build_p8loc.py`.  Certificates are lists of instructions
executed by a stack machine over integer-scaled boxes (coordinates are natural numbers divided by
`SC = 2^30`), so the kernel evaluates only natural-number arithmetic.  The certificate generator is untrusted;
soundness (`runG_sound`, `runP3_sound`) is proved once for the checker.

Instructions: witness `W`, empty facility box `E`, contraction `C`, split `S`, Lagrangian leaf `L`,
region `R` (box inside a box already known to be good), anchor exclusion `N`, and (new for p = 8) anchor
contraction `A`: facility `k` (k < 7) covers anchor `k` under the anchor labeling, so its box can be
contracted to the disk around the anchor exactly like a single-coverer contraction.

The seven anchors are dyadic points (multiples of 2^-30) close to the decimal anchors of the discovery
engine; they are pairwise more than 0.535 apart (not needed by the checker itself).

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P8X

abbrev RealPoint := ℝ × ℝ

def sqDist (x y : RealPoint) : ℝ :=
  (x.1 - y.1)^2 + (x.2 - y.2)^2

def inUnitSquare (x : RealPoint) : Prop :=
  0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1

/-! ## Natural-number-scaled boxes

Coordinates are natural numbers divided by `SC = 2^30`.  All certificate
arithmetic uses `Nat` (GMP-accelerated in the kernel); truncated subtraction
computes interval gaps directly. -/

def SC : ℕ := 1073741824

theorem SC_pos : (0 : ℝ) < (SC : ℝ) := by
  simp only [SC]
  norm_num

structure NRect where
  x0 : ℕ
  x1 : ℕ
  y0 : ℕ
  y1 : ℕ
  deriving DecidableEq

/-- Real point p lies in the scaled box b. -/
def zIn (b : NRect) (p : RealPoint) : Prop :=
  (b.x0 : ℝ) ≤ SC * p.1 ∧ SC * p.1 ≤ (b.x1 : ℝ) ∧
  (b.y0 : ℝ) ≤ SC * p.2 ∧ SC * p.2 ≤ (b.y1 : ℝ)

/-- Maximum on ℕ via the kernel-accelerated `Nat.ble`. -/
def nmax (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

theorem nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax
  by_cases h : a ≤ b
  · have : Nat.ble a b = true := Nat.ble_eq.mpr h
    rw [this, max_eq_right h]
    rfl
  · have : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h
    rw [this, max_eq_left (le_of_lt (not_le.mp h))]
    rfl

/-- Gap between the scaled coordinate a and the interval [b0, b1]. -/
def gapN (a b0 b1 : ℕ) : ℕ := nmax (Nat.sub a b1) (Nat.sub b0 a)

def sqN (g : ℕ) : ℕ := Nat.mul g g

def minSqN (px py : ℕ) (b : NRect) : ℕ :=
  Nat.add (sqN (gapN px b.x0 b.x1)) (sqN (gapN py b.y0 b.y1))

noncomputable def ptN (px py : ℕ) : RealPoint := ((px : ℝ) / SC, (py : ℝ) / SC)

theorem gapN_le (a b0 b1 : ℕ) (t : ℝ) (h0 : (b0 : ℝ) ≤ t) (h1 : t ≤ (b1 : ℝ)) :
    ((gapN a b0 b1 : ℕ) : ℝ) ≤ |(a : ℝ) - t| := by
  unfold gapN
  rw [nmax_eq, Nat.sub_eq, Nat.sub_eq, Nat.cast_max]
  apply max_le
  · rcases le_total b1 a with h | h
    · rw [Nat.cast_sub h]
      exact le_trans (by linarith) (le_abs_self _)
    · rw [Nat.sub_eq_zero_of_le h]
      simp
  · rcases le_total a b0 with h | h
    · rw [Nat.cast_sub h]
      exact le_trans (show (b0 : ℝ) - a ≤ -((a : ℝ) - t) by linarith) (neg_le_abs _)
    · rw [Nat.sub_eq_zero_of_le h]
      simp

theorem gapN_sq (a b0 b1 : ℕ) (t : ℝ) (h0 : (b0 : ℝ) ≤ t) (h1 : t ≤ (b1 : ℝ)) :
    ((gapN a b0 b1 : ℕ) : ℝ) * ((gapN a b0 b1 : ℕ) : ℝ) ≤ ((a : ℝ) - t) ^ 2 := by
  have h := gapN_le a b0 b1 t h0 h1
  have hg : (0 : ℝ) ≤ ((gapN a b0 b1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((gapN a b0 b1 : ℕ) : ℝ) * ((gapN a b0 b1 : ℕ) : ℝ) ≤ |(a : ℝ) - t| * |(a : ℝ) - t| :=
        mul_le_mul h h hg (abs_nonneg _)
    _ = ((a : ℝ) - t) ^ 2 := by rw [← sq, sq_abs]

theorem minSqN_sound (px py : ℕ) (b : NRect) (f : RealPoint) (hf : zIn b f) :
    ((minSqN px py b : ℕ) : ℝ) ≤ (SC : ℝ) ^ 2 * sqDist (ptN px py) f := by
  obtain ⟨h0, h1, h2, h3⟩ := hf
  have e1 := gapN_sq px b.x0 b.x1 _ h0 h1
  have e2 := gapN_sq py b.y0 b.y1 _ h2 h3
  have hS : (SC : ℝ) ≠ 0 := ne_of_gt SC_pos
  have hid : (SC : ℝ) ^ 2 * sqDist (ptN px py) f =
      ((px : ℝ) - SC * f.1) ^ 2 + ((py : ℝ) - SC * f.2) ^ 2 := by
    unfold sqDist ptN
    field_simp
  rw [hid]
  unfold minSqN sqN
  simp only [Nat.add_eq, Nat.mul_eq]
  push_cast
  linarith

/-! ## Certificate instructions and the stack-machine checker

Radius threshold L = Ln / Ld.  "Point (px,py) is out of reach of box b at
radius L":  Ln^2 SC^2 < Ld^2 minSqN. -/

structure Box8 where
  b0 : NRect
  b1 : NRect
  b2 : NRect
  b3 : NRect
  b4 : NRect
  b5 : NRect
  b6 : NRect
  b7 : NRect
  deriving DecidableEq

def Box8.get (B : Box8) : Fin 8 → NRect
  | ⟨0, _⟩ => B.b0
  | ⟨1, _⟩ => B.b1
  | ⟨2, _⟩ => B.b2
  | ⟨3, _⟩ => B.b3
  | ⟨4, _⟩ => B.b4
  | ⟨5, _⟩ => B.b5
  | ⟨6, _⟩ => B.b6
  | ⟨_ + 7, _⟩ => B.b7

def Box8.set (B : Box8) : Fin 8 → NRect → Box8
  | ⟨0, _⟩, r => { B with b0 := r }
  | ⟨1, _⟩, r => { B with b1 := r }
  | ⟨2, _⟩, r => { B with b2 := r }
  | ⟨3, _⟩, r => { B with b3 := r }
  | ⟨4, _⟩, r => { B with b4 := r }
  | ⟨5, _⟩, r => { B with b5 := r }
  | ⟨6, _⟩, r => { B with b6 := r }
  | ⟨_ + 7, _⟩, r => { B with b7 := r }

theorem Box8.get_set (B : Box8) (i : Fin 8) (r : NRect) (j : Fin 8) :
    (B.set i r).get j = if j = i then r else B.get j := by
  fin_cases i <;> fin_cases j <;> rfl

inductive Ins where
  /-- witness: the point is out of reach of every facility box -/
  | W : ℕ → ℕ → Ins
  /-- facility box i is empty -/
  | E : Fin 8 → Ins
  /-- contraction of facility i using point (px,py) to the new box -/
  | C : Fin 8 → ℕ → ℕ → NRect → Ins
  /-- split facility i on axis (false = x, true = y) at m -/
  | S : Fin 8 → Bool → ℕ → Ins

def inQN (px py : ℕ) : Bool := Nat.ble px SC && Nat.ble py SC

def farN (T D : ℕ) (px py : ℕ) (b : NRect) : Bool := Nat.blt T (Nat.mul D (minSqN px py b))

def allFar (T D : ℕ) (B : Box8) (px py : ℕ) : Bool :=
  farN T D px py B.b0 && farN T D px py B.b1 && farN T D px py B.b2 && farN T D px py B.b3 && farN T D px py B.b4 && farN T D px py B.b5 && farN T D px py B.b6 && farN T D px py B.b7

def othersFar (T D : ℕ) (B : Box8) (i : Fin 8) (px py : ℕ) : Bool :=
  (decide (i = 0) || farN T D px py B.b0) && (decide (i = 1) || farN T D px py B.b1) && (decide (i = 2) || farN T D px py B.b2) && (decide (i = 3) || farN T D px py B.b3) && (decide (i = 4) || farN T D px py B.b4) && (decide (i = 5) || farN T D px py B.b5) && (decide (i = 6) || farN T D px py B.b6) && (decide (i = 7) || farN T D px py B.b7)

/-- Validity of a contraction of box b to nb using point (px,py). -/
def conValid (T D : ℕ) (b : NRect) (px py : ℕ) (nb : NRect) : Bool :=
  let dxm := gapN px b.x0 b.x1
  let dym := gapN py b.y0 b.y1
  (Nat.ble nb.x0 b.x0 ||
    (Nat.ble nb.x0 px && Nat.ble T (Nat.mul D (Nat.add (sqN (Nat.sub px nb.x0)) (sqN dym))))) &&
  (Nat.ble b.x1 nb.x1 ||
    (Nat.ble px nb.x1 && Nat.ble T (Nat.mul D (Nat.add (sqN (Nat.sub nb.x1 px)) (sqN dym))))) &&
  (Nat.ble nb.y0 b.y0 ||
    (Nat.ble nb.y0 py && Nat.ble T (Nat.mul D (Nat.add (sqN (Nat.sub py nb.y0)) (sqN dxm))))) &&
  (Nat.ble b.y1 nb.y1 ||
    (Nat.ble py nb.y1 && Nat.ble T (Nat.mul D (Nat.add (sqN (Nat.sub nb.y1 py)) (sqN dxm)))))

def emptyN (b : NRect) : Bool := Nat.blt b.x1 b.x0 || Nat.blt b.y1 b.y0

def lowerPart (b : NRect) (ax : Bool) (m : ℕ) : NRect :=
  cond ax ⟨b.x0, b.x1, b.y0, m⟩ ⟨b.x0, m, b.y0, b.y1⟩

def upperPart (b : NRect) (ax : Bool) (m : ℕ) : NRect :=
  cond ax ⟨b.x0, b.x1, m, b.y1⟩ ⟨m, b.x1, b.y0, b.y1⟩

/-! ## Soundness of the basic checks

`T = Ln^2 SC^2`, `D = Ld^2`; radius condition `Ld^2 r^2 ≤ Ln^2`. -/

theorem inQN_sound (px py : ℕ) (h : inQN px py = true) : inUnitSquare (ptN px py) := by
  simp only [inQN, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h4⟩ := h
  have hS := SC_pos
  have c2 : (px : ℝ) ≤ SC := by exact_mod_cast h2
  have c4 : (py : ℝ) ≤ SC := by exact_mod_cast h4
  unfold ptN inUnitSquare
  refine ⟨div_nonneg (Nat.cast_nonneg _) hS.le, ?_, div_nonneg (Nat.cast_nonneg _) hS.le, ?_⟩
  · rw [div_le_one hS]; exact c2
  · rw [div_le_one hS]; exact c4

theorem farN_sound (Ln Ld : ℕ) (px py : ℕ) (b : NRect)
    (h : farN (Ln ^ 2 * SC ^ 2) (Ld ^ 2) px py b = true)
    (f : RealPoint) (hf : zIn b f) (r : ℝ) (hr : (Ld : ℝ) ^ 2 * r ^ 2 ≤ (Ln : ℝ) ^ 2) :
    r ^ 2 < sqDist (ptN px py) f := by
  simp only [farN, Nat.blt_eq, Nat.mul_eq] at h
  have h' : (Ln : ℝ) ^ 2 * (SC : ℝ) ^ 2 < (Ld : ℝ) ^ 2 * ((minSqN px py b : ℕ) : ℝ) := by
    exact_mod_cast h
  have hm := minSqN_sound px py b f hf
  have hS2 : 0 < (SC : ℝ) ^ 2 := by have := SC_pos; positivity
  have hLd : 0 ≤ (Ld : ℝ) ^ 2 := sq_nonneg _
  by_contra hc
  push Not at hc
  have e1 : (Ld : ℝ) ^ 2 * ((minSqN px py b : ℕ) : ℝ) ≤
      (Ld : ℝ) ^ 2 * ((SC : ℝ) ^ 2 * sqDist (ptN px py) f) :=
    mul_le_mul_of_nonneg_left hm hLd
  have e2 : (SC : ℝ) ^ 2 * sqDist (ptN px py) f ≤ (SC : ℝ) ^ 2 * r ^ 2 :=
    mul_le_mul_of_nonneg_left hc hS2.le
  have e3 : (Ld : ℝ) ^ 2 * ((SC : ℝ) ^ 2 * sqDist (ptN px py) f) ≤
      (Ld : ℝ) ^ 2 * ((SC : ℝ) ^ 2 * r ^ 2) :=
    mul_le_mul_of_nonneg_left e2 hLd
  have e4 : (Ld : ℝ) ^ 2 * ((SC : ℝ) ^ 2 * r ^ 2) ≤ (SC : ℝ) ^ 2 * (Ln : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hr hS2.le
    nlinarith
  nlinarith

theorem allFar_sound (Ln Ld : ℕ) (B : Box8) (px py : ℕ)
    (h : allFar (Ln ^ 2 * SC ^ 2) (Ld ^ 2) B px py = true)
    (F : Fin 8 → RealPoint) (hF : ∀ i, zIn (B.get i) (F i)) (r : ℝ)
    (hr : (Ld : ℝ) ^ 2 * r ^ 2 ≤ (Ln : ℝ) ^ 2) (i : Fin 8) :
    r ^ 2 < sqDist (ptN px py) (F i) := by
  have hfar : farN (Ln ^ 2 * SC ^ 2) (Ld ^ 2) px py (B.get i) = true := by
    simp only [allFar, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  exact farN_sound Ln Ld px py (B.get i) hfar (F i) (hF i) r hr

theorem othersFar_sound (T D : ℕ) (B : Box8) (i : Fin 8) (px py : ℕ)
    (h : othersFar T D B i px py = true) (j : Fin 8) (hj : j ≠ i) :
    farN T D px py (B.get j) = true := by
  simp only [othersFar, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  fin_cases j
  · exact h0.resolve_left (fun e => hj e.symm)
  · exact h1.resolve_left (fun e => hj e.symm)
  · exact h2.resolve_left (fun e => hj e.symm)
  · exact h3.resolve_left (fun e => hj e.symm)
  · exact h4.resolve_left (fun e => hj e.symm)
  · exact h5.resolve_left (fun e => hj e.symm)
  · exact h6.resolve_left (fun e => hj e.symm)
  · exact h7.resolve_left (fun e => hj e.symm)

/-- Core inequality behind a tightened lower bound c ≤ t. -/
theorem con_lower (Lr Dr S c p g t u r : ℝ) (hD : 0 < Dr) (hS : 0 < S)
    (hc : c ≤ p) (hval : Lr * S ^ 2 ≤ Dr * ((p - c) ^ 2 + g))
    (hu : g ≤ u) (hr : Dr * r ^ 2 ≤ Lr)
    (hcov : (p - t) ^ 2 + u ≤ S ^ 2 * r ^ 2) : c ≤ t := by
  by_contra h
  push Not at h
  have hS2 : 0 < S ^ 2 := by positivity
  have h1 : (p - c) ^ 2 < (p - t) ^ 2 := by
    have ha : 0 ≤ p - c := by linarith
    have hb : p - c < p - t := by linarith
    nlinarith
  have e3 : Dr * ((p - c) ^ 2 + g) < Dr * (S ^ 2 * r ^ 2) := by
    apply mul_lt_mul_of_pos_left _ hD
    linarith
  have e4 : Dr * (S ^ 2 * r ^ 2) ≤ S ^ 2 * Lr := by
    have := mul_le_mul_of_nonneg_left hr hS2.le
    nlinarith
  nlinarith

theorem con_upper (Lr Dr S c p g t u r : ℝ) (hD : 0 < Dr) (hS : 0 < S)
    (hc : p ≤ c) (hval : Lr * S ^ 2 ≤ Dr * ((c - p) ^ 2 + g))
    (hu : g ≤ u) (hr : Dr * r ^ 2 ≤ Lr)
    (hcov : (p - t) ^ 2 + u ≤ S ^ 2 * r ^ 2) : t ≤ c := by
  have := con_lower Lr Dr S (-c) (-p) g (-t) u r hD hS (by linarith)
    (by nlinarith [hval]) hu hr (by nlinarith [hcov])
  linarith

/-- A valid contraction keeps the facility inside the new box. -/
theorem conValid_sound (Ln Ld : ℕ) (hLd : 0 < Ld) (b : NRect) (px py : ℕ) (nb : NRect)
    (h : conValid (Ln ^ 2 * SC ^ 2) (Ld ^ 2) b px py nb = true) (f : RealPoint) (hf : zIn b f)
    (r : ℝ) (hr : (Ld : ℝ) ^ 2 * r ^ 2 ≤ (Ln : ℝ) ^ 2)
    (hcov : sqDist (ptN px py) f ≤ r ^ 2) : zIn nb f := by
  have hS := SC_pos
  have hD : (0 : ℝ) < (Ld : ℝ) ^ 2 := by
    have : (0 : ℝ) < Ld := by exact_mod_cast hLd
    positivity
  have hsc : ((px : ℝ) - SC * f.1) ^ 2 + ((py : ℝ) - SC * f.2) ^ 2 ≤ (SC : ℝ) ^ 2 * r ^ 2 := by
    have hid : (SC : ℝ) ^ 2 * sqDist (ptN px py) f =
        ((px : ℝ) - SC * f.1) ^ 2 + ((py : ℝ) - SC * f.2) ^ 2 := by
      unfold sqDist ptN
      field_simp
    rw [← hid]
    exact mul_le_mul_of_nonneg_left hcov (by positivity)
  obtain ⟨h0, h1, h2, h3⟩ := hf
  have gx := gapN_sq px b.x0 b.x1 _ h0 h1
  have gy := gapN_sq py b.y0 b.y1 _ h2 h3
  simp only [conValid, sqN, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.mul_eq,
    Nat.add_eq, Nat.sub_eq] at h
  obtain ⟨⟨⟨hx0, hx1⟩, hy0⟩, hy1⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hx0 with hx | ⟨hc, hv⟩
    · have : (nb.x0 : ℝ) ≤ b.x0 := by exact_mod_cast hx
      linarith
    · have hv' : ((Ln : ℝ) ^ 2) * (SC : ℝ) ^ 2 ≤ (Ld : ℝ) ^ 2 * (((px : ℝ) - nb.x0) ^ 2 +
          ((gapN py b.y0 b.y1 : ℕ) : ℝ) * ((gapN py b.y0 b.y1 : ℕ) : ℝ)) := by
        have := (Nat.cast_le (α := ℝ)).mpr hv
        push_cast [Nat.cast_sub hc] at this
        nlinarith [this]
      exact con_lower _ _ _ _ _ _ _ _ r hD hS (by exact_mod_cast hc) hv' gy hr hsc
  · rcases hx1 with hx | ⟨hc, hv⟩
    · have : (b.x1 : ℝ) ≤ nb.x1 := by exact_mod_cast hx
      linarith
    · have hv' : ((Ln : ℝ) ^ 2) * (SC : ℝ) ^ 2 ≤ (Ld : ℝ) ^ 2 * (((nb.x1 : ℝ) - px) ^ 2 +
          ((gapN py b.y0 b.y1 : ℕ) : ℝ) * ((gapN py b.y0 b.y1 : ℕ) : ℝ)) := by
        have := (Nat.cast_le (α := ℝ)).mpr hv
        push_cast [Nat.cast_sub hc] at this
        nlinarith [this]
      exact con_upper _ _ _ _ _ _ _ _ r hD hS (by exact_mod_cast hc) hv' gy hr hsc
  · rcases hy0 with hy | ⟨hc, hv⟩
    · have : (nb.y0 : ℝ) ≤ b.y0 := by exact_mod_cast hy
      linarith
    · have hv' : ((Ln : ℝ) ^ 2) * (SC : ℝ) ^ 2 ≤ (Ld : ℝ) ^ 2 * (((py : ℝ) - nb.y0) ^ 2 +
          ((gapN px b.x0 b.x1 : ℕ) : ℝ) * ((gapN px b.x0 b.x1 : ℕ) : ℝ)) := by
        have := (Nat.cast_le (α := ℝ)).mpr hv
        push_cast [Nat.cast_sub hc] at this
        nlinarith [this]
      exact con_lower _ _ _ _ _ _ _ _ r hD hS (by exact_mod_cast hc) hv' gx hr (by linarith)
  · rcases hy1 with hy | ⟨hc, hv⟩
    · have : (b.y1 : ℝ) ≤ nb.y1 := by exact_mod_cast hy
      linarith
    · have hv' : ((Ln : ℝ) ^ 2) * (SC : ℝ) ^ 2 ≤ (Ld : ℝ) ^ 2 * (((nb.y1 : ℝ) - py) ^ 2 +
          ((gapN px b.x0 b.x1 : ℕ) : ℝ) * ((gapN px b.x0 b.x1 : ℕ) : ℝ)) := by
        have := (Nat.cast_le (α := ℝ)).mpr hv
        push_cast [Nat.cast_sub hc] at this
        nlinarith [this]
      exact con_upper _ _ _ _ _ _ _ _ r hD hS (by exact_mod_cast hc) hv' gx hr (by linarith)

theorem zIn_set (B : Box8) (i : Fin 8) (nb : NRect) (F : Fin 8 → RealPoint)
    (hF : ∀ k, zIn (B.get k) (F k)) (hi : zIn nb (F i)) :
    ∀ k, zIn ((B.set i nb).get k) (F k) := by
  intro k
  rw [Box8.get_set]
  by_cases hk : k = i
  · subst hk; simpa using hi
  · simpa [hk] using hF k

/-- Bit field extraction (kernel-accelerated shift and mask). -/
def fld (n off : ℕ) : ℕ := Nat.land (Nat.shiftRight n off) 4294967295

def fac (k : ℕ) : Fin 8 := ⟨k % 8, Nat.mod_lt _ (by decide)⟩

def anc (k : ℕ) : Fin 7 := ⟨k % 7, Nat.mod_lt _ (by decide)⟩

/-! # Part II (merged from P8Lag.lean): Lagrangian box leaves

The basic types (`RealPoint`, `sqDist`, `inUnitSquare`, `SC`, `NRect`, `zIn`,
`Box8`, `Box8.get`) are shared with Part I.  `P8Lag.fac` is renamed `facI`. -/


/-! ## Linear interval bound -/

/-- A linear form over a symmetric box is at least minus its absolute-weighted
    half-widths. -/
theorem lin_lower {n : ℕ} (g : Fin n → ℝ) (d w : Fin n → ℝ)
    (hd : ∀ i, |d i| ≤ w i) :
    -(∑ i, |g i| * w i) ≤ ∑ i, g i * d i := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h1 : |g i * d i| ≤ |g i| * w i := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hd i) (abs_nonneg _)
  have h2 := neg_abs_le (g i * d i)
  linarith

theorem lin_upper {n : ℕ} (g : Fin n → ℝ) (d w : Fin n → ℝ)
    (hd : ∀ i, |d i| ≤ w i) :
    ∑ i, g i * d i ≤ ∑ i, |g i| * w i := by
  apply Finset.sum_le_sum
  intro i _
  have h1 : |g i * d i| ≤ |g i| * w i := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hd i) (abs_nonneg _)
  exact le_trans (le_abs_self _) h1

/-! ## Squares of affine functions dominate their linearization -/

/-- `(a + l)² ≥ a² + 2 a l`. -/
theorem sq_affine_ge (a l : ℝ) : a ^ 2 + 2 * a * l ≤ (a + l) ^ 2 := by
  nlinarith [sq_nonneg l]

/-- Lower bound on |a + l| from a bound on |l|. -/
theorem abs_affine_ge (a l W : ℝ) (hl : |l| ≤ W) : |a| - W ≤ |a + l| := by
  have := abs_sub_abs_le_abs_sub a (-l)
  simp only [sub_neg_eq_add, abs_neg] at this
  linarith

/-- Squared lower bound: if `max 0 (|a| - W) = gap` then `gap² ≤ (a + l)²`. -/
theorem sq_affine_gap (a l W : ℝ) (hl : |l| ≤ W) :
    (max 0 (|a| - W)) ^ 2 ≤ (a + l) ^ 2 := by
  have h := abs_affine_ge a l W hl
  rcases le_total (|a| - W) 0 with h0 | h0
  · rw [max_eq_left h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]; exact sq_nonneg _
  · rw [max_eq_right h0]
    have : (|a| - W) ^ 2 ≤ |a + l| ^ 2 := pow_le_pow_left₀ h0 h 2
    rwa [sq_abs] at this

/-! ## One contact: per-facility lower bounds

For facility `m`, the scaled error vector of the witness is
`e c = α c + Σ i, Λ c i * d i` (`c ∈ {0,1}`), and the scaled squared distance
is `Σ c, (e c)²`.  Its linearization is
`C + Σ i, g i * d i` with `C = Σ c, (α c)²`, `g i = 2 Σ c, α c * Λ c i`. -/

/-- The linearization of a sum of two affine squares is a lower bound. -/
theorem two_sq_lin (α : Fin 2 → ℝ) (Λ : Fin 2 → Fin 16 → ℝ) (d : Fin 16 → ℝ) :
    (α 0 ^ 2 + α 1 ^ 2) + ∑ i, (2 * (α 0 * Λ 0 i + α 1 * Λ 1 i)) * d i ≤
      (α 0 + ∑ i, Λ 0 i * d i) ^ 2 + (α 1 + ∑ i, Λ 1 i * d i) ^ 2 := by
  have e : ∑ i, (2 * (α 0 * Λ 0 i + α 1 * Λ 1 i)) * d i =
      2 * α 0 * (∑ i, Λ 0 i * d i) + 2 * α 1 * (∑ i, Λ 1 i * d i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e]
  nlinarith [sq_affine_ge (α 0) (∑ i, Λ 0 i * d i), sq_affine_ge (α 1) (∑ i, Λ 1 i * d i)]

/-! ## One contact: the abstract per-contact bound

Data for facility `m`: `α m c` and `Λ m c i`, describing the scaled error
`e m c = α m c + Σ i, Λ m c i * d i`.  Derived quantities: -/

def Cf (α : Fin 8 → Fin 2 → ℝ) (m : Fin 8) : ℝ := α m 0 ^ 2 + α m 1 ^ 2

def gf (α : Fin 8 → Fin 2 → ℝ) (Λ : Fin 8 → Fin 2 → Fin 16 → ℝ) (m : Fin 8) (i : Fin 16) : ℝ :=
  2 * (α m 0 * Λ m 0 i + α m 1 * Λ m 1 i)

def errf (α : Fin 8 → Fin 2 → ℝ) (Λ : Fin 8 → Fin 2 → Fin 16 → ℝ) (d : Fin 16 → ℝ)
    (m : Fin 8) (c : Fin 2) : ℝ :=
  α m c + ∑ i, Λ m c i * d i

/-- The gap lower bound for |e m c| over the box. -/
def gapf (α : Fin 8 → Fin 2 → ℝ) (Λ : Fin 8 → Fin 2 → Fin 16 → ℝ) (w : Fin 16 → ℝ)
    (m : Fin 8) (c : Fin 2) : ℝ :=
  max 0 (|α m c| - ∑ i, |Λ m c i| * w i)

theorem lin_le_sq (α : Fin 8 → Fin 2 → ℝ) (Λ : Fin 8 → Fin 2 → Fin 16 → ℝ) (d : Fin 16 → ℝ)
    (m : Fin 8) :
    Cf α m + ∑ i, gf α Λ m i * d i ≤ errf α Λ d m 0 ^ 2 + errf α Λ d m 1 ^ 2 := by
  have := two_sq_lin (α m) (Λ m) d
  simpa [Cf, gf, errf] using this

theorem gap_le_sq (α : Fin 8 → Fin 2 → ℝ) (Λ : Fin 8 → Fin 2 → Fin 16 → ℝ) (d w : Fin 16 → ℝ)
    (hd : ∀ i, |d i| ≤ w i) (m : Fin 8) :
    gapf α Λ w m 0 ^ 2 + gapf α Λ w m 1 ^ 2 ≤ errf α Λ d m 0 ^ 2 + errf α Λ d m 1 ^ 2 := by
  have hc : ∀ c, gapf α Λ w m c ^ 2 ≤ errf α Λ d m c ^ 2 := by
    intro c
    have hl : |∑ i, Λ m c i * d i| ≤ ∑ i, |Λ m c i| * w i := by
      rw [abs_le]
      constructor
      · exact lin_lower (Λ m c) d w hd
      · exact lin_upper (Λ m c) d w hd
    exact sq_affine_gap (α m c) (∑ i, Λ m c i * d i) _ hl
  linarith [hc 0, hc 1]

/-- Per-facility admissibility: facility `m` cannot undercut the owner's
    linearization by more than `Δ` anywhere in the box. -/
def FacOK (α : Fin 8 → Fin 2 → ℝ) (Λ : Fin 8 → Fin 2 → Fin 16 → ℝ) (w : Fin 16 → ℝ)
    (o m : Fin 8) (Δ : ℝ) : Prop :=
  (Cf α o - Cf α m + ∑ i, |gf α Λ o i - gf α Λ m i| * w i ≤ Δ) ∨
  (Cf α o + ∑ i, |gf α Λ o i| * w i ≤ gapf α Λ w m 0 ^ 2 + gapf α Λ w m 1 ^ 2)

/-- PER-CONTACT BOUND.  If the witness is covered by some facility at
    squared scaled distance at most `Q`, the owner's linearization minus `Δ`
    is at most `Q`. -/
theorem contact_bound (α : Fin 8 → Fin 2 → ℝ) (Λ : Fin 8 → Fin 2 → Fin 16 → ℝ)
    (d w : Fin 16 → ℝ) (hd : ∀ i, |d i| ≤ w i) (o : Fin 8) (Δ Q : ℝ) (hΔ : 0 ≤ Δ)
    (hok : ∀ m, m ≠ o → FacOK α Λ w o m Δ)
    (hcov : ∃ m, errf α Λ d m 0 ^ 2 + errf α Λ d m 1 ^ 2 ≤ Q) :
    Cf α o + ∑ i, gf α Λ o i * d i - Δ ≤ Q := by
  obtain ⟨m, hm⟩ := hcov
  have hlo := lin_le_sq α Λ d m
  by_cases hmo : m = o
  · subst hmo
    linarith
  · rcases hok m hmo with h | h
    · -- linear comparison
      have key : ∑ i, gf α Λ o i * d i - ∑ i, gf α Λ m i * d i ≤
          ∑ i, |gf α Λ o i - gf α Λ m i| * w i := by
        rw [← Finset.sum_sub_distrib]
        have := lin_upper (fun i => gf α Λ o i - gf α Λ m i) d w hd
        simpa [sub_mul] using this
      linarith
    · have hg := gap_le_sq α Λ d w hd m
      have hu := lin_upper (gf α Λ o) d w hd
      linarith

/-! ## Combining contacts with nonnegative weights -/

/-- If each contact `k` of a list satisfies `C k + Σ g k i * d i - Δ k ≤ Q`,
    then for weights `μ k ≥ 0`:
    `Σ μ k (C k - Δ k) - Σ_i |Σ_k μ k g k i| w i ≤ (Σ μ k) Q`. -/
theorem combine {n : ℕ} (μ C Δ : Fin n → ℝ) (g : Fin n → Fin 16 → ℝ) (d w : Fin 16 → ℝ)
    (hd : ∀ i, |d i| ≤ w i) (Q : ℝ) (hμ : ∀ k, 0 ≤ μ k)
    (hk : ∀ k, C k + ∑ i, g k i * d i - Δ k ≤ Q) :
    ∑ k, μ k * (C k - Δ k) - ∑ i, |∑ k, μ k * g k i| * w i ≤ (∑ k, μ k) * Q := by
  have h1 : ∀ k, μ k * (C k - Δ k) + ∑ i, (μ k * g k i) * d i ≤ μ k * Q := by
    intro k
    have := mul_le_mul_of_nonneg_left (hk k) (hμ k)
    have e : μ k * (C k + ∑ i, g k i * d i - Δ k) =
        μ k * (C k - Δ k) + ∑ i, (μ k * g k i) * d i := by
      rw [mul_sub, mul_add, Finset.mul_sum]
      have : ∑ i, μ k * (g k i * d i) = ∑ i, (μ k * g k i) * d i := by
        apply Finset.sum_congr rfl; intro i _; ring
      rw [this]; ring
    linarith
  have h2 : ∑ k, (μ k * (C k - Δ k) + ∑ i, (μ k * g k i) * d i) ≤ ∑ k, μ k * Q :=
    Finset.sum_le_sum (fun k _ => h1 k)
  rw [Finset.sum_add_distrib, Finset.sum_comm] at h2
  have h3 : ∑ i, ∑ k, (μ k * g k i) * d i = ∑ i, (∑ k, μ k * g k i) * d i := by
    apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]
  rw [h3] at h2
  have h4 := lin_lower (fun i => ∑ k, μ k * g k i) d w hd
  have h5 : ∑ k, μ k * Q = (∑ k, μ k) * Q := by rw [Finset.sum_mul]
  linarith

/-! ## Combination over a list (the form used by the checker) -/

theorem combine_list {β : Type} (l : List β) (fμ fC fΔ : β → ℝ) (fg : β → Fin 16 → ℝ)
    (d : Fin 16 → ℝ) (Q : ℝ) (hμ : ∀ x ∈ l, 0 ≤ fμ x)
    (hk : ∀ x ∈ l, fC x + ∑ i, fg x i * d i - fΔ x ≤ Q) :
    (l.map (fun x => fμ x * (fC x - fΔ x))).sum +
        ∑ i, (l.map (fun x => fμ x * fg x i)).sum * d i ≤ (l.map fμ).sum * Q := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have hx := hk x (by simp)
    have hμx := hμ x (by simp)
    have ht := ih (fun y hy => hμ y (by simp [hy])) (fun y hy => hk y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    have e : ∑ i, (fμ x * fg x i + (t.map (fun y => fμ y * fg y i)).sum) * d i =
        fμ x * ∑ i, fg x i * d i + ∑ i, (t.map (fun y => fμ y * fg y i)).sum * d i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hx hμx
    nlinarith

/-! ## Integer encoding of boxes and configurations (types copied verbatim from P8X) -/

/-- Facility and component of a coordinate index. -/
def facI (i : Fin 16) : Fin 8 := ⟨i.val / 2, by omega⟩
def idx (m : Fin 8) (c : Fin 2) : Fin 16 := ⟨2 * m.val + c.val, by omega⟩

def crd (G : Fin 8 → RealPoint) (i : Fin 16) : ℝ :=
  if i.val % 2 = 0 then (G (facI i)).1 else (G (facI i)).2

def nlo (B : Box8) (i : Fin 16) : ℕ :=
  if i.val % 2 = 0 then (B.get (facI i)).x0 else (B.get (facI i)).y0

def nhi (B : Box8) (i : Fin 16) : ℕ :=
  if i.val % 2 = 0 then (B.get (facI i)).x1 else (B.get (facI i)).y1

/-- Box center and half-width, in units of `1/UU` with `UU = 2 SC`. -/
def UU : ℕ := 2 * SC
def cenN (B : Box8) (i : Fin 16) : ℕ := nlo B i + nhi B i
def wdN (B : Box8) (i : Fin 16) : ℕ := nhi B i - nlo B i

/-- Scale of witness motion coefficients. -/
def SA : ℕ := 1048576

theorem fac_idx (m : Fin 8) (c : Fin 2) : facI (idx m c) = m := by
  apply Fin.ext; simp [facI, idx]; omega

theorem crd_idx (G : Fin 8 → RealPoint) (m : Fin 8) (c : Fin 2) :
    crd G (idx m c) = if c = 0 then (G m).1 else (G m).2 := by
  unfold crd
  rw [fac_idx]
  fin_cases c <;> simp [idx]

theorem disp_bound (B : Box8) (G : Fin 8 → RealPoint) (hG : ∀ m, zIn (B.get m) (G m))
    (i : Fin 16) : |(UU : ℝ) * crd G i - cenN B i| ≤ wdN B i := by
  have h := hG (facI i)
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold crd cenN wdN nlo nhi
  split_ifs with hc
  · have hle : (B.get (facI i)).x0 ≤ (B.get (facI i)).x1 := by exact_mod_cast le_trans h1 h2
    rw [Nat.cast_sub hle]
    push_cast
    rw [abs_le]
    unfold UU; push_cast
    constructor <;> nlinarith
  · have hle : (B.get (facI i)).y0 ≤ (B.get (facI i)).y1 := by exact_mod_cast le_trans h3 h4
    rw [Nat.cast_sub hle]
    push_cast
    rw [abs_le]
    unfold UU; push_cast
    constructor <;> nlinarith

/-! ## Integer quantities of one contact

A witness is given by integers `V c` and `A c i`; as a real point it is
`p c = (V c + Σ i, A c i * d i) / (SA * UU)` with `d i = UU * crd G i - cenN B i`.
Nothing about how `V`, `A` were produced matters for soundness. -/

def sum16 (f : Fin 16 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15

theorem sum16_eq (f : Fin 16 → ℤ) : sum16 f = ∑ i, f i := by
  simp [sum16, Fin.sum_univ_succ]
  ring

theorem sum16_cast (f : Fin 16 → ℤ) : ((sum16 f : ℤ) : ℝ) = ∑ i, ((f i : ℤ) : ℝ) := by
  rw [sum16_eq]; push_cast; rfl

def alphaZ (V : Fin 2 → ℤ) (B : Box8) (m : Fin 8) (c : Fin 2) : ℤ :=
  V c - (SA : ℤ) * (cenN B (idx m c) : ℤ)

def LamZ (A : Fin 2 → Fin 16 → ℤ) (m : Fin 8) (c : Fin 2) (i : Fin 16) : ℤ :=
  A c i - (if i = idx m c then (SA : ℤ) else 0)

def CZ (V : Fin 2 → ℤ) (B : Box8) (m : Fin 8) : ℤ :=
  alphaZ V B m 0 ^ 2 + alphaZ V B m 1 ^ 2

def gZ (V : Fin 2 → ℤ) (A : Fin 2 → Fin 16 → ℤ) (B : Box8) (m : Fin 8) (i : Fin 16) : ℤ :=
  2 * (alphaZ V B m 0 * LamZ A m 0 i + alphaZ V B m 1 * LamZ A m 1 i)

def absW (f : Fin 16 → ℤ) (B : Box8) : ℤ := sum16 (fun i => |f i| * (wdN B i : ℤ))

/-- Lower bound for the size of coordinate `c` of the error vector of facility
    `m`, using the shared bound `absW (A c) + SA * wd` (triangle inequality). -/
def gapZ (V : Fin 2 → ℤ) (A : Fin 2 → Fin 16 → ℤ) (B : Box8) (m : Fin 8) (c : Fin 2) : ℤ :=
  max 0 (|alphaZ V B m c| - (absW (A c) B + (SA : ℤ) * (wdN B (idx m c) : ℤ)))

def farOK (V : Fin 2 → ℤ) (A : Fin 2 → Fin 16 → ℤ) (B : Box8) (o m : Fin 8) : Bool :=
  decide (CZ V B o + absW (gZ V A B o) B ≤ gapZ V A B m 0 ^ 2 + gapZ V A B m 1 ^ 2)

def shortZ (V : Fin 2 → ℤ) (A : Fin 2 → Fin 16 → ℤ) (B : Box8) (o m : Fin 8) : ℤ :=
  CZ V B o - CZ V B m + absW (fun i => gZ V A B o i - gZ V A B m i) B

def facD (V : Fin 2 → ℤ) (A : Fin 2 → Fin 16 → ℤ) (B : Box8) (o m : Fin 8) : ℤ :=
  if m = o then 0 else if farOK V A B o m then 0 else shortZ V A B o m

def DeltaZ (V : Fin 2 → ℤ) (A : Fin 2 → Fin 16 → ℤ) (B : Box8) (o : Fin 8) : ℤ :=
  max (max (max (facD V A B o 0) (facD V A B o 1)) (max (facD V A B o 2) (facD V A B o 3))) (max (max (facD V A B o 4) (facD V A B o 5)) (max (facD V A B o 6) (facD V A B o 7)))

def inQ (V : Fin 2 → ℤ) (A : Fin 2 → Fin 16 → ℤ) (B : Box8) : Bool :=
  decide (0 ≤ V 0 - absW (A 0) B) && decide (V 0 + absW (A 0) B ≤ (SA : ℤ) * UU) &&
  decide (0 ≤ V 1 - absW (A 1) B) && decide (V 1 + absW (A 1) B ≤ (SA : ℤ) * UU)

theorem facD_le_DeltaZ (V : Fin 2 → ℤ) (A : Fin 2 → Fin 16 → ℤ) (B : Box8) (o m : Fin 8) :
    facD V A B o m ≤ DeltaZ V A B o := by
  unfold DeltaZ
  fin_cases m <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;>
    omega

theorem DeltaZ_nonneg (V : Fin 2 → ℤ) (A : Fin 2 → Fin 16 → ℤ) (B : Box8) (o : Fin 8) :
    0 ≤ DeltaZ V A B o := by
  have h := facD_le_DeltaZ V A B o o
  simp [facD] at h
  exact h

/-! ## Real witness and the per-contact theorem in integer form -/

noncomputable def dsp (B : Box8) (G : Fin 8 → RealPoint) (i : Fin 16) : ℝ :=
  (UU : ℝ) * crd G i - (cenN B i : ℝ)

noncomputable def witR (V : Fin 2 → ℤ) (A : Fin 2 → Fin 16 → ℤ) (B : Box8)
    (G : Fin 8 → RealPoint) : RealPoint :=
  (((V 0 : ℝ) + ∑ i, (A 0 i : ℝ) * dsp B G i) / ((SA : ℝ) * UU),
   ((V 1 : ℝ) + ∑ i, (A 1 i : ℝ) * dsp B G i) / ((SA : ℝ) * UU))

theorem absW_cast (f : Fin 16 → ℤ) (B : Box8) :
    ((absW f B : ℤ) : ℝ) = ∑ i, |((f i : ℤ) : ℝ)| * (wdN B i : ℝ) := by
  unfold absW
  rw [sum16_cast]
  push_cast
  rfl

theorem SAUU_pos : (0 : ℝ) < (SA : ℝ) * UU := by
  unfold SA UU SC; norm_num

theorem witR_in (V : Fin 2 → ℤ) (A : Fin 2 → Fin 16 → ℤ) (B : Box8) (hQ : inQ V A B = true)
    (G : Fin 8 → RealPoint) (hG : ∀ m, zIn (B.get m) (G m)) :
    inUnitSquare (witR V A B G) := by
  unfold inQ at hQ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hQ
  have hd := disp_bound B G hG
  have hP := SAUU_pos
  have bnd : ∀ c : Fin 2, |∑ i, (A c i : ℝ) * dsp B G i| ≤ ((absW (A c) B : ℤ) : ℝ) := by
    intro c
    rw [absW_cast, abs_le]
    exact ⟨lin_lower (fun i => (A c i : ℝ)) (dsp B G) (fun i => (wdN B i : ℝ)) hd,
           lin_upper (fun i => (A c i : ℝ)) (dsp B G) (fun i => (wdN B i : ℝ)) hd⟩
  have c0 := abs_le.mp (bnd 0)
  have c1 := abs_le.mp (bnd 1)
  have r1 : (0 : ℝ) ≤ (V 0 : ℝ) - ((absW (A 0) B : ℤ) : ℝ) := by exact_mod_cast h1
  have r2 : (V 0 : ℝ) + ((absW (A 0) B : ℤ) : ℝ) ≤ (SA : ℝ) * UU := by exact_mod_cast h2
  have r3 : (0 : ℝ) ≤ (V 1 : ℝ) - ((absW (A 1) B : ℤ) : ℝ) := by exact_mod_cast h3
  have r4 : (V 1 : ℝ) + ((absW (A 1) B : ℤ) : ℝ) ≤ (SA : ℝ) * UU := by exact_mod_cast h4
  unfold witR inUnitSquare
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply div_nonneg _ hP.le; linarith
  · rw [div_le_one hP]; linarith
  · apply div_nonneg _ hP.le; linarith
  · rw [div_le_one hP]; linarith

theorem comp_err (V : Fin 2 → ℤ) (A : Fin 2 → Fin 16 → ℤ) (B : Box8) (G : Fin 8 → RealPoint)
    (m : Fin 8) (c : Fin 2) :
    (SA : ℝ) * UU * ((if c = 0 then (witR V A B G).1 else (witR V A B G).2) -
        (if c = 0 then (G m).1 else (G m).2)) =
      errf (fun m c => (alphaZ V B m c : ℝ)) (fun m c i => (LamZ A m c i : ℝ)) (dsp B G) m c := by
  have hP := SAUU_pos
  have hcr : (UU : ℝ) * (if c = 0 then (G m).1 else (G m).2) =
      dsp B G (idx m c) + (cenN B (idx m c) : ℝ) := by
    unfold dsp; rw [crd_idx]; ring
  have hsum : ∑ i, ((LamZ A m c i : ℤ) : ℝ) * dsp B G i =
      ∑ i, (A c i : ℝ) * dsp B G i - (SA : ℝ) * dsp B G (idx m c) := by
    unfold LamZ
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    simp [ite_mul]
  unfold errf alphaZ
  rw [hsum]
  push_cast
  have key : (SA : ℝ) * UU * (if c = 0 then (witR V A B G).1 else (witR V A B G).2) =
      (V c : ℝ) + ∑ i, (A c i : ℝ) * dsp B G i := by
    fin_cases c
    · simp only [Fin.zero_eta, Fin.isValue, ite_true, witR]
      exact mul_div_cancel₀ _ hP.ne'
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false, witR]
      exact mul_div_cancel₀ _ hP.ne'
  rw [mul_sub, key]
  have : (SA : ℝ) * UU * (if c = 0 then (G m).1 else (G m).2) =
      (SA : ℝ) * (dsp B G (idx m c) + (cenN B (idx m c) : ℝ)) := by
    rw [mul_assoc, hcr]
  rw [this]
  ring

theorem err_id (V : Fin 2 → ℤ) (A : Fin 2 → Fin 16 → ℤ) (B : Box8) (G : Fin 8 → RealPoint)
    (m : Fin 8) :
    ((SA : ℝ) * UU) ^ 2 * sqDist (witR V A B G) (G m) =
      errf (fun m c => (alphaZ V B m c : ℝ)) (fun m c i => (LamZ A m c i : ℝ)) (dsp B G) m 0 ^ 2 +
      errf (fun m c => (alphaZ V B m c : ℝ)) (fun m c i => (LamZ A m c i : ℝ)) (dsp B G) m 1 ^ 2 := by
  rw [← comp_err V A B G m 0, ← comp_err V A B G m 1]
  simp only [Fin.isValue, ite_true, one_ne_zero, ite_false, sqDist]
  ring

theorem lam_absW_le (A : Fin 2 → Fin 16 → ℤ) (B : Box8) (m : Fin 8) (c : Fin 2) :
    ∑ i, |((LamZ A m c i : ℤ) : ℝ)| * (wdN B i : ℝ) ≤
      (((absW (A c) B + (SA : ℤ) * (wdN B (idx m c) : ℤ)) : ℤ) : ℝ) := by
  rw [Int.cast_add, absW_cast]
  push_cast
  have h : ∀ i, |((LamZ A m c i : ℤ) : ℝ)| * (wdN B i : ℝ) ≤
      |((A c i : ℤ) : ℝ)| * (wdN B i : ℝ) + (if i = idx m c then (SA : ℝ) * (wdN B i : ℝ) else 0) := by
    intro i
    have hw : (0 : ℝ) ≤ (wdN B i : ℝ) := Nat.cast_nonneg _
    unfold LamZ
    split_ifs with hi
    · push_cast
      have hS : (0 : ℝ) ≤ (SA : ℝ) := Nat.cast_nonneg _
      have h1 : |((A c i : ℤ) : ℝ) - (SA : ℝ)| ≤ |((A c i : ℤ) : ℝ)| + (SA : ℝ) :=
        abs_le.mpr ⟨by linarith [neg_abs_le (((A c i : ℤ) : ℝ))],
                    by linarith [le_abs_self (((A c i : ℤ) : ℝ))]⟩
      nlinarith
    · simp
  calc ∑ i, |((LamZ A m c i : ℤ) : ℝ)| * (wdN B i : ℝ)
      ≤ ∑ i, (|((A c i : ℤ) : ℝ)| * (wdN B i : ℝ) +
          (if i = idx m c then (SA : ℝ) * (wdN B i : ℝ) else 0)) := Finset.sum_le_sum (fun i _ => h i)
    _ = ∑ i, |((A c i : ℤ) : ℝ)| * (wdN B i : ℝ) + (SA : ℝ) * (wdN B (idx m c) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

/-- PER-CONTACT THEOREM (integer form).  For any integer witness data passing
    `inQ`, any configuration in the box that covers the unit square with
    radius r satisfies
    `CZ o + Σ gZ o i * d i - DeltaZ o ≤ (SA UU)² r²`. -/
theorem contact_int (V : Fin 2 → ℤ) (A : Fin 2 → Fin 16 → ℤ) (B : Box8) (o : Fin 8)
    (hQ : inQ V A B = true) (G : Fin 8 → RealPoint) (hG : ∀ m, zIn (B.get m) (G m)) (r : ℝ)
    (hcov : ∀ y : RealPoint, inUnitSquare y → ∃ m : Fin 8, sqDist y (G m) ≤ r ^ 2) :
    (CZ V B o : ℝ) + ∑ i, (gZ V A B o i : ℝ) * dsp B G i - (DeltaZ V A B o : ℝ) ≤
      ((SA : ℝ) * UU) ^ 2 * r ^ 2 := by
  have hd := disp_bound B G hG
  have hC : ∀ m, Cf (fun m c => (alphaZ V B m c : ℝ)) m = (CZ V B m : ℝ) := by
    intro m; simp only [Cf, CZ]; push_cast; ring
  have hg : ∀ m i, gf (fun m c => (alphaZ V B m c : ℝ)) (fun m c i => (LamZ A m c i : ℝ)) m i =
      (gZ V A B m i : ℝ) := by
    intro m i; simp only [gf, gZ]; push_cast; ring
  have hgap : ∀ m c, (gapZ V A B m c : ℝ) ^ 2 ≤ gapf (fun m c => (alphaZ V B m c : ℝ))
      (fun m c i => (LamZ A m c i : ℝ)) (fun i => (wdN B i : ℝ)) m c ^ 2 := by
    intro m c
    have hl := lam_absW_le A B m c
    have h0 : (0 : ℝ) ≤ (gapZ V A B m c : ℝ) := by
      have : (0 : ℤ) ≤ gapZ V A B m c := le_max_left _ _
      exact_mod_cast this
    have hle : (gapZ V A B m c : ℝ) ≤ gapf (fun m c => (alphaZ V B m c : ℝ))
        (fun m c i => (LamZ A m c i : ℝ)) (fun i => (wdN B i : ℝ)) m c := by
      simp only [gapf, gapZ]
      rw [Int.cast_max, Int.cast_sub, Int.cast_abs]
      push_cast
      apply max_le_max (le_refl _)
      push_cast at hl
      linarith
    exact pow_le_pow_left₀ h0 hle 2
  have hΔ : (0 : ℝ) ≤ (DeltaZ V A B o : ℝ) := by exact_mod_cast DeltaZ_nonneg V A B o
  have hok : ∀ m, m ≠ o → FacOK (fun m c => (alphaZ V B m c : ℝ))
      (fun m c i => (LamZ A m c i : ℝ)) (fun i => (wdN B i : ℝ)) o m (DeltaZ V A B o : ℝ) := by
    intro m hmo
    unfold FacOK
    by_cases hf : farOK V A B o m = true
    · right
      unfold farOK at hf
      simp only [decide_eq_true_eq] at hf
      have hf' : ((CZ V B o + absW (gZ V A B o) B : ℤ) : ℝ) ≤
          ((gapZ V A B m 0 ^ 2 + gapZ V A B m 1 ^ 2 : ℤ) : ℝ) := by exact_mod_cast hf
      push_cast at hf'
      rw [absW_cast] at hf'
      rw [hC]
      simp only [hg]
      have g0 := hgap m 0
      have g1 := hgap m 1
      linarith
    · left
      have h1 : facD V A B o m = shortZ V A B o m := by
        simp [facD, hmo, hf]
      have h2 := facD_le_DeltaZ V A B o m
      rw [h1] at h2
      have h2' : ((shortZ V A B o m : ℤ) : ℝ) ≤ (DeltaZ V A B o : ℝ) := by exact_mod_cast h2
      unfold shortZ at h2'
      push_cast at h2'
      rw [absW_cast] at h2'
      rw [hC, hC]
      simp only [hg]
      push_cast at h2'
      exact h2'
  have hcov' : ∃ m, errf (fun m c => (alphaZ V B m c : ℝ)) (fun m c i => (LamZ A m c i : ℝ))
      (dsp B G) m 0 ^ 2 + errf (fun m c => (alphaZ V B m c : ℝ)) (fun m c i => (LamZ A m c i : ℝ))
      (dsp B G) m 1 ^ 2 ≤ ((SA : ℝ) * UU) ^ 2 * r ^ 2 := by
    obtain ⟨m, hm⟩ := hcov (witR V A B G) (witR_in V A B hQ G hG)
    refine ⟨m, ?_⟩
    rw [← err_id]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  have h := contact_bound (fun m c => (alphaZ V B m c : ℝ)) (fun m c i => (LamZ A m c i : ℝ))
    (dsp B G) (fun i => (wdN B i : ℝ)) hd o (DeltaZ V A B o : ℝ) _ hΔ hok hcov'
  rw [hC] at h
  simp only [hg] at h
  exact h

/-! ## Contacts, witness computation (untrusted) and the leaf checker -/

/-- A contact: `kind` 0 = corner (`side` 0..3), 1 = point on the horizontal
    side `y = side` equidistant from `fa`,`fb`, 2 = point on the vertical side
    `x = side` equidistant from `fa`,`fb`, 3 = point equidistant from
    `fa`,`fb`,`fc`.  `own` is the facility whose linearization is used and
    `mu` the (generator-chosen) weight. -/
structure Contact where
  kind : ℕ
  fa : Fin 8
  fb : Fin 8
  fc : Fin 8
  side : ℕ
  own : Fin 8
  mu : ℕ

def cz (B : Box8) (m : Fin 8) (c : Fin 2) : ℤ := (cenN B (idx m c) : ℤ)

/-- Sparse coefficient vector with entries at two facilities. -/
def coef2 (a b : Fin 8) (ax ay bx bY : ℤ) (i : Fin 16) : ℤ :=
  (if i = idx a 0 then ax else 0) + (if i = idx a 1 then ay else 0) +
  (if i = idx b 0 then bx else 0) + (if i = idx b 1 then bY else 0)

def coef3 (a b c : Fin 8) (ax ay bx bY cx cy : ℤ) (i : Fin 16) : ℤ :=
  coef2 a b ax ay bx bY i + (if i = idx c 0 then cx else 0) + (if i = idx c 1 then cy else 0)

def zero16 : Fin 16 → ℤ := fun _ => 0

/-- Witness data `(V, A)` of a contact for the box `B` (any values are sound;
    these approximate the vertex at the box center and its Jacobian). -/
def wit (B : Box8) (ct : Contact) : (Fin 2 → ℤ) × (Fin 2 → Fin 16 → ℤ) :=
  let S : ℤ := SA
  let Uz : ℤ := UU
  match ct.kind with
  | 0 =>
    (![S * Uz * ((ct.side % 2 : ℕ) : ℤ), S * Uz * ((ct.side / 2 : ℕ) : ℤ)], fun _ => zero16)
  | 1 =>
    let xa := cz B ct.fa 0; let ya := cz B ct.fa 1; let xb := cz B ct.fb 0; let yb := cz B ct.fb 1
    let Y := Uz * (ct.side : ℤ)
    let num := (xb ^ 2 + (Y - yb) ^ 2) - (xa ^ 2 + (Y - ya) ^ 2)
    let den := 2 * (xb - xa)
    let q := den * (xb - xa)
    (![(S * num) / den, S * Y],
     ![coef2 ct.fa ct.fb ((S * (num - xa * den)) / q) ((S * (Y - ya) * den) / q)
          ((S * (xb * den - num)) / q) ((S * (yb - Y) * den) / q),
       zero16])
  | 2 =>
    let xa := cz B ct.fa 0; let ya := cz B ct.fa 1; let xb := cz B ct.fb 0; let yb := cz B ct.fb 1
    let X := Uz * (ct.side : ℤ)
    let num := (yb ^ 2 + (X - xb) ^ 2) - (ya ^ 2 + (X - xa) ^ 2)
    let den := 2 * (yb - ya)
    let q := den * (yb - ya)
    (![S * X, (S * num) / den],
     ![zero16,
       coef2 ct.fa ct.fb ((S * (X - xa) * den) / q) ((S * (num - ya * den)) / q)
          ((S * (xb - X) * den) / q) ((S * (yb * den - num)) / q)])
  | _ =>
    let xa := cz B ct.fa 0; let ya := cz B ct.fa 1; let xb := cz B ct.fb 0; let yb := cz B ct.fb 1
    let xc := cz B ct.fc 0; let yc := cz B ct.fc 1
    let m11 := xb - xa; let m12 := yb - ya; let m21 := xc - xa; let m22 := yc - ya
    let D := m11 * m22 - m12 * m21
    let R1 := xb ^ 2 + yb ^ 2 - xa ^ 2 - ya ^ 2
    let R2 := xc ^ 2 + yc ^ 2 - xa ^ 2 - ya ^ 2
    let Px := R1 * m22 - R2 * m12          -- p_x = Px / (2D)
    let Py := m11 * R2 - m21 * R1          -- p_y = Py / (2D)
    let D2 := 2 * D
    let E := D2 * D
    -- displacement of each facility from the vertex, scaled by 2D
    let ax := xa * D2 - Px; let ay := ya * D2 - Py
    let bx := xb * D2 - Px; let bY := yb * D2 - Py
    let cx := xc * D2 - Px; let cy := yc * D2 - Py
    (![(S * Px) / D2, (S * Py) / D2],
     ![coef3 ct.fa ct.fb ct.fc ((-(S * (m22 - m12) * ax)) / E) ((-(S * (m22 - m12) * ay)) / E)
          ((S * m22 * bx) / E) ((S * m22 * bY) / E) ((-(S * m12 * cx)) / E) ((-(S * m12 * cy)) / E),
       coef3 ct.fa ct.fb ct.fc ((-(S * (m11 - m21) * ax)) / E) ((-(S * (m11 - m21) * ay)) / E)
          ((-(S * m21 * bx)) / E) ((-(S * m21 * bY)) / E) ((S * m11 * cx) / E) ((S * m11 * cy) / E)])

def ctVal (W : Box8 → Contact → (Fin 2 → ℤ) × (Fin 2 → Fin 16 → ℤ)) (B : Box8) (ct : Contact) : ℤ :=
  (ct.mu : ℤ) * (CZ (W B ct).1 B ct.own - DeltaZ (W B ct).1 (W B ct).2 B ct.own)

def ctG (W : Box8 → Contact → (Fin 2 → ℤ) × (Fin 2 → Fin 16 → ℤ)) (B : Box8) (ct : Contact) (i : Fin 16) : ℤ :=
  (ct.mu : ℤ) * gZ (W B ct).1 (W B ct).2 B ct.own i

def leafG (W : Box8 → Contact → (Fin 2 → ℤ) × (Fin 2 → Fin 16 → ℤ)) (B : Box8) (cs : List Contact) (i : Fin 16) : ℤ := (cs.map (fun ct => ctG W B ct i)).sum

def leafVal (W : Box8 → Contact → (Fin 2 → ℤ) × (Fin 2 → Fin 16 → ℤ)) (B : Box8) (cs : List Contact) : ℤ :=
  (cs.map (ctVal W B)).sum - absW (leafG W B cs) B

def leafMu (cs : List Contact) : ℕ := (cs.map Contact.mu).sum

/-- The leaf test: every witness stays in the square, and the certified
    lower bound for `(Σ mu) (SA UU)² r²` exceeds `(Σ mu) (SA UU)² Tn/Td`. -/
def leafOK (W : Box8 → Contact → (Fin 2 → ℤ) × (Fin 2 → Fin 16 → ℤ)) (Tn Td : ℕ) (B : Box8) (cs : List Contact) : Bool :=
  cs.all (fun ct => inQ (W B ct).1 (W B ct).2 B) &&
  decide ((leafMu cs : ℤ) * ((SA : ℤ) * UU) ^ 2 * Tn < leafVal W B cs * Td)

/-- LEAF SOUNDNESS.  If `leafOK W Tn Td B cs`, no configuration in `B` covers
    the closed unit square with squared radius at most `Tn/Td`. -/
theorem leafOK_sound (W : Box8 → Contact → (Fin 2 → ℤ) × (Fin 2 → Fin 16 → ℤ)) (Tn Td : ℕ) (hTd : 0 < Td) (B : Box8) (cs : List Contact)
    (hok : leafOK W Tn Td B cs = true) (G : Fin 8 → RealPoint) (hG : ∀ m, zIn (B.get m) (G m))
    (r : ℝ) (hr : r ^ 2 ≤ (Tn : ℝ) / Td)
    (hcov : ∀ y : RealPoint, inUnitSquare y → ∃ m : Fin 8, sqDist y (G m) ≤ r ^ 2) : False := by
  unfold leafOK at hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hQ, hlt⟩ := hok
  have hd := disp_bound B G hG
  set Q : ℝ := ((SA : ℝ) * UU) ^ 2 * r ^ 2 with hQdef
  have hk : ∀ ct ∈ cs, (CZ (W B ct).1 B ct.own : ℝ) +
      ∑ i, (gZ (W B ct).1 (W B ct).2 B ct.own i : ℝ) * dsp B G i -
      (DeltaZ (W B ct).1 (W B ct).2 B ct.own : ℝ) ≤ Q := by
    intro ct hct
    exact contact_int (W B ct).1 (W B ct).2 B ct.own (hQ ct hct) G hG r hcov
  have hc := combine_list cs (fun ct => (ct.mu : ℝ)) (fun ct => (CZ (W B ct).1 B ct.own : ℝ))
    (fun ct => (DeltaZ (W B ct).1 (W B ct).2 B ct.own : ℝ))
    (fun ct i => (gZ (W B ct).1 (W B ct).2 B ct.own i : ℝ)) (dsp B G) Q
    (fun ct _ => Nat.cast_nonneg _) hk
  -- identify the real sums with the casts of the integer sums
  have e1 : (cs.map (fun ct => (ct.mu : ℝ) * ((CZ (W B ct).1 B ct.own : ℝ) -
      (DeltaZ (W B ct).1 (W B ct).2 B ct.own : ℝ)))).sum = (((cs.map (ctVal W B)).sum : ℤ) : ℝ) := by
    rw [Int.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro ct _
    simp [ctVal]
  have e2 : ∀ i, (cs.map (fun ct => (ct.mu : ℝ) * (gZ (W B ct).1 (W B ct).2 B ct.own i : ℝ))).sum =
      ((leafG W B cs i : ℤ) : ℝ) := by
    intro i
    unfold leafG
    rw [Int.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro ct _
    simp [ctG]
  have e3 : (cs.map (fun ct => (ct.mu : ℝ))).sum = ((leafMu cs : ℕ) : ℝ) := by
    unfold leafMu
    rw [Nat.cast_list_sum, List.map_map]
    rfl
  rw [e1, e3] at hc
  simp only [e2] at hc
  have hl := lin_lower (fun i => ((leafG W B cs i : ℤ) : ℝ)) (dsp B G) (fun i => (wdN B i : ℝ)) hd
  have hv : ((leafVal W B cs : ℤ) : ℝ) ≤ ((leafMu cs : ℕ) : ℝ) * Q := by
    unfold leafVal
    rw [Int.cast_sub, absW_cast]
    linarith
  -- compare with the threshold
  have hTdR : (0 : ℝ) < Td := by exact_mod_cast hTd
  have hlt' : ((leafMu cs : ℤ) : ℝ) * (((SA : ℤ) : ℝ) * ((UU : ℕ) : ℤ)) ^ 2 * ((Tn : ℕ) : ℝ) <
      ((leafVal W B cs : ℤ) : ℝ) * (Td : ℝ) := by exact_mod_cast hlt
  push_cast at hlt'
  have hμ0 : (0 : ℝ) ≤ (leafMu cs : ℝ) := Nat.cast_nonneg _
  have hr' : r ^ 2 * Td ≤ Tn := by rwa [le_div_iff₀ hTdR] at hr
  have hS : (0 : ℝ) ≤ ((SA : ℝ) * UU) ^ 2 := sq_nonneg _
  have h1 : ((leafVal W B cs : ℤ) : ℝ) * Td ≤ (leafMu cs : ℝ) * Q * Td :=
    mul_le_mul_of_nonneg_right hv hTdR.le
  have h2 : (leafMu cs : ℝ) * Q * Td ≤ (leafMu cs : ℝ) * ((SA : ℝ) * UU) ^ 2 * Tn := by
    rw [hQdef]
    have := mul_le_mul_of_nonneg_left hr' (mul_nonneg hμ0 hS)
    nlinarith [this]
  linarith

/-! ## Fast evaluation layer: signed integers as pairs of naturals

The kernel evaluates `Nat` primitives (`Nat.add`, `Nat.mul`, `Nat.sub`,
`Nat.ble`, ...) natively, but `Int` arithmetic only through definitional
unfolding.  The fast checker therefore represents a signed integer by a pair
`(p, n)` standing for `p - n`.  Every operation is proved to agree with the
corresponding operation on `ℤ`. -/

structure SZ where
  p : ℕ
  n : ℕ

namespace SZ

def val (x : SZ) : ℤ := (x.p : ℤ) - (x.n : ℤ)
def ofN (k : ℕ) : SZ := ⟨k, 0⟩
def neg (x : SZ) : SZ := ⟨x.n, x.p⟩
def add (x y : SZ) : SZ := ⟨Nat.add x.p y.p, Nat.add x.n y.n⟩
def sub (x y : SZ) : SZ := ⟨Nat.add x.p y.n, Nat.add x.n y.p⟩
def mul (x y : SZ) : SZ :=
  ⟨Nat.add (Nat.mul x.p y.p) (Nat.mul x.n y.n), Nat.add (Nat.mul x.p y.n) (Nat.mul x.n y.p)⟩
def smul (k : ℕ) (x : SZ) : SZ := ⟨Nat.mul k x.p, Nat.mul k x.n⟩
/-- Normal form (one component zero). -/
def nrm (x : SZ) : SZ := cond (Nat.ble x.n x.p) ⟨Nat.sub x.p x.n, 0⟩ ⟨0, Nat.sub x.n x.p⟩
/-- Absolute value, as a natural number. -/
def nabs (x : SZ) : ℕ := cond (Nat.ble x.n x.p) (Nat.sub x.p x.n) (Nat.sub x.n x.p)
def le (x y : SZ) : Bool := Nat.ble (Nat.add x.p y.n) (Nat.add y.p x.n)
def lt (x y : SZ) : Bool := Nat.blt (Nat.add x.p y.n) (Nat.add y.p x.n)
def max (x y : SZ) : SZ := cond (le x y) y x
/-- Division of normal forms, rounding toward zero (any value is sound). -/
def div (x y : SZ) : SZ :=
  let a := x.nrm
  let b := y.nrm
  ⟨Nat.add (Nat.div a.p b.p) (Nat.div a.n b.n), Nat.add (Nat.div a.p b.n) (Nat.div a.n b.p)⟩

@[simp] theorem val_ofN (k : ℕ) : (ofN k).val = k := by simp [val, ofN]
@[simp] theorem val_neg (x : SZ) : (neg x).val = -x.val := by simp [val, neg]
@[simp] theorem val_add (x y : SZ) : (add x y).val = x.val + y.val := by
  simp [val, add]; ring
@[simp] theorem val_sub (x y : SZ) : (sub x y).val = x.val - y.val := by
  simp [val, sub]; ring
@[simp] theorem val_mul (x y : SZ) : (mul x y).val = x.val * y.val := by
  simp [val, mul]; ring
@[simp] theorem val_smul (k : ℕ) (x : SZ) : (smul k x).val = k * x.val := by
  simp [val, smul]; ring
theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hc
  have hc' : a ≤ b := Nat.le_of_not_lt hc
  have := Nat.ble_eq_true_of_le hc'
  rw [this] at h
  exact Bool.noConfusion h

theorem ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

@[simp] theorem val_nrm (x : SZ) : (nrm x).val = x.val := by
  unfold nrm val
  cases h : Nat.ble x.n x.p
  · have := ble_false h
    simp only [Bool.cond_false, Nat.sub_eq]
    push_cast [Nat.cast_sub this.le]
    ring
  · have := ble_true h
    simp only [Bool.cond_true, Nat.sub_eq]
    push_cast [Nat.cast_sub this]
    ring
theorem nabs_eq (x : SZ) : ((nabs x : ℕ) : ℤ) = |x.val| := by
  unfold nabs val
  cases h : Nat.ble x.n x.p
  · have := ble_false h
    simp only [Bool.cond_false, Nat.sub_eq]
    rw [abs_of_neg (by omega)]
    push_cast [Nat.cast_sub this.le]
    ring
  · have := ble_true h
    simp only [Bool.cond_true, Nat.sub_eq]
    rw [abs_of_nonneg (by omega)]
    push_cast [Nat.cast_sub this]
    ring
theorem le_iff (x y : SZ) : le x y = true ↔ x.val ≤ y.val := by
  unfold le val
  rw [Nat.ble_eq]
  simp only [Nat.add_eq]
  omega
theorem lt_iff (x y : SZ) : lt x y = true ↔ x.val < y.val := by
  unfold lt val
  rw [Nat.blt_eq]
  simp only [Nat.add_eq]
  omega
@[simp] theorem val_max (x y : SZ) : (max x y).val = Max.max x.val y.val := by
  unfold max
  cases h : le x y
  · have : ¬ x.val ≤ y.val := by rw [← le_iff]; simp [h]
    simp only [Bool.cond_false]
    rw [max_eq_left (by omega)]
  · have : x.val ≤ y.val := (le_iff x y).mp h
    simp only [Bool.cond_true]
    rw [max_eq_right this]

end SZ

/-! ## Fast vectors -/

structure W16 where
  w0 : ℕ
  w1 : ℕ
  w2 : ℕ
  w3 : ℕ
  w4 : ℕ
  w5 : ℕ
  w6 : ℕ
  w7 : ℕ
  w8 : ℕ
  w9 : ℕ
  w10 : ℕ
  w11 : ℕ
  w12 : ℕ
  w13 : ℕ
  w14 : ℕ
  w15 : ℕ

def W16.get (v : W16) : Fin 16 → ℕ
  | ⟨0, _⟩ => v.w0
  | ⟨1, _⟩ => v.w1
  | ⟨2, _⟩ => v.w2
  | ⟨3, _⟩ => v.w3
  | ⟨4, _⟩ => v.w4
  | ⟨5, _⟩ => v.w5
  | ⟨6, _⟩ => v.w6
  | ⟨7, _⟩ => v.w7
  | ⟨8, _⟩ => v.w8
  | ⟨9, _⟩ => v.w9
  | ⟨10, _⟩ => v.w10
  | ⟨11, _⟩ => v.w11
  | ⟨12, _⟩ => v.w12
  | ⟨13, _⟩ => v.w13
  | ⟨14, _⟩ => v.w14
  | ⟨_ + 15, _⟩ => v.w15

structure V16 where
  e0 : SZ
  e1 : SZ
  e2 : SZ
  e3 : SZ
  e4 : SZ
  e5 : SZ
  e6 : SZ
  e7 : SZ
  e8 : SZ
  e9 : SZ
  e10 : SZ
  e11 : SZ
  e12 : SZ
  e13 : SZ
  e14 : SZ
  e15 : SZ

def V16.get (v : V16) : Fin 16 → SZ
  | ⟨0, _⟩ => v.e0
  | ⟨1, _⟩ => v.e1
  | ⟨2, _⟩ => v.e2
  | ⟨3, _⟩ => v.e3
  | ⟨4, _⟩ => v.e4
  | ⟨5, _⟩ => v.e5
  | ⟨6, _⟩ => v.e6
  | ⟨7, _⟩ => v.e7
  | ⟨8, _⟩ => v.e8
  | ⟨9, _⟩ => v.e9
  | ⟨10, _⟩ => v.e10
  | ⟨11, _⟩ => v.e11
  | ⟨12, _⟩ => v.e12
  | ⟨13, _⟩ => v.e13
  | ⟨14, _⟩ => v.e14
  | ⟨_ + 15, _⟩ => v.e15

def V16.zero : V16 := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- Add `x` at position `k`. -/
def V16.addAt (v : V16) (k : ℕ) (x : SZ) : V16 :=
  ⟨cond (Nat.beq 0 k) (v.e0.add x) v.e0,
   cond (Nat.beq 1 k) (v.e1.add x) v.e1,
   cond (Nat.beq 2 k) (v.e2.add x) v.e2,
   cond (Nat.beq 3 k) (v.e3.add x) v.e3,
   cond (Nat.beq 4 k) (v.e4.add x) v.e4,
   cond (Nat.beq 5 k) (v.e5.add x) v.e5,
   cond (Nat.beq 6 k) (v.e6.add x) v.e6,
   cond (Nat.beq 7 k) (v.e7.add x) v.e7,
   cond (Nat.beq 8 k) (v.e8.add x) v.e8,
   cond (Nat.beq 9 k) (v.e9.add x) v.e9,
   cond (Nat.beq 10 k) (v.e10.add x) v.e10,
   cond (Nat.beq 11 k) (v.e11.add x) v.e11,
   cond (Nat.beq 12 k) (v.e12.add x) v.e12,
   cond (Nat.beq 13 k) (v.e13.add x) v.e13,
   cond (Nat.beq 14 k) (v.e14.add x) v.e14,
   cond (Nat.beq 15 k) (v.e15.add x) v.e15⟩

/-- `a • u + b • v`. -/
def V16.lin2 (a : SZ) (u : V16) (b : SZ) (v : V16) : V16 :=
  ⟨(a.mul u.e0).add (b.mul v.e0),
   (a.mul u.e1).add (b.mul v.e1),
   (a.mul u.e2).add (b.mul v.e2),
   (a.mul u.e3).add (b.mul v.e3),
   (a.mul u.e4).add (b.mul v.e4),
   (a.mul u.e5).add (b.mul v.e5),
   (a.mul u.e6).add (b.mul v.e6),
   (a.mul u.e7).add (b.mul v.e7),
   (a.mul u.e8).add (b.mul v.e8),
   (a.mul u.e9).add (b.mul v.e9),
   (a.mul u.e10).add (b.mul v.e10),
   (a.mul u.e11).add (b.mul v.e11),
   (a.mul u.e12).add (b.mul v.e12),
   (a.mul u.e13).add (b.mul v.e13),
   (a.mul u.e14).add (b.mul v.e14),
   (a.mul u.e15).add (b.mul v.e15)⟩

def V16.sub (u v : V16) : V16 :=
  ⟨u.e0.sub v.e0, u.e1.sub v.e1, u.e2.sub v.e2, u.e3.sub v.e3, u.e4.sub v.e4, u.e5.sub v.e5, u.e6.sub v.e6, u.e7.sub v.e7, u.e8.sub v.e8, u.e9.sub v.e9, u.e10.sub v.e10, u.e11.sub v.e11, u.e12.sub v.e12, u.e13.sub v.e13, u.e14.sub v.e14, u.e15.sub v.e15⟩

/-- `acc + k • v`. -/
def V16.smulAdd (acc : V16) (k : ℕ) (v : V16) : V16 :=
  ⟨acc.e0.add (v.e0.smul k),
   acc.e1.add (v.e1.smul k),
   acc.e2.add (v.e2.smul k),
   acc.e3.add (v.e3.smul k),
   acc.e4.add (v.e4.smul k),
   acc.e5.add (v.e5.smul k),
   acc.e6.add (v.e6.smul k),
   acc.e7.add (v.e7.smul k),
   acc.e8.add (v.e8.smul k),
   acc.e9.add (v.e9.smul k),
   acc.e10.add (v.e10.smul k),
   acc.e11.add (v.e11.smul k),
   acc.e12.add (v.e12.smul k),
   acc.e13.add (v.e13.smul k),
   acc.e14.add (v.e14.smul k),
   acc.e15.add (v.e15.smul k)⟩

/-- `Σ |v i| * w i`. -/
def V16.absW (v : V16) (w : W16) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul v.e0.nabs w.w0) (Nat.mul v.e1.nabs w.w1)) (Nat.mul v.e2.nabs w.w2)) (Nat.mul v.e3.nabs w.w3)) (Nat.mul v.e4.nabs w.w4)) (Nat.mul v.e5.nabs w.w5)) (Nat.mul v.e6.nabs w.w6)) (Nat.mul v.e7.nabs w.w7)) (Nat.mul v.e8.nabs w.w8)) (Nat.mul v.e9.nabs w.w9)) (Nat.mul v.e10.nabs w.w10)) (Nat.mul v.e11.nabs w.w11)) (Nat.mul v.e12.nabs w.w12)) (Nat.mul v.e13.nabs w.w13)) (Nat.mul v.e14.nabs w.w14)) (Nat.mul v.e15.nabs w.w15)

theorem cond_beq_val (j k : ℕ) (e x : SZ) :
    (cond (Nat.beq j k) (e.add x) e).val = e.val + (if j = k then x.val else 0) := by
  by_cases h : j = k
  · subst h
    simp
  · have h' : Nat.beq j k = false := by
      cases hb : Nat.beq j k
      · rfl
      · rw [Nat.beq_eq] at hb; exact absurd hb h
    simp [h', h]

theorem V16.get_addAt (v : V16) (k : ℕ) (x : SZ) (i : Fin 16) :
    ((v.addAt k x).get i).val = (v.get i).val + (if i.val = k then x.val else 0) := by
  fin_cases i <;> simp only [V16.addAt, V16.get] <;> exact cond_beq_val _ _ _ _

theorem V16.get_lin2 (a : SZ) (u : V16) (b : SZ) (v : V16) (i : Fin 16) :
    ((V16.lin2 a u b v).get i).val = a.val * (u.get i).val + b.val * (v.get i).val := by
  fin_cases i <;> simp [V16.lin2, V16.get]

theorem V16.get_sub (u v : V16) (i : Fin 16) :
    ((u.sub v).get i).val = (u.get i).val - (v.get i).val := by
  fin_cases i <;> simp [V16.sub, V16.get]

theorem V16.get_smulAdd (acc : V16) (k : ℕ) (v : V16) (i : Fin 16) :
    ((acc.smulAdd k v).get i).val = (acc.get i).val + k * (v.get i).val := by
  fin_cases i <;> simp [V16.smulAdd, V16.get]

theorem V16.get_zero (i : Fin 16) : (V16.zero.get i).val = 0 := by
  fin_cases i <;> simp [V16.zero, V16.get, SZ.val]

theorem V16.absW_eq (v : V16) (w : W16) :
    ((v.absW w : ℕ) : ℤ) = sum16 (fun i => |(v.get i).val| * (w.get i : ℤ)) := by
  simp only [V16.absW, sum16, Nat.add_eq, Nat.mul_eq]
  push_cast
  simp only [SZ.nabs_eq]
  rfl

/-- Box center and half-width vectors. -/
def cenW (B : Box8) : W16 :=
  ⟨Nat.add B.b0.x0 B.b0.x1, Nat.add B.b0.y0 B.b0.y1, Nat.add B.b1.x0 B.b1.x1, Nat.add B.b1.y0 B.b1.y1, Nat.add B.b2.x0 B.b2.x1, Nat.add B.b2.y0 B.b2.y1, Nat.add B.b3.x0 B.b3.x1, Nat.add B.b3.y0 B.b3.y1, Nat.add B.b4.x0 B.b4.x1, Nat.add B.b4.y0 B.b4.y1, Nat.add B.b5.x0 B.b5.x1, Nat.add B.b5.y0 B.b5.y1, Nat.add B.b6.x0 B.b6.x1, Nat.add B.b6.y0 B.b6.y1, Nat.add B.b7.x0 B.b7.x1, Nat.add B.b7.y0 B.b7.y1⟩

def wdW (B : Box8) : W16 :=
  ⟨Nat.sub B.b0.x1 B.b0.x0, Nat.sub B.b0.y1 B.b0.y0, Nat.sub B.b1.x1 B.b1.x0, Nat.sub B.b1.y1 B.b1.y0, Nat.sub B.b2.x1 B.b2.x0, Nat.sub B.b2.y1 B.b2.y0, Nat.sub B.b3.x1 B.b3.x0, Nat.sub B.b3.y1 B.b3.y0, Nat.sub B.b4.x1 B.b4.x0, Nat.sub B.b4.y1 B.b4.y0, Nat.sub B.b5.x1 B.b5.x0, Nat.sub B.b5.y1 B.b5.y0, Nat.sub B.b6.x1 B.b6.x0, Nat.sub B.b6.y1 B.b6.y0, Nat.sub B.b7.x1 B.b7.x0, Nat.sub B.b7.y1 B.b7.y0⟩

theorem cenW_get (B : Box8) (i : Fin 16) : (cenW B).get i = cenN B i := by
  fin_cases i <;> rfl

theorem wdW_get (B : Box8) (i : Fin 16) : (wdW B).get i = wdN B i := by
  fin_cases i <;> rfl

/-! ## Fast witness computation (untrusted values) -/

structure WitF where
  v0 : SZ
  v1 : SZ
  a0 : V16
  a1 : V16

/-- Coordinate `2 m + c` of a natural-number vector, as a signed value. -/
def cS (cen : W16) (m : Fin 8) (c : Fin 2) : SZ := SZ.ofN (cen.get (idx m c))

def witF (cen : W16) (ct : Contact) : WitF :=
  match ct.kind with
  | 0 =>
    ⟨SZ.ofN (Nat.mul (Nat.mul SA UU) (ct.side % 2)), SZ.ofN (Nat.mul (Nat.mul SA UU) (ct.side / 2)),
     V16.zero, V16.zero⟩
  | 1 =>
    let xa := cS cen ct.fa 0; let ya := cS cen ct.fa 1; let xb := cS cen ct.fb 0; let yb := cS cen ct.fb 1
    let Y := SZ.ofN (Nat.mul UU ct.side)
    let num := (((xb.mul xb).add ((Y.sub yb).mul (Y.sub yb))).sub
                ((xa.mul xa).add ((Y.sub ya).mul (Y.sub ya)))).nrm
    let dx := (xb.sub xa).nrm
    let den := dx.smul 2
    let q := (den.mul dx).nrm
    ⟨(num.smul SA).div den, Y.smul SA,
     (((V16.zero.addAt (2 * ct.fa.val) (((num.sub (xa.mul den)).smul SA).div q)).addAt
        (2 * ct.fa.val + 1) ((((Y.sub ya).mul den).smul SA).div q)).addAt
        (2 * ct.fb.val) ((((xb.mul den).sub num).smul SA).div q)).addAt
        (2 * ct.fb.val + 1) ((((yb.sub Y).mul den).smul SA).div q),
     V16.zero⟩
  | 2 =>
    let xa := cS cen ct.fa 0; let ya := cS cen ct.fa 1; let xb := cS cen ct.fb 0; let yb := cS cen ct.fb 1
    let X := SZ.ofN (Nat.mul UU ct.side)
    let num := (((yb.mul yb).add ((X.sub xb).mul (X.sub xb))).sub
                ((ya.mul ya).add ((X.sub xa).mul (X.sub xa)))).nrm
    let dy := (yb.sub ya).nrm
    let den := dy.smul 2
    let q := (den.mul dy).nrm
    ⟨X.smul SA, (num.smul SA).div den, V16.zero,
     (((V16.zero.addAt (2 * ct.fa.val) ((((X.sub xa).mul den).smul SA).div q)).addAt
        (2 * ct.fa.val + 1) (((num.sub (ya.mul den)).smul SA).div q)).addAt
        (2 * ct.fb.val) ((((xb.sub X).mul den).smul SA).div q)).addAt
        (2 * ct.fb.val + 1) ((((yb.mul den).sub num).smul SA).div q)⟩
  | _ =>
    let xa := cS cen ct.fa 0; let ya := cS cen ct.fa 1; let xb := cS cen ct.fb 0; let yb := cS cen ct.fb 1
    let xc := cS cen ct.fc 0; let yc := cS cen ct.fc 1
    let m11 := (xb.sub xa).nrm; let m12 := (yb.sub ya).nrm
    let m21 := (xc.sub xa).nrm; let m22 := (yc.sub ya).nrm
    let D := ((m11.mul m22).sub (m12.mul m21)).nrm
    let R1 := (((xb.mul xb).add (yb.mul yb)).sub ((xa.mul xa).add (ya.mul ya))).nrm
    let R2 := (((xc.mul xc).add (yc.mul yc)).sub ((xa.mul xa).add (ya.mul ya))).nrm
    let Px := ((R1.mul m22).sub (R2.mul m12)).nrm
    let Py := ((m11.mul R2).sub (m21.mul R1)).nrm
    let D2 := D.smul 2
    let E := (D2.mul D).nrm
    let ax := ((xa.mul D2).sub Px).nrm; let ay := ((ya.mul D2).sub Py).nrm
    let bx := ((xb.mul D2).sub Px).nrm; let bY := ((yb.mul D2).sub Py).nrm
    let cx := ((xc.mul D2).sub Px).nrm; let cy := ((yc.mul D2).sub Py).nrm
    let ua := (m22.sub m12).nrm; let va := (m11.sub m21).nrm
    ⟨(Px.smul SA).div D2, (Py.smul SA).div D2,
     (((((V16.zero.addAt (2 * ct.fa.val) (((ua.mul ax).smul SA).neg.div E)).addAt
        (2 * ct.fa.val + 1) (((ua.mul ay).smul SA).neg.div E)).addAt
        (2 * ct.fb.val) (((m22.mul bx).smul SA).div E)).addAt
        (2 * ct.fb.val + 1) (((m22.mul bY).smul SA).div E)).addAt
        (2 * ct.fc.val) (((m12.mul cx).smul SA).neg.div E)).addAt
        (2 * ct.fc.val + 1) (((m12.mul cy).smul SA).neg.div E),
     (((((V16.zero.addAt (2 * ct.fa.val) (((va.mul ax).smul SA).neg.div E)).addAt
        (2 * ct.fa.val + 1) (((va.mul ay).smul SA).neg.div E)).addAt
        (2 * ct.fb.val) (((m21.mul bx).smul SA).neg.div E)).addAt
        (2 * ct.fb.val + 1) (((m21.mul bY).smul SA).neg.div E)).addAt
        (2 * ct.fc.val) (((m11.mul cx).smul SA).div E)).addAt
        (2 * ct.fc.val + 1) (((m11.mul cy).smul SA).div E)⟩

/-- The integer witness read off from the fast witness. -/
def WitF.V (w : WitF) (c : Fin 2) : ℤ := if c = 0 then w.v0.val else w.v1.val
def WitF.A (w : WitF) (c : Fin 2) (i : Fin 16) : ℤ := if c = 0 then (w.a0.get i).val else (w.a1.get i).val
def WitF.row (w : WitF) (c : Fin 2) : V16 := if c = 0 then w.a0 else w.a1
def WitF.vs (w : WitF) (c : Fin 2) : SZ := if c = 0 then w.v0 else w.v1

/-- The witness function used by the fast checker, as an input to the spec. -/
def Wfast (B : Box8) (ct : Contact) : (Fin 2 → ℤ) × (Fin 2 → Fin 16 → ℤ) :=
  ((witF (cenW B) ct).V, (witF (cenW B) ct).A)

/-! ## Fast per-contact evaluation -/

def alF (w : WitF) (cen : W16) (m : Fin 8) (c : Fin 2) : SZ :=
  (w.vs c).sub (SZ.ofN (Nat.mul SA (cen.get (idx m c))))

def CF (w : WitF) (cen : W16) (m : Fin 8) : ℕ :=
  Nat.add (Nat.mul (alF w cen m 0).nabs (alF w cen m 0).nabs) (Nat.mul (alF w cen m 1).nabs (alF w cen m 1).nabs)

def gF (w : WitF) (cen : W16) (m : Fin 8) : V16 :=
  ((V16.lin2 ((alF w cen m 0).smul 2) w.a0 ((alF w cen m 1).smul 2) w.a1).addAt (2 * m.val)
      ((alF w cen m 0).smul (Nat.mul 2 SA)).neg).addAt (2 * m.val + 1)
      ((alF w cen m 1).smul (Nat.mul 2 SA)).neg

def gapF (w : WitF) (cen wd : W16) (m : Fin 8) (c : Fin 2) : ℕ :=
  Nat.sub (alF w cen m c).nabs (Nat.add ((w.row c).absW wd) (Nat.mul SA (wd.get (idx m c))))

def farF (w : WitF) (cen wd : W16) (o m : Fin 8) : Bool :=
  Nat.ble (Nat.add (CF w cen o) ((gF w cen o).absW wd))
    (Nat.add (Nat.mul (gapF w cen wd m 0) (gapF w cen wd m 0)) (Nat.mul (gapF w cen wd m 1) (gapF w cen wd m 1)))

def shortF (w : WitF) (cen wd : W16) (o m : Fin 8) : SZ :=
  ((SZ.ofN (CF w cen o)).sub (SZ.ofN (CF w cen m))).add (SZ.ofN (((gF w cen o).sub (gF w cen m)).absW wd))

def facDF (w : WitF) (cen wd : W16) (o m : Fin 8) : SZ :=
  cond (Nat.beq m.val o.val) ⟨0, 0⟩ (cond (farF w cen wd o m) ⟨0, 0⟩ (shortF w cen wd o m))

def DeltaF (w : WitF) (cen wd : W16) (o : Fin 8) : SZ :=
  SZ.max (SZ.max (SZ.max (facDF w cen wd o 0) (facDF w cen wd o 1)) (SZ.max (facDF w cen wd o 2) (facDF w cen wd o 3))) (SZ.max (SZ.max (facDF w cen wd o 4) (facDF w cen wd o 5)) (SZ.max (facDF w cen wd o 6) (facDF w cen wd o 7)))

def inQF (w : WitF) (wd : W16) : Bool :=
  SZ.le (SZ.ofN (w.a0.absW wd)) w.v0 && SZ.le (w.v0.add (SZ.ofN (w.a0.absW wd))) (SZ.ofN (Nat.mul SA UU)) &&
  SZ.le (SZ.ofN (w.a1.absW wd)) w.v1 && SZ.le (w.v1.add (SZ.ofN (w.a1.absW wd))) (SZ.ofN (Nat.mul SA UU))

/-! ## Fast leaf evaluation -/

structure Acc where
  ok : Bool
  tot : SZ
  g : V16
  mu : ℕ

def stepF (cen wd : W16) (acc : Acc) (ct : Contact) : Acc :=
  let w := witF cen ct
  ⟨acc.ok && inQF w wd,
   acc.tot.add (((SZ.ofN (CF w cen ct.own)).sub (DeltaF w cen wd ct.own)).smul ct.mu),
   acc.g.smulAdd ct.mu (gF w cen ct.own),
   Nat.add acc.mu ct.mu⟩

def leafF (Tn Td : ℕ) (B : Box8) (cs : List Contact) : Bool :=
  let cen := cenW B
  let wd := wdW B
  let acc := cs.foldl (stepF cen wd) ⟨true, ⟨0, 0⟩, V16.zero, 0⟩
  acc.ok && SZ.lt (SZ.ofN (Nat.mul (Nat.mul acc.mu (Nat.mul (Nat.mul SA UU) (Nat.mul SA UU))) Tn))
    ((acc.tot.sub (SZ.ofN (acc.g.absW wd))).smul Td)

/-! ## The fast checker computes the spec quantities -/

section Bridge

variable (B : Box8) (ct : Contact)

theorem natsub_cast (a b : ℕ) : ((Nat.sub a b : ℕ) : ℤ) = max 0 ((a : ℤ) - b) := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq, Nat.sub_eq_zero_of_le h]; simp; omega
  · rw [Nat.sub_eq, Nat.cast_sub h]; rw [max_eq_right (by omega)]

theorem WitF.V_eq (w : WitF) (c : Fin 2) : w.V c = (w.vs c).val := by
  fin_cases c <;> simp [WitF.V, WitF.vs]

theorem WitF.A_eq (w : WitF) (c : Fin 2) (i : Fin 16) : w.A c i = ((w.row c).get i).val := by
  fin_cases c <;> simp [WitF.A, WitF.row]

theorem alpha_eq (w : WitF) (m : Fin 8) (c : Fin 2) :
    alphaZ w.V B m c = (alF w (cenW B) m c).val := by
  simp [alphaZ, alF, WitF.V_eq, cenW_get]

theorem CZ_eq (w : WitF) (m : Fin 8) : CZ w.V B m = (CF w (cenW B) m : ℤ) := by
  unfold CZ CF
  simp only [Nat.add_eq, Nat.mul_eq]
  push_cast
  rw [SZ.nabs_eq, SZ.nabs_eq, alpha_eq, alpha_eq]
  simp only [abs_mul_abs_self]
  ring

theorem idx_iff (i : Fin 16) (m : Fin 8) (c : Fin 2) : i = idx m c ↔ i.val = 2 * m.val + c.val := by
  constructor
  · intro h; subst h; rfl
  · intro h; exact Fin.ext h

theorem gZ_eq (w : WitF) (m : Fin 8) (i : Fin 16) :
    gZ w.V w.A B m i = ((gF w (cenW B) m).get i).val := by
  unfold gZ gF LamZ
  rw [V16.get_addAt, V16.get_addAt, V16.get_lin2]
  rw [alpha_eq, alpha_eq, WitF.A_eq, WitF.A_eq]
  simp only [WitF.row, Fin.isValue, ite_true, one_ne_zero, ite_false, SZ.val_smul, SZ.val_neg,
    Nat.mul_eq, idx_iff, Fin.val_zero, Fin.val_one, add_zero]
  split_ifs <;> push_cast <;> ring

theorem absW_eq_fast (v : V16) (f : Fin 16 → ℤ) (hf : ∀ i, f i = (v.get i).val) :
    absW f B = (v.absW (wdW B) : ℤ) := by
  rw [V16.absW_eq]
  unfold absW
  congr 1
  funext i
  rw [hf, wdW_get]

theorem gapZ_eq (w : WitF) (m : Fin 8) (c : Fin 2) :
    gapZ w.V w.A B m c = (gapF w (cenW B) (wdW B) m c : ℤ) := by
  unfold gapZ gapF
  rw [natsub_cast, SZ.nabs_eq, ← alpha_eq]
  rw [absW_eq_fast B (w.row c) (w.A c) (fun i => WitF.A_eq w c i)]
  simp [Nat.add_eq, Nat.mul_eq, wdW_get]

theorem absg_eq (w : WitF) (m : Fin 8) :
    absW (gZ w.V w.A B m) B = ((gF w (cenW B) m).absW (wdW B) : ℤ) :=
  absW_eq_fast B _ _ (fun i => gZ_eq B w m i)

theorem decide_le_cast (a b c d : ℕ) :
    decide ((a : ℤ) + b ≤ (c : ℤ) ^ 2 + (d : ℤ) ^ 2) =
      Nat.ble (Nat.add a b) (Nat.add (Nat.mul c c) (Nat.mul d d)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq, Nat.add_eq, Nat.add_eq, Nat.mul_eq, Nat.mul_eq]
  constructor
  · intro h
    have : ((a + b : ℕ) : ℤ) ≤ ((c * c + d * d : ℕ) : ℤ) := by push_cast; nlinarith
    exact_mod_cast this
  · intro h
    have := (Nat.cast_le (α := ℤ)).mpr h
    push_cast at this
    nlinarith

theorem farOK_eq (w : WitF) (o m : Fin 8) :
    farOK w.V w.A B o m = farF w (cenW B) (wdW B) o m := by
  unfold farOK farF
  rw [CZ_eq, absg_eq, gapZ_eq, gapZ_eq]
  exact decide_le_cast _ _ _ _

theorem shortZ_eq (w : WitF) (o m : Fin 8) :
    shortZ w.V w.A B o m = (shortF w (cenW B) (wdW B) o m).val := by
  unfold shortZ shortF
  rw [CZ_eq, CZ_eq]
  rw [absW_eq_fast B ((gF w (cenW B) o).sub (gF w (cenW B) m)) (fun i => gZ w.V w.A B o i - gZ w.V w.A B m i)
    (fun i => by rw [V16.get_sub, gZ_eq, gZ_eq])]
  simp

theorem facD_eq (w : WitF) (o m : Fin 8) :
    facD w.V w.A B o m = (facDF w (cenW B) (wdW B) o m).val := by
  unfold facD facDF
  by_cases h : m = o
  · subst h
    simp [SZ.val]
  · have : Nat.beq m.val o.val = false := by
      cases hb : Nat.beq m.val o.val
      · rfl
      · rw [Nat.beq_eq] at hb; exact absurd (Fin.ext hb) h
    simp only [h, ite_false, this, Bool.cond_false]
    rw [farOK_eq]
    cases farF w (cenW B) (wdW B) o m
    · simp [shortZ_eq]
    · simp [SZ.val]

theorem DeltaZ_eq (w : WitF) (o : Fin 8) :
    DeltaZ w.V w.A B o = (DeltaF w (cenW B) (wdW B) o).val := by
  unfold DeltaZ DeltaF
  simp only [SZ.val_max, facD_eq]

theorem SZ.le_eq_decide (x y : SZ) : SZ.le x y = decide (x.val ≤ y.val) := by
  cases h : SZ.le x y
  · have : ¬ x.val ≤ y.val := by rw [← SZ.le_iff]; simp [h]
    simp [this]
  · have : x.val ≤ y.val := (SZ.le_iff x y).mp h
    simp [this]

theorem inQ_eq (w : WitF) : inQ w.V w.A B = inQF w (wdW B) := by
  unfold inQ inQF
  rw [absW_eq_fast B w.a0 (w.A 0) (fun i => by simp [WitF.A]),
      absW_eq_fast B w.a1 (w.A 1) (fun i => by simp [WitF.A])]
  have e0 : w.V 0 = w.v0.val := by simp [WitF.V]
  have e1 : w.V 1 = w.v1.val := by simp [WitF.V]
  rw [e0, e1]
  simp only [SZ.le_eq_decide, SZ.val_ofN, SZ.val_add, Nat.mul_eq, sub_nonneg, Nat.cast_mul]

end Bridge

/-! ## The fast leaf check implies the spec leaf check -/

theorem foldl_inv (cen wd : W16) (cs : List Contact) (acc0 : Acc) :
    (cs.foldl (stepF cen wd) acc0).ok = (acc0.ok && cs.all (fun ct => inQF (witF cen ct) wd)) ∧
    (cs.foldl (stepF cen wd) acc0).tot.val = acc0.tot.val +
      (cs.map (fun ct => (ct.mu : ℤ) * ((CF (witF cen ct) cen ct.own : ℤ) -
        (DeltaF (witF cen ct) cen wd ct.own).val))).sum ∧
    (∀ i, ((cs.foldl (stepF cen wd) acc0).g.get i).val = (acc0.g.get i).val +
      (cs.map (fun ct => (ct.mu : ℤ) * ((gF (witF cen ct) cen ct.own).get i).val)).sum) ∧
    (cs.foldl (stepF cen wd) acc0).mu = acc0.mu + (cs.map Contact.mu).sum := by
  induction cs generalizing acc0 with
  | nil => simp
  | cons ct t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (stepF cen wd acc0 ct)
    simp only [List.foldl_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1]; simp [stepF, Bool.and_assoc]
    · rw [h2]; simp [stepF]; ring
    · intro i; rw [h3 i]; simp [stepF, V16.get_smulAdd]; ring
    · rw [h4]; simp [stepF, Nat.add_eq]; ring

theorem leafF_imp (Tn Td : ℕ) (B : Box8) (cs : List Contact) (h : leafF Tn Td B cs = true) :
    leafOK Wfast Tn Td B cs = true := by
  unfold leafF at h
  obtain ⟨i1, i2, i3, i4⟩ := foldl_inv (cenW B) (wdW B) cs ⟨true, ⟨0, 0⟩, V16.zero, 0⟩
  simp only [Bool.and_eq_true] at h
  obtain ⟨hok, hlt⟩ := h
  rw [i1] at hok
  simp only [Bool.true_and, List.all_eq_true] at hok
  rw [SZ.lt_iff] at hlt
  simp only [SZ.val_ofN, SZ.val_smul, SZ.val_sub, Nat.mul_eq] at hlt
  -- the spec quantities
  have eVal : (cs.map (ctVal Wfast B)).sum =
      (cs.map (fun ct => (ct.mu : ℤ) * ((CF (witF (cenW B) ct) (cenW B) ct.own : ℤ) -
        (DeltaF (witF (cenW B) ct) (cenW B) (wdW B) ct.own).val))).sum := by
    congr 1
    apply List.map_congr_left
    intro ct _
    simp only [ctVal, Wfast]
    rw [CZ_eq, DeltaZ_eq]
  have eG : ∀ i, leafG Wfast B cs i =
      (cs.map (fun ct => (ct.mu : ℤ) * ((gF (witF (cenW B) ct) (cenW B) ct.own).get i).val)).sum := by
    intro i
    unfold leafG
    congr 1
    apply List.map_congr_left
    intro ct _
    simp only [ctG, Wfast]
    rw [gZ_eq]
  set acc := cs.foldl (stepF (cenW B) (wdW B)) ⟨true, ⟨0, 0⟩, V16.zero, 0⟩ with hacc
  have eAbs : absW (leafG Wfast B cs) B = (acc.g.absW (wdW B) : ℤ) := by
    apply absW_eq_fast
    intro i
    rw [eG, i3 i, V16.get_zero]
    ring
  have eMu : leafMu cs = acc.mu := by rw [i4]; simp [leafMu]
  have eTot : acc.tot.val = (cs.map (ctVal Wfast B)).sum := by
    rw [i2, eVal]; simp [SZ.val]
  unfold leafOK
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · intro ct hct
    simp only [Wfast]
    rw [inQ_eq]
    exact hok ct hct
  · unfold leafVal
    rw [eMu, eAbs, ← eTot]
    push_cast at hlt ⊢
    linarith

/-- FAST LEAF SOUNDNESS.  If the kernel-evaluated fast check passes, no
    configuration in the box covers the closed unit square with squared
    radius at most `Tn/Td`. -/
theorem leafF_sound (Tn Td : ℕ) (hTd : 0 < Td) (B : Box8) (cs : List Contact)
    (hok : leafF Tn Td B cs = true) (G : Fin 8 → RealPoint) (hG : ∀ m, zIn (B.get m) (G m))
    (r : ℝ) (hr : r ^ 2 ≤ (Tn : ℝ) / Td)
    (hcov : ∀ y : RealPoint, inUnitSquare y → ∃ m : Fin 8, sqDist y (G m) ≤ r ^ 2) : False :=
  leafOK_sound Wfast Tn Td hTd B cs (leafF_imp Tn Td B cs hok) G hG r hr hcov



/-! # Part III: goal-predicate branch-and-bound for localization

`Good Ln Ld Goal B`: every configuration in the box `B` whose first seven facilities cover the seven
anchors (`F k.castSucc` within `r` of `anchor k`) and which covers the closed unit square with radius `r`,
`Ld² r² ≤ Ln²`, satisfies `Goal`.  Exclusion leaves establish `Good` vacuously; contraction (including
anchor contraction) and splitting preserve it; a box inside a region already known to be good is good. -/

/-- The seven anchors, dyadic (scaled by `SC`). -/
def ancN : Fin 7 → ℕ × ℕ
  | ⟨0, _⟩ => (287655435, 0)
  | ⟨1, _⟩ => (1073741824, 786086389)
  | ⟨2, _⟩ => (0, 1073741824)
  | ⟨3, _⟩ => (1063541277, 6657199)
  | ⟨4, _⟩ => (575418243, 498323581)
  | ⟨5, _⟩ => (0, 498323581)
  | ⟨_ + 6, _⟩ => (575418243, 1073741824)

noncomputable def anchor (k : Fin 7) : RealPoint := ptN (ancN k).1 (ancN k).2

def Good (Ln Ld : ℕ) (Goal : (Fin 8 → RealPoint) → Prop) (B : Box8) : Prop :=
  ∀ F : Fin 8 → RealPoint, (∀ i, zIn (B.get i) (F i)) → ∀ r : ℝ,
    (Ld : ℝ) ^ 2 * r ^ 2 ≤ (Ln : ℝ) ^ 2 →
    (∀ k : Fin 7, sqDist (anchor k) (F k.castSucc) ≤ r ^ 2) →
    (∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 8, sqDist x (F i) ≤ r ^ 2) → Goal F

def rectSub (a b : NRect) : Bool :=
  Nat.ble b.x0 a.x0 && Nat.ble a.x1 b.x1 && Nat.ble b.y0 a.y0 && Nat.ble a.y1 b.y1

def boxSub (A B : Box8) : Bool :=
  rectSub A.b0 B.b0 && rectSub A.b1 B.b1 && rectSub A.b2 B.b2 && rectSub A.b3 B.b3 && rectSub A.b4 B.b4 && rectSub A.b5 B.b5 && rectSub A.b6 B.b6 && rectSub A.b7 B.b7

theorem rectSub_zIn (a b : NRect) (h : rectSub a b = true) (p : RealPoint) (hp : zIn a p) :
    zIn b p := by
  simp only [rectSub, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨p1, p2, p3, p4⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast h1) p1
  · exact le_trans p2 (by exact_mod_cast h2)
  · exact le_trans (by exact_mod_cast h3) p3
  · exact le_trans p4 (by exact_mod_cast h4)

theorem boxSub_get (A B : Box8) (h : boxSub A B = true) (i : Fin 8) :
    rectSub (A.get i) (B.get i) = true := by
  simp only [boxSub, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  fin_cases i <;> assumption

theorem good_mono (Ln Ld : ℕ) (Goal : (Fin 8 → RealPoint) → Prop) (A B : Box8)
    (h : boxSub A B = true) (hB : Good Ln Ld Goal B) : Good Ln Ld Goal A :=
  fun F hF r hr hanc hcov => hB F (fun i => rectSub_zIn _ _ (boxSub_get A B h i) (F i) (hF i)) r hr hanc hcov

/-- Facility box `b` lies farther than the threshold from anchor `k`. -/
def ancFar (T D : ℕ) (k : Fin 7) (b : NRect) : Bool := farN T D (ancN k).1 (ancN k).2 b

theorem ancFar_sound (Ln Ld : ℕ) (k : Fin 7) (b : NRect)
    (h : ancFar (Ln ^ 2 * SC ^ 2) (Ld ^ 2) k b = true) (f : RealPoint) (hf : zIn b f) (r : ℝ)
    (hr : (Ld : ℝ) ^ 2 * r ^ 2 ≤ (Ln : ℝ) ^ 2) (hd : sqDist (anchor k) f ≤ r ^ 2) : False := by
  have := farN_sound Ln Ld (ancN k).1 (ancN k).2 b h f hf r hr
  unfold anchor at hd
  linarith

inductive Ins3 where
  /-- an instruction of the exclusion engine (witness, empty, contraction, split) -/
  | I : Ins → Ins3
  /-- Lagrangian leaf with the given contacts -/
  | L : List Contact → Ins3
  /-- the box lies inside region `j` -/
  | R : ℕ → Ins3
  /-- facility `k`'s box is out of reach of anchor `k` -/
  | N : Fin 7 → Ins3
  /-- contraction of facility `k`'s box to the disk around anchor `k` -/
  | A : Fin 7 → NRect → Ins3

def regOK (regs : List Box8) (j : ℕ) (B : Box8) : Bool :=
  match regs[j]? with
  | some R => boxSub B R
  | none => false

/-- Stack machine; `T = Ln² SC²`, `D = Ld²`, `Tn = Ln²`, `Td = Ld²` precomputed. -/
def runG (T D Tn Td : ℕ) (regs : List Box8) : List Ins3 → List Box8 → Bool
  | [], stk => stk.isEmpty
  | _ :: _, [] => false
  | .I (.W px py) :: rest, B :: stk => inQN px py && allFar T D B px py && runG T D Tn Td regs rest stk
  | .I (.E i) :: rest, B :: stk => emptyN (B.get i) && runG T D Tn Td regs rest stk
  | .I (.C i px py nb) :: rest, B :: stk =>
      inQN px py && othersFar T D B i px py && conValid T D (B.get i) px py nb &&
        runG T D Tn Td regs rest (B.set i nb :: stk)
  | .I (.S i ax m) :: rest, B :: stk =>
      runG T D Tn Td regs rest (B.set i (lowerPart (B.get i) ax m) ::
        B.set i (upperPart (B.get i) ax m) :: stk)
  | .L cs :: rest, B :: stk => leafF Tn Td B cs && runG T D Tn Td regs rest stk
  | .R j :: rest, B :: stk => regOK regs j B && runG T D Tn Td regs rest stk
  | .N k :: rest, B :: stk => ancFar T D k (B.get k.castSucc) && runG T D Tn Td regs rest stk
  | .A k nb :: rest, B :: stk =>
      conValid T D (B.get k.castSucc) (ancN k).1 (ancN k).2 nb &&
        runG T D Tn Td regs rest (B.set k.castSucc nb :: stk)

theorem runG_sound (Ln Ld : ℕ) (hLd : 0 < Ld) (Goal : (Fin 8 → RealPoint) → Prop)
    (regs : List Box8) (hregs : ∀ R ∈ regs, Good Ln Ld Goal R) :
    ∀ (ins : List Ins3) (stk : List Box8),
      runG (Ln ^ 2 * SC ^ 2) (Ld ^ 2) (Ln ^ 2) (Ld ^ 2) regs ins stk = true →
      ∀ B ∈ stk, Good Ln Ld Goal B := by
  intro ins
  induction ins with
  | nil =>
      intro stk h B hB
      simp only [runG, List.isEmpty_iff] at h
      subst h
      simp at hB
  | cons I rest ih =>
      intro stk h
      cases stk with
      | nil => simp [runG] at h
      | cons B stk =>
        cases I with
        | R j =>
            simp only [runG, Bool.and_eq_true] at h
            obtain ⟨hx, hrest⟩ := h
            intro B' hB'
            rcases List.mem_cons.mp hB' with rfl | hB'
            · unfold regOK at hx
              cases hj : regs[j]? with
              | none => simp [hj] at hx
              | some R =>
                  simp only [hj] at hx
                  exact good_mono Ln Ld Goal B' R hx (hregs R (List.mem_of_getElem? hj))
            · exact ih stk hrest B' hB'
        | N k =>
            simp only [runG, Bool.and_eq_true] at h
            obtain ⟨hn, hrest⟩ := h
            intro B' hB'
            rcases List.mem_cons.mp hB' with rfl | hB'
            · intro F hF r hr hanc _
              exact (ancFar_sound Ln Ld k (B'.get k.castSucc) hn (F k.castSucc) (hF _) r hr (hanc k)).elim
            · exact ih stk hrest B' hB'
        | A k nb =>
            simp only [runG, Bool.and_eq_true] at h
            obtain ⟨hval, hrest⟩ := h
            have hnew := ih _ hrest
            intro B' hB'
            rcases List.mem_cons.mp hB' with rfl | hB'
            · intro F hF r hr hanc hcov
              have hk : sqDist (ptN (ancN k).1 (ancN k).2) (F k.castSucc) ≤ r ^ 2 := hanc k
              have hin := conValid_sound Ln Ld hLd (B'.get k.castSucc) _ _ nb hval (F k.castSucc) (hF _) r hr hk
              exact hnew _ List.mem_cons_self F (zIn_set B' _ nb F hF hin) r hr hanc hcov
            · exact hnew B' (List.mem_cons_of_mem _ hB')
        | L cs =>
            simp only [runG, Bool.and_eq_true] at h
            obtain ⟨hl, hrest⟩ := h
            intro B' hB'
            rcases List.mem_cons.mp hB' with rfl | hB'
            · intro F hF r hr _ hcov
              exfalso
              have hLdR : (0 : ℝ) < (Ld : ℝ) := by exact_mod_cast hLd
              have hr' : r ^ 2 ≤ ((Ln ^ 2 : ℕ) : ℝ) / ((Ld ^ 2 : ℕ) : ℝ) := by
                push_cast
                rw [le_div_iff₀ (by positivity)]
                linarith
              exact leafF_sound (Ln ^ 2) (Ld ^ 2) (by positivity) B' cs hl F hF r hr' hcov
            · exact ih stk hrest B' hB'
        | I I0 =>
          cases I0 with
          | W px py =>
              simp only [runG, Bool.and_eq_true] at h
              obtain ⟨⟨hq, hfar⟩, hrest⟩ := h
              intro B' hB'
              rcases List.mem_cons.mp hB' with rfl | hB'
              · intro F hF r hr _ hcov
                exfalso
                obtain ⟨i, hi⟩ := hcov _ (inQN_sound px py hq)
                have := allFar_sound Ln Ld B' px py hfar F hF r hr i
                linarith
              · exact ih stk hrest B' hB'
          | E i =>
              simp only [runG, Bool.and_eq_true] at h
              obtain ⟨he, hrest⟩ := h
              intro B' hB'
              rcases List.mem_cons.mp hB' with rfl | hB'
              · intro F hF r hr _ hcov
                exfalso
                obtain ⟨h0, h1, h2, h3⟩ := hF i
                simp only [emptyN, Bool.or_eq_true, Nat.blt_eq] at he
                rcases he with he | he
                · have : ((B'.get i).x1 : ℝ) < (B'.get i).x0 := by exact_mod_cast he
                  linarith
                · have : ((B'.get i).y1 : ℝ) < (B'.get i).y0 := by exact_mod_cast he
                  linarith
              · exact ih stk hrest B' hB'
          | C i px py nb =>
              simp only [runG, Bool.and_eq_true] at h
              obtain ⟨⟨⟨hq, hoth⟩, hval⟩, hrest⟩ := h
              have hnew := ih _ hrest
              intro B' hB'
              rcases List.mem_cons.mp hB' with rfl | hB'
              · intro F hF r hr hanc hcov
                obtain ⟨j, hj⟩ := hcov _ (inQN_sound px py hq)
                by_cases hji : j = i
                · subst hji
                  have hin := conValid_sound Ln Ld hLd (B'.get j) px py nb hval (F j) (hF j) r hr hj
                  exact hnew _ List.mem_cons_self F (zIn_set B' j nb F hF hin) r hr hanc hcov
                · exfalso
                  have hc := othersFar_sound _ _ B' i px py hoth j hji
                  have := farN_sound Ln Ld px py (B'.get j) hc (F j) (hF j) r hr
                  linarith
              · exact hnew B' (List.mem_cons_of_mem _ hB')
          | S i ax m =>
              simp only [runG] at h
              have hnew := ih _ h
              intro B' hB'
              rcases List.mem_cons.mp hB' with rfl | hB'
              · intro F hF r hr hanc hcov
                obtain ⟨h0, h1, h2, h3⟩ := hF i
                cases ax with
                | false =>
                    rcases le_total (SC * (F i).1) (m : ℝ) with hm | hm
                    · apply hnew _ List.mem_cons_self F _ r hr hanc hcov
                      exact zIn_set B' i _ F hF ⟨h0, hm, h2, h3⟩
                    · apply hnew _ (List.mem_cons_of_mem _ List.mem_cons_self) F _ r hr hanc hcov
                      exact zIn_set B' i _ F hF ⟨hm, h1, h2, h3⟩
                | true =>
                    rcases le_total (SC * (F i).2) (m : ℝ) with hm | hm
                    · apply hnew _ List.mem_cons_self F _ r hr hanc hcov
                      exact zIn_set B' i _ F hF ⟨h0, h1, h2, hm⟩
                    · apply hnew _ (List.mem_cons_of_mem _ List.mem_cons_self) F _ r hr hanc hcov
                      exact zIn_set B' i _ F hF ⟨h0, h1, hm, h3⟩
              · exact hnew B' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB'))

/-! ## Packed encoding of localization certificates

Tag (4 bits): 0 witness, 1 empty, 2 contraction, 3/4 split on x/y, 5 region, 6 anchor exclusion,
7 Lagrangian leaf, 8 anchor contraction.  Fields are 32-bit (`fld`) except facility and anchor indices
(3 bits).  A Lagrangian leaf stores its contact count (8 bits) and then 64 bits per contact: kind (2),
three facilities (3 each), side (2), owner (3), weight (48). -/

def fld3 (n off : ℕ) : ℕ := Nat.land (Nat.shiftRight n off) 7

def decC (n : ℕ) : Contact :=
  ⟨Nat.land n 3, fac (fld3 n 2), fac (fld3 n 5), fac (fld3 n 8), Nat.land (Nat.shiftRight n 11) 3,
   fac (fld3 n 13), Nat.shiftRight n 16⟩

def decL : ℕ → ℕ → List Contact
  | _, 0 => []
  | n, k + 1 => decC (Nat.land n 18446744073709551615) :: decL (Nat.shiftRight n 64) k

def decode3 (n : ℕ) : Ins3 :=
  match Nat.land n 15 with
  | 0 => .I (.W (fld n 4) (fld n 36))
  | 1 => .I (.E (fac (fld3 n 4)))
  | 2 => .I (.C (fac (fld3 n 4)) (fld n 7) (fld n 39) ⟨fld n 71, fld n 103, fld n 135, fld n 167⟩)
  | 3 => .I (.S (fac (fld3 n 4)) false (fld n 7))
  | 4 => .I (.S (fac (fld3 n 4)) true (fld n 7))
  | 5 => .R (fld n 4)
  | 6 => .N (anc (fld3 n 4))
  | 8 => .A (anc (fld3 n 4)) ⟨fld n 7, fld n 39, fld n 71, fld n 103⟩
  | _ => .L (decL (Nat.shiftRight n 12) (Nat.land (Nat.shiftRight n 4) 255))

/-- Packed runner (soundness is that of `runG`, for any decoded list). -/
def runP3 (T D Tn Td : ℕ) (regs : List Box8) (ins : List ℕ) (stk : List Box8) : Bool :=
  runG T D Tn Td regs (ins.map decode3) stk

theorem runP3_sound (Ln Ld : ℕ) (hLd : 0 < Ld) (Goal : (Fin 8 → RealPoint) → Prop)
    (regs : List Box8) (hregs : ∀ R ∈ regs, Good Ln Ld Goal R) (ins : List ℕ) (B : Box8)
    (h : runP3 (Ln ^ 2 * SC ^ 2) (Ld ^ 2) (Ln ^ 2) (Ld ^ 2) regs ins [B] = true) :
    Good Ln Ld Goal B :=
  runG_sound Ln Ld hLd Goal regs hregs _ [B] h B List.mem_cons_self

end P8X

/-! # Part A: formal assembly of the localization hypothesis (2026-12-03)

Generic part (no certificate data).  It connects the p = 8 localization checker `P8X` (Part L) with the
conditional theorem `P8R.nonatt_of_loc` (Part R):

* the **anchor labeling** for eight facilities and seven anchors: in every covering of the square at
  radius `r ≤ 0.2604`, seven distinct facilities cover the seven (pairwise more than `2r` apart) anchors,
  so after a relabeling facility `k` covers anchor `k`;
* the **root box**: facility `k < 7` then lies in the square around anchor `k` of half-width
  `RT = 0.260300106 ≥ R_hi`, and facility 7 anywhere in the square (`rootOK`);
* **acceptance**: a box whose image under a symmetry of the square and a relabeling lies in the robust
  boxes `P8R.msBox` is good for the localization goal (`acc_good`);
* `loc_of_root`: if the root box is good for the localization goal, `P8R.LocHyp` holds.
-/

namespace P8A

open PC P8X

/-- Threshold of the localization certificates, `L = Ln / Ld = 0.260300107`. -/
def Ln : ℕ := 260300107
def Ld : ℕ := 1000000000

/-- The localization goal: the conclusion of `P8R.LocHyp` for one configuration. -/
def LocGoal (G : Fin 8 → ℝ × ℝ) : Prop :=
  ∃ (g : Fin 8) (π : Equiv.Perm (Fin 8)), ∀ i, P8R.inRect (P8R.msBox i) (P8R.dsym g (G (π i)))

/-! ## Anchor labeling -/

/-- The anchors as rational points. -/
def anchorQ (k : Fin 7) : ℚ × ℚ := (((ancN k).1 : ℚ) / SC, ((ancN k).2 : ℚ) / SC)

theorem anchor_eq (k : Fin 7) : anchor k = (((anchorQ k).1 : ℝ), ((anchorQ k).2 : ℝ)) := by
  simp [anchor, anchorQ, ptN]

theorem anchorQ_sep : ∀ i j : Fin 7, i ≠ j →
    (7 / 25 : ℚ) ≤ ((anchorQ i).1 - (anchorQ j).1) ^ 2 + ((anchorQ i).2 - (anchorQ j).2) ^ 2 := by
  decide +kernel

theorem anchorQ_in : ∀ k : Fin 7,
    0 ≤ (anchorQ k).1 ∧ (anchorQ k).1 ≤ 1 ∧ 0 ≤ (anchorQ k).2 ∧ (anchorQ k).2 ≤ 1 := by
  decide +kernel

theorem anchors_separated (i j : Fin 7) (hij : i ≠ j) :
    (7 / 25 : ℝ) ≤ sqDist (anchor i) (anchor j) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (anchorQ_sep i j hij)
  push_cast at h
  rw [anchor_eq, anchor_eq]
  unfold sqDist
  exact h

theorem anchor_in_square (k : Fin 7) : inUnitSquare (anchor k) := by
  obtain ⟨h1, h2, h3, h4⟩ := anchorQ_in k
  rw [anchor_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast h3
  · exact_mod_cast h4

theorem same_disk_pair_bound (x y z : RealPoint) (B : ℝ)
    (hx : sqDist x z ≤ B) (hy : sqDist y z ≤ B) : sqDist x y ≤ 4 * B := by
  dsimp [sqDist] at *
  nlinarith [sq_nonneg ((x.1 - z.1) + (y.1 - z.1)), sq_nonneg ((x.2 - z.2) + (y.2 - z.2))]

/-- Distinct anchors are covered by distinct facilities. -/
theorem anchor_labeling (F : Fin 8 → RealPoint) (B : ℝ) (hB : B < 7 / 100)
    (hcover : ∀ k : Fin 7, ∃ i : Fin 8, sqDist (anchor k) (F i) ≤ B) :
    ∃ σ : Fin 7 → Fin 8, Function.Injective σ ∧ ∀ k : Fin 7, sqDist (anchor k) (F (σ k)) ≤ B := by
  classical
  let σ : Fin 7 → Fin 8 := fun k => Classical.choose (hcover k)
  have hσ : ∀ k, sqDist (anchor k) (F (σ k)) ≤ B := fun k => Classical.choose_spec (hcover k)
  refine ⟨σ, ?_, hσ⟩
  intro i j heq
  by_contra hne
  have hsep := anchors_separated i j hne
  have hj : sqDist (anchor j) (F (σ i)) ≤ B := by rw [heq]; exact hσ j
  have := same_disk_pair_bound (anchor i) (anchor j) (F (σ i)) B (hσ i) hj
  linarith

/-- An injection `Fin 7 → Fin 8` extends to a permutation of `Fin 8`. -/
theorem extend_perm (σ : Fin 7 → Fin 8) (hσ : Function.Injective σ) :
    ∃ π : Equiv.Perm (Fin 8), ∀ k : Fin 7, π k.castSucc = σ k := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : Fin 8, ∀ k, σ k ≠ j := by
    by_contra h
    have hs : Function.Surjective σ := by
      intro j
      by_contra hn
      exact h ⟨j, fun k hk => hn ⟨k, hk⟩⟩
    have := Fintype.card_le_of_surjective σ hs
    simp at this
  let f : Fin 8 → Fin 8 := fun i => Fin.lastCases j σ i
  have hfc : ∀ k : Fin 7, f k.castSucc = σ k := fun k => by simp [f]
  have hfl : f (Fin.last 7) = j := Fin.lastCases_last
  have hf : Function.Injective f := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
        induction b using Fin.lastCases with
        | last => rfl
        | cast b => rw [hfl, hfc] at hab; exact absurd hab.symm (hj b)
    | cast a =>
        induction b using Fin.lastCases with
        | last => rw [hfl, hfc] at hab; exact absurd hab (hj a)
        | cast b => rw [hfc, hfc] at hab; rw [hσ hab]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun k => hfc k⟩

/-- **Anchor labeling (p = 8).**  After a relabeling, facility `k` covers anchor `k` (`k < 7`). -/
theorem anchor_relabel (F : Fin 8 → RealPoint) (r : ℝ) (hr : r ^ 2 < 7 / 100)
    (hcover : ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 8, sqDist x (F i) ≤ r ^ 2) :
    ∃ π : Equiv.Perm (Fin 8),
      (∀ k : Fin 7, sqDist (anchor k) (F (π k.castSucc)) ≤ r ^ 2) ∧
      ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 8, sqDist x (F (π i)) ≤ r ^ 2 := by
  obtain ⟨σ, hinj, hσ⟩ := anchor_labeling F (r ^ 2) hr (fun k => hcover _ (anchor_in_square k))
  obtain ⟨π, hπ⟩ := extend_perm σ hinj
  refine ⟨π, fun k => by rw [hπ]; exact hσ k, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hcover x hx
  exact ⟨π.symm i, by simpa using hi⟩

/-! ## The root box -/

/-- Half-width of the root squares, `RT = 0.260300106 ≥ R_hi ≥ ρ₈(Q)`. -/
def RT : ℚ := 260300106 / 1000000000

/-- Box `b` contains the part of the square within `RT` (per coordinate) of anchor `k`. -/
def rootOne (k : Fin 7) (b : NRect) : Bool :=
  decide ((b.x0 : ℚ) ≤ (SC : ℚ) * max 0 ((anchorQ k).1 - RT)) &&
  decide ((SC : ℚ) * min 1 ((anchorQ k).1 + RT) ≤ b.x1) &&
  decide ((b.y0 : ℚ) ≤ (SC : ℚ) * max 0 ((anchorQ k).2 - RT)) &&
  decide ((SC : ℚ) * min 1 ((anchorQ k).2 + RT) ≤ b.y1)

/-- Box `b` contains the whole square. -/
def fullOne (b : NRect) : Bool := decide (b.x0 = 0) && Nat.ble SC b.x1 && decide (b.y0 = 0) && Nat.ble SC b.y1

def rootOK (B : Box8) : Bool :=
  (List.finRange 7).all (fun k => rootOne k (B.get k.castSucc)) && fullOne (B.get (Fin.last 7))

theorem rootOK_anc (B : Box8) (h : rootOK B = true) (k : Fin 7) (f : RealPoint) (hf : inUnitSquare f)
    (r : ℝ) (hr0 : 0 ≤ r) (hrL : r ≤ (RT : ℝ)) (hd : sqDist (anchor k) f ≤ r ^ 2) :
    zIn (B.get k.castSucc) f := by
  have h' : rootOne k (B.get k.castSucc) = true := by
    simp only [rootOK, Bool.and_eq_true, List.all_eq_true] at h
    exact h.1 k (List.mem_finRange k)
  simp only [rootOne, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
  rw [anchor_eq k] at hd
  set ax : ℝ := ((anchorQ k).1 : ℝ)
  set ay : ℝ := ((anchorQ k).2 : ℝ)
  set b := B.get k.castSucc
  have hS := SC_pos
  obtain ⟨f1, f2, f3, f4⟩ := hf
  unfold sqDist at hd
  simp only at hd
  have hxx := abs_le_of_sq_le_sq' (show (f.1 - ax) ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg (ay - f.2)]) hr0
  have hyy := abs_le_of_sq_le_sq' (show (f.2 - ay) ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg (ax - f.1)]) hr0
  have c1 : ((b.x0 : ℕ) : ℝ) ≤ (SC : ℝ) * max 0 (ax - (RT : ℝ)) := by
    have := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at this ⊢
    exact this
  have c2 : (SC : ℝ) * min 1 (ax + (RT : ℝ)) ≤ ((b.x1 : ℕ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h2
    push_cast at this ⊢
    exact this
  have c3 : ((b.y0 : ℕ) : ℝ) ≤ (SC : ℝ) * max 0 (ay - (RT : ℝ)) := by
    have := (Rat.cast_le (K := ℝ)).mpr h3
    push_cast at this ⊢
    exact this
  have c4 : (SC : ℝ) * min 1 (ay + (RT : ℝ)) ≤ ((b.y1 : ℕ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h4
    push_cast at this ⊢
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : max 0 (ax - (RT : ℝ)) ≤ f.1 := max_le f1 (by linarith [hxx.1])
    nlinarith
  · have : f.1 ≤ min 1 (ax + (RT : ℝ)) := le_min f2 (by linarith [hxx.2])
    nlinarith
  · have : max 0 (ay - (RT : ℝ)) ≤ f.2 := max_le f3 (by linarith [hyy.1])
    nlinarith
  · have : f.2 ≤ min 1 (ay + (RT : ℝ)) := le_min f4 (by linarith [hyy.2])
    nlinarith

theorem rootOK_free (B : Box8) (h : rootOK B = true) (f : RealPoint) (hf : inUnitSquare f) :
    zIn (B.get (Fin.last 7)) f := by
  have h' : fullOne (B.get (Fin.last 7)) = true := by
    simp only [rootOK, Bool.and_eq_true] at h
    exact h.2
  simp only [fullOne, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
  obtain ⟨f1, f2, f3, f4⟩ := hf
  have hS := SC_pos
  have e2 : (SC : ℝ) ≤ ((B.get (Fin.last 7)).x1 : ℝ) := by exact_mod_cast h2
  have e4 : (SC : ℝ) ≤ ((B.get (Fin.last 7)).y1 : ℝ) := by exact_mod_cast h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; push_cast; positivity
  · nlinarith
  · rw [h3]; push_cast; positivity
  · nlinarith

/-! ## The localization hypothesis from a good root box -/

/-- `ρ₈(Q) ≤ R_hi < RT`. -/
theorem rho_le_RT : rho 8 Q ≤ (RT : ℝ) := by
  have h1 := P8F.main.2.2.1
  have h2 := P8F.main.2.1
  have h3 : ((260300105886524943670508646552 / 1000000000000000000000000000000 : ℝ)) ≤ ((RT : ℚ) : ℝ) := by
    simp only [RT]
    norm_num
  linarith

/-- **Assembly.**  If the root box passes `rootOK` and is good for the localization goal, the
localization hypothesis holds. -/
theorem loc_of_root (Root : Box8) (hroot : rootOK Root = true) (hgood : Good Ln Ld LocGoal Root) :
    P8R.LocHyp := by
  intro F hFQ hcov
  set R := rho 8 Q with hRdef
  have hR0 : 0 ≤ R := hcov.1
  have hRT : R ≤ (RT : ℝ) := rho_le_RT
  have hRT' : (RT : ℝ) = 260300106 / 1000000000 := by simp only [RT]; push_cast; ring
  have hr2 : R ^ 2 < 7 / 100 := by
    have : R ≤ 260300106 / 1000000000 := by linarith
    nlinarith
  have hcovX : ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 8, sqDist x (F i) ≤ R ^ 2 :=
    fun x hx => hcov.2 x hx
  obtain ⟨π, hanc, hcovπ⟩ := anchor_relabel F R hr2 hcovX
  have hz : ∀ i, zIn (Root.get i) (F (π i)) := by
    intro i
    induction i using Fin.lastCases with
    | last => exact rootOK_free Root hroot _ (hFQ _)
    | cast k => exact rootOK_anc Root hroot k _ (hFQ _) R hR0 hRT (hanc k)
  have hrr : (Ld : ℝ) ^ 2 * R ^ 2 ≤ (Ln : ℝ) ^ 2 := by
    have h1 : R ≤ 260300107 / 1000000000 := by linarith
    have h2 : (Ld : ℝ) * R ≤ Ln := by
      simp only [Ln, Ld]; push_cast
      linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1000000000)]
    have h3 : 0 ≤ (Ld : ℝ) * R := by positivity
    nlinarith
  obtain ⟨g, σ, hb⟩ := hgood (fun i => F (π i)) hz R hrr hanc hcovπ
  exact ⟨g, σ.trans π, fun i => hb i⟩

/-! ## Acceptance boxes: images of the robust boxes `P8R.msBox` -/

/-- The image of a scaled box under the symmetry `P8R.dsym g`, as a rational rectangle. -/
def imgRect (g : Fin 8) (b : NRect) : P8R.Rect :=
  let x0 : ℚ := (b.x0 : ℚ) / SC
  let x1 : ℚ := (b.x1 : ℚ) / SC
  let y0 : ℚ := (b.y0 : ℚ) / SC
  let y1 : ℚ := (b.y1 : ℚ) / SC
  (![⟨x0, x1, y0, y1⟩, ⟨1 - x1, 1 - x0, y0, y1⟩, ⟨x0, x1, 1 - y1, 1 - y0⟩, ⟨1 - x1, 1 - x0, 1 - y1, 1 - y0⟩,
     ⟨y0, y1, x0, x1⟩, ⟨1 - y1, 1 - y0, x0, x1⟩, ⟨y0, y1, 1 - x1, 1 - x0⟩, ⟨1 - y1, 1 - y0, 1 - x1, 1 - x0⟩] :
    Fin 8 → P8R.Rect) g

theorem zIn_div (b : NRect) (p : RealPoint) (hp : zIn b p) :
    (((b.x0 : ℚ) / SC : ℚ) : ℝ) ≤ p.1 ∧ p.1 ≤ (((b.x1 : ℚ) / SC : ℚ) : ℝ) ∧
    (((b.y0 : ℚ) / SC : ℚ) : ℝ) ≤ p.2 ∧ p.2 ≤ (((b.y1 : ℚ) / SC : ℚ) : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hS := SC_pos
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hS]; linarith
  · rw [le_div_iff₀ hS]; linarith
  · rw [div_le_iff₀ hS]; linarith
  · rw [le_div_iff₀ hS]; linarith

theorem img_in (g : Fin 8) (b : NRect) (p : RealPoint) (hp : zIn b p) :
    P8R.inRect (imgRect g b) (P8R.dsym g p) := by
  obtain ⟨h1, h2, h3, h4⟩ := zIn_div b p hp
  fin_cases g <;> simp only [imgRect, P8R.dsym, P8R.inRect] <;> simp <;> push_cast at h1 h2 h3 h4 ⊢ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

def rectSubQ (a b : P8R.Rect) : Bool := decide (b.x0 ≤ a.x0 ∧ a.x1 ≤ b.x1 ∧ b.y0 ≤ a.y0 ∧ a.y1 ≤ b.y1)

theorem rectSubQ_in (a b : P8R.Rect) (h : rectSubQ a b = true) (p : RealPoint) (hp : P8R.inRect a p) :
    P8R.inRect b p := by
  simp only [rectSubQ, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨p1, p2, p3, p4⟩ := hp
  have c1 : (b.x0 : ℝ) ≤ a.x0 := by exact_mod_cast h1
  have c2 : (a.x1 : ℝ) ≤ b.x1 := by exact_mod_cast h2
  have c3 : (b.y0 : ℝ) ≤ a.y0 := by exact_mod_cast h3
  have c4 : (a.y1 : ℝ) ≤ b.y1 := by exact_mod_cast h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Under symmetry `g` and relabeling `π`, the box `A` lies in the robust boxes. -/
def accOK (A : Box8) (g : Fin 8) (π : Fin 8 → Fin 8) : Bool :=
  (List.finRange 8).all fun i => rectSubQ (imgRect g (A.get (π i))) (P8R.msBox i)

/-- **Acceptance link.**  Every configuration in an accepted box satisfies the localization goal. -/
theorem acc_good (A : Box8) (g : Fin 8) (π : Equiv.Perm (Fin 8)) (h : accOK A g π = true) :
    Good Ln Ld LocGoal A := by
  intro G hG _ _ _ _
  refine ⟨g, π, fun i => ?_⟩
  have hi : rectSubQ (imgRect g (A.get (π i))) (P8R.msBox i) = true := by
    simp only [accOK, List.all_eq_true] at h
    exact h i (List.mem_finRange i)
  exact rectSubQ_in _ _ hi _ (img_in g _ _ (hG (π i)))

/-- Explicit permutation from a function and its inverse. -/
def mkPerm (f g : Fin 8 → Fin 8) (h1 : ∀ i, g (f i) = i) (h2 : ∀ i, f (g i) = i) : Equiv.Perm (Fin 8) :=
  ⟨f, g, h1, h2⟩

/-- Goodness for the localization goal follows from goodness for every goal. -/
theorem good_loc (B : Box8) (h : ∀ Goal : (Fin 8 → RealPoint) → Prop, Good Ln Ld Goal B) :
    Good Ln Ld LocGoal B := h LocGoal

end P8A

/-! # Part A data (generated by `generators/genskel.py` and `generators/emit_skel.py`)

Root box, the 632 frontier boxes (exact boxes reached by the skeleton; the subtree roots of the
localization tree), the packed root-to-frontier skeleton (5980 instructions, frontier boxes as regions),
and the two acceptance boxes (exact `P8R.msBox` images rounded inward to the 2^-30 grid). -/

namespace P8A

open P8X

def rootBox : Box8 := ⟨⟨8160323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 854913356, 794246712, 1073741824⟩, ⟨0, 1073741824, 0, 1073741824⟩⟩

def front_0 : List Box8 := [
  ⟨⟨8160323, 287655435, 0, 139747556⟩, ⟨863768478, 1073741824, 506591277, 601617661⟩, ⟨240971230, 279495112, 932142447, 1073741824⟩, ⟨800149535, 842924654, 57138237, 157610128⟩, ⟨354725363, 575418243, 525811254, 608252330⟩, ⟨0, 249154252, 624971429, 777818693⟩, ⟨797487653, 836443412, 924912456, 1029209454⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 139747556, 279495112⟩, ⟨863768478, 1073741824, 506591277, 601617661⟩, ⟨240971230, 279495112, 932142447, 1073741824⟩, ⟨800149535, 842924654, 57138237, 157610128⟩, ⟨354725363, 575418243, 525811254, 608252330⟩, ⟨0, 249154252, 624971429, 777818693⟩, ⟨797487653, 836443412, 924912456, 1029209454⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 279495112, 919689228, 1064184824⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 249154252, 472124163, 624971429⟩, ⟨794246710, 838528994, 921186456, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 279495112, 919689228, 1064184824⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 249154252, 472124163, 624971429⟩, ⟨794246710, 838528994, 921186456, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨8160323, 276225308, 42746585, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 279495112, 919689228, 1073741824⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 249154252, 624971429, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨8160323, 276225308, 42746585, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 279495112, 919689228, 1073741824⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 249154252, 624971429, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 646338834⟩, ⟨234852652, 278402036, 919689228, 1049047186⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 245159377, 472124163, 617401549⟩, ⟨794246710, 837100247, 925019659, 1073741824⟩, ⟨0, 279490913, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 646338834, 786086389⟩, ⟨234852652, 278402036, 919689228, 1049047186⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 245159377, 472124163, 617401549⟩, ⟨794246710, 837100247, 925019659, 1073741824⟩, ⟨0, 279490913, 0, 189937412⟩⟩,
  ⟨⟨364749980, 567150547, 0, 268652098⟩, ⟨794246712, 1073741824, 506591277, 646338834⟩, ⟨236252391, 278402036, 924402191, 1049047186⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 245159377, 472124163, 617401549⟩, ⟨794246710, 837100247, 925019659, 1073741824⟩, ⟨0, 279490913, 0, 189937412⟩⟩,
  ⟨⟨364749980, 567150547, 0, 268652098⟩, ⟨794246712, 1073741824, 646338834, 786086389⟩, ⟨236252391, 278402036, 924402191, 1049047186⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 245159377, 472124163, 617401549⟩, ⟨794246710, 837100247, 925019659, 1073741824⟩, ⟨0, 279490913, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 646338834⟩, ⟨234852652, 279495112, 919689228, 1073741824⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 238616069, 617401549, 751363539⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 246261261, 42627433, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 646338834, 786086389⟩, ⟨234852652, 279495112, 919689228, 1073741824⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 238616069, 617401549, 751363539⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 246261261, 42627433, 189937412⟩⟩,
  ⟨⟨364749980, 567150547, 0, 268652098⟩, ⟨794246712, 1073741824, 506591277, 646338834⟩, ⟨234852652, 279495112, 919689228, 1073741824⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 238616069, 617401549, 751363539⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 237947628, 57065779, 189937412⟩⟩,
  ⟨⟨364749980, 567150547, 0, 268652098⟩, ⟨794246712, 1073741824, 646338834, 786086389⟩, ⟨234852652, 279495112, 919689228, 1073741824⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 238616069, 617401549, 751363539⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 237947628, 57065779, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 279495112, 919689228, 1061433342⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 249154252, 472124163, 624971429⟩, ⟨794246710, 838326237, 921186456, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 279495112, 919689228, 1061433342⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 249154252, 472124163, 624971429⟩, ⟨794246710, 838326237, 921186456, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨8160323, 276225308, 42746585, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 279495112, 919689228, 1073741824⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨575418243, 779682797, 498323581, 742904357⟩, ⟨0, 249154252, 624971429, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨8160323, 276225308, 42746585, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 279495112, 919689228, 1073741824⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨575418243, 779682797, 498323581, 742904357⟩, ⟨0, 249154252, 624971429, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 278402036, 919689228, 1049047186⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨575418243, 715165799, 498323581, 777818693⟩, ⟨0, 245159377, 472124163, 617401549⟩, ⟨794246710, 837100247, 925019659, 1073741824⟩, ⟨0, 279490913, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 278402036, 919689228, 1049047186⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨715165799, 854913356, 498323581, 777818693⟩, ⟨0, 245159377, 472124163, 617401549⟩, ⟨794246710, 837100247, 925019659, 1073741824⟩, ⟨0, 279490913, 0, 189937412⟩⟩,
  ⟨⟨364749980, 567150547, 0, 268652098⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨236252391, 278402036, 924402191, 1049047186⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨575418243, 715165799, 498323581, 777818693⟩, ⟨0, 245159377, 472124163, 617401549⟩, ⟨794246710, 837100247, 925019659, 1073741824⟩, ⟨0, 279490913, 0, 189937412⟩⟩,
  ⟨⟨364749980, 567150547, 0, 268652098⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨236252391, 278402036, 924402191, 1049047186⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨715165799, 854913356, 498323581, 777818693⟩, ⟨0, 245159377, 472124163, 617401549⟩, ⟨794246710, 837100247, 925019659, 1073741824⟩, ⟨0, 279490913, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 279495112, 919689228, 1073741824⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨575418243, 715165799, 498323581, 777818693⟩, ⟨0, 238616069, 617401549, 751363539⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 246261261, 42627433, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 279495112, 919689228, 1073741824⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨715165799, 854913356, 498323581, 777818693⟩, ⟨0, 238616069, 617401549, 751363539⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 246261261, 42627433, 189937412⟩⟩,
  ⟨⟨364749980, 567150547, 0, 268652098⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 279495112, 919689228, 1073741824⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨575418243, 715165799, 498323581, 777818693⟩, ⟨0, 238616069, 617401549, 751363539⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 237947628, 57065779, 189937412⟩⟩,
  ⟨⟨364749980, 567150547, 0, 268652098⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 279495112, 919689228, 1073741824⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨715165799, 854913356, 498323581, 777818693⟩, ⟨0, 238616069, 617401549, 751363539⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 237947628, 57065779, 189937412⟩⟩,
  ⟨⟨492714359, 567150547, 0, 189916706⟩, ⟨938095723, 1073741824, 786086389, 821209546⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨923992413, 1001055953, 235902949, 269581065⟩, ⟨478973295, 575418243, 302027639, 505035767⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨525811254, 690362306, 794246712, 1073741824⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨492714359, 567150547, 0, 189916706⟩, ⟨938095723, 1073741824, 786086389, 821209546⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨923992413, 1001055953, 235902949, 269581065⟩, ⟨478973295, 575418243, 302027639, 505035767⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨690362306, 854913356, 794246712, 1073741824⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨492714359, 567150547, 0, 189916706⟩, ⟨930908590, 1073741824, 786086389, 824424965⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨923992413, 1001055953, 235902949, 270394736⟩, ⟨478973295, 575418243, 505035767, 724449965⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨472124163, 690362306, 794246712, 1073741824⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨492714359, 567150547, 0, 189916706⟩, ⟨930908590, 1073741824, 786086389, 824424965⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨923992413, 1001055953, 235902949, 270394736⟩, ⟨478973295, 575418243, 505035767, 724449965⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨690362306, 854913356, 794246712, 1073741824⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨934261965, 1073741824, 786086389, 823377277⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨916580401, 1006632125, 232106984, 271732103⟩, ⟨478973295, 575418243, 302027639, 514654901⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨525811254, 663518760, 794246712, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨934261965, 1073741824, 786086389, 823377277⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨916580401, 1006632125, 232106984, 271732103⟩, ⟨478973295, 575418243, 302027639, 514654901⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨663518760, 854913356, 794246712, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨930908590, 1073741824, 786086389, 824424965⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨916580401, 1009261109, 231122923, 271732103⟩, ⟨478973295, 575418243, 514654901, 724449965⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨472124163, 663518760, 794246712, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨930908590, 1073741824, 786086389, 824424965⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨916580401, 1009261109, 231122923, 271732103⟩, ⟨478973295, 575418243, 514654901, 724449965⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨663518760, 854913356, 794246712, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨835526937, 1073741824, 794246710, 927552952⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 842410913, 232802776, 490753701⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨311062889, 575418243, 794246712, 1073741824⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨835526937, 1073741824, 794246710, 927552952⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 842410913, 232802776, 490753701⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨311062889, 575418243, 794246712, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 794246710, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 51003961, 279495114⟩, ⟨575418243, 842404845, 490753701, 748625385⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 794246710, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 51003961, 279495114⟩, ⟨575418243, 842404845, 490753701, 748625385⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨835421761, 1073741824, 794246710, 927724474⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 842410913, 232802776, 490753701⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨311062889, 575418243, 794246712, 1073741824⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨835421761, 1073741824, 794246710, 927724474⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 842410913, 232802776, 490753701⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨311062889, 575418243, 794246712, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 794246710, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 51003961, 279495114⟩, ⟨575418243, 842404845, 490753701, 748625385⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 794246710, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 51003961, 279495114⟩, ⟨575418243, 842404845, 490753701, 748625385⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨818590621, 1073741824, 794246710, 953648033⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨818590621, 1073741824, 794246710, 953648033⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨818590621, 1073741824, 794246710, 959656844⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨0, 278682419, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨818590621, 1073741824, 794246710, 959656844⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨0, 278682419, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 794246710, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 42627433, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 794246710, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 42627433, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 794246710, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 933994268, 42627433, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨0, 278748988, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 794246710, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨933994268, 1073741824, 42627433, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨0, 278748988, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 842559329, 230762696, 490753701⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 842559329, 230762696, 490753701⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 490753701, 762678935⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 490753701, 762678935⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 842559329, 230762696, 490753701⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 842559329, 230762696, 490753701⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 490753701, 762678935⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 490753701, 762678935⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨0, 278682419, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨0, 278682419, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 43118646, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨0, 257698038, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 43118646, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨257698038, 515396076, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 933994268, 43118646, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨0, 278902414, 0, 189937412⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨933994268, 1073741824, 43118646, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨0, 278902414, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨940075781, 1030007202, 797689652, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 819470587, 311062889, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨525811254, 609831669, 873974057, 1063055906⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨940075781, 1030007202, 797689652, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 819470587, 311062889, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨525811254, 609831669, 873974057, 1063055906⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨940075781, 1030007202, 797689652, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 838880505, 311062889, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨525811254, 609831669, 873974057, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨940075781, 1030007202, 797689652, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 838880505, 311062889, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨525811254, 609831669, 873974057, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨940075781, 1030007202, 797689652, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨525811254, 609831669, 873974057, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨940075781, 1030007202, 797689652, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨525811254, 609831669, 873974057, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨940075781, 1030007202, 797689652, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 843505521, 498323581, 757350186⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨525811254, 609831669, 873974057, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨940075781, 1030007202, 797689652, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 843505521, 498323581, 757350186⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨525811254, 609831669, 873974057, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨1005828805, 1073741824, 828281222, 836657654⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨1001606408, 1049991979, 270218647, 278431006⟩, ⟨525811254, 787286833, 218828468, 490753701⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨531098689, 693006024, 794246712, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨1005828805, 1073741824, 828281222, 836657654⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨1001606408, 1049991979, 270218647, 278431006⟩, ⟨525811254, 787286833, 218828468, 490753701⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨693006024, 854913356, 794246712, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨974817148, 1073741824, 828281222, 846373531⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨976565106, 1073741824, 269207758, 286152311⟩, ⟨472124163, 787286833, 218828468, 490753701⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨531098689, 693006024, 794246712, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨974817148, 1073741824, 828281222, 846373531⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨976565106, 1073741824, 269207758, 286152311⟩, ⟨472124163, 787286833, 218828468, 490753701⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨693006024, 854913356, 794246712, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨977944530, 1073741824, 828281222, 845211303⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨976565106, 1073741824, 269207758, 286152311⟩, ⟨608524457, 787286833, 490753701, 762678935⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨531098689, 693006024, 817800128, 1073741824⟩, ⟨579498345, 724775731, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨977944530, 1073741824, 828281222, 845211303⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨976565106, 1073741824, 269207758, 286152311⟩, ⟨608524457, 787286833, 490753701, 762678935⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨531098689, 693006024, 817800128, 1073741824⟩, ⟨724775731, 870053117, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨977086661, 1073741824, 828281222, 845525888⟩, ⟨96314524, 279495112, 811366080, 1067682113⟩, ⟨976565106, 1073741824, 269207758, 286152311⟩, ⟨525811254, 787286833, 490753701, 762678935⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨693006024, 854913356, 820185849, 1073741824⟩, ⟨579498345, 724775731, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨977086661, 1073741824, 828281222, 845525888⟩, ⟨96314524, 279495112, 811366080, 1067682113⟩, ⟨976565106, 1073741824, 269207758, 286152311⟩, ⟨525811254, 787286833, 490753701, 762678935⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨693006024, 854913356, 820185849, 1073741824⟩, ⟨724775731, 870053117, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨1002161795, 1073741824, 828281222, 837602656⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨1001686922, 1050503429, 270086803, 278566753⟩, ⟨525811254, 787286833, 218828468, 490753701⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨531098689, 693006024, 794246712, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨1002161795, 1073741824, 828281222, 837602656⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨1001686922, 1050503429, 270086803, 278566753⟩, ⟨525811254, 787286833, 218828468, 490753701⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨693006024, 854913356, 794246712, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩]

def front_1 : List Box8 := [
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨974817148, 1073741824, 828281222, 846373531⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨976565106, 1073741824, 269207758, 286152311⟩, ⟨472124163, 787286833, 218828468, 490753701⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨531098689, 693006024, 794246712, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨974817148, 1073741824, 828281222, 846373531⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨976565106, 1073741824, 269207758, 286152311⟩, ⟨472124163, 787286833, 218828468, 490753701⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨693006024, 854913356, 794246712, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨977944530, 1073741824, 828281222, 845211303⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨976565106, 1073741824, 269207758, 286152311⟩, ⟨608524457, 787286833, 490753701, 762678935⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨531098689, 693006024, 820073877, 1073741824⟩, ⟨579498345, 724775731, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨977944530, 1073741824, 828281222, 845211303⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨976565106, 1073741824, 269207758, 286152311⟩, ⟨608524457, 787286833, 490753701, 762678935⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨531098689, 693006024, 820073877, 1073741824⟩, ⟨724775731, 870053117, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨974817148, 1073741824, 828281222, 846373531⟩, ⟨127786791, 279495112, 825169794, 1073741824⟩, ⟨976565106, 1073741824, 269207758, 286152311⟩, ⟨525811254, 787286833, 490753701, 762678935⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨693006024, 854913356, 820185849, 1073741824⟩, ⟨579498345, 724775731, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨974817148, 1073741824, 828281222, 846373531⟩, ⟨127786791, 279495112, 825169794, 1073741824⟩, ⟨976565106, 1073741824, 269207758, 286152311⟩, ⟨525811254, 787286833, 490753701, 762678935⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨693006024, 854913356, 820185849, 1073741824⟩, ⟨724775731, 870053117, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 244508958, 794246712, 938342830⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨787286833, 838942752, 362845799, 639598348⟩, ⟨228015992, 279495112, 355624667, 497106410⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 244508958, 794246712, 938342830⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨787286833, 838942752, 362845799, 639598348⟩, ⟨228015992, 279495112, 355624667, 497106410⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨787286833, 838942752, 362845799, 639598348⟩, ⟨204856262, 279495112, 497106410, 671962173⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨787286833, 838942752, 362845799, 639598348⟩, ⟨204856262, 279495112, 497106410, 671962173⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨137798875, 279495114, 0, 243164530⟩, ⟨794246712, 933994268, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 928893995, 0, 251580918⟩, ⟨794246710, 838942752, 390670898, 615717898⟩, ⟨234954059, 279495112, 362873500, 614408118⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨137798875, 279495114, 0, 243164530⟩, ⟨933994268, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 928893995, 0, 251580918⟩, ⟨794246710, 838942752, 390670898, 615717898⟩, ⟨234954059, 279495112, 362873500, 614408118⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨137798875, 279495114, 0, 243164530⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨928893995, 1073741824, 0, 143076155⟩, ⟨787286833, 838942752, 362845799, 625293710⟩, ⟨227886558, 279495112, 352429043, 612730110⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨696915889, 839277263, 0, 189937412⟩⟩,
  ⟨⟨137798875, 279495114, 0, 243164530⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨928893995, 1073741824, 143076155, 286152311⟩, ⟨787286833, 838942752, 362845799, 625293710⟩, ⟨227886558, 279495112, 352429043, 612730110⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨696915889, 839277263, 0, 189937412⟩⟩,
  ⟨⟨8160323, 145700323, 0, 240761843⟩, ⟨861254918, 1073741824, 828281222, 926208626⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 846423242, 325344600, 484017800⟩, ⟨228955708, 279495112, 353276999, 493852575⟩, ⟨515396076, 685154715, 794246712, 977427300⟩, ⟨515396076, 708991844, 0, 189937412⟩⟩,
  ⟨⟨8160323, 145700323, 0, 240761843⟩, ⟨861254918, 1073741824, 828281222, 926208626⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 846423242, 325344600, 484017800⟩, ⟨228955708, 279495112, 493852575, 634428151⟩, ⟨515396076, 685154715, 794246712, 977427300⟩, ⟨515396076, 708991844, 0, 189937412⟩⟩,
  ⟨⟨8160323, 145700323, 0, 240761843⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 846423242, 484017800, 642691001⟩, ⟨227471793, 279495112, 334309189, 484368670⟩, ⟨515396076, 685154715, 794246712, 1073741824⟩, ⟨515396076, 708991844, 0, 189937412⟩⟩,
  ⟨⟨8160323, 145700323, 0, 240761843⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 846423242, 484017800, 642691001⟩, ⟨227471793, 279495112, 484368670, 634428151⟩, ⟨515396076, 685154715, 794246712, 1073741824⟩, ⟨515396076, 708991844, 0, 189937412⟩⟩,
  ⟨⟨8160323, 145700323, 0, 240761843⟩, ⟨794246712, 933994268, 828281222, 1065581501⟩, ⟨123259192, 279495112, 822893882, 1056154311⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨794246710, 838896874, 410863923, 631501111⟩, ⟨227471793, 279495112, 399172454, 634428151⟩, ⟨685154715, 854913356, 816690418, 1073741824⟩, ⟨515396076, 708991844, 0, 189937412⟩⟩,
  ⟨⟨8160323, 145700323, 0, 240761843⟩, ⟨933994268, 1073741824, 828281222, 1065581501⟩, ⟨123259192, 279495112, 822893882, 1056154311⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨794246710, 838896874, 410863923, 631501111⟩, ⟨227471793, 279495112, 399172454, 634428151⟩, ⟨685154715, 854913356, 816690418, 1073741824⟩, ⟨515396076, 708991844, 0, 189937412⟩⟩,
  ⟨⟨8160323, 145700323, 0, 240761843⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨123259192, 279495112, 822893882, 1056154311⟩, ⟨933994268, 1073741824, 0, 139747556⟩, ⟨787286833, 838896874, 382642382, 642691001⟩, ⟨227471793, 279495112, 399172454, 634428151⟩, ⟨685154715, 854913356, 816690418, 1073741824⟩, ⟨515396076, 708991844, 0, 189937412⟩⟩,
  ⟨⟨8160323, 145700323, 0, 240761843⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨123259192, 279495112, 822893882, 1056154311⟩, ⟨933994268, 1073741824, 139747556, 279495114⟩, ⟨787286833, 838896874, 382642382, 642691001⟩, ⟨227471793, 279495112, 399172454, 634428151⟩, ⟨685154715, 854913356, 816690418, 1073741824⟩, ⟨515396076, 708991844, 0, 189937412⟩⟩,
  ⟨⟨145700323, 356425435, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨787286833, 838566534, 351232104, 656344354⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨515396076, 696915889, 0, 189937412⟩⟩,
  ⟨⟨145700323, 356425435, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨787286833, 838566534, 351232104, 656344354⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨696915889, 878435702, 0, 189937412⟩⟩,
  ⟨⟨145700323, 255943243, 114848642, 238514013⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 835119792, 352119633, 628612578⟩, ⟨227779228, 277632652, 515396076, 640630383⟩, ⟨515396076, 558345748, 794246712, 1073741824⟩, ⟨515396076, 558345748, 0, 189937412⟩⟩,
  ⟨⟨145700323, 255943243, 114848642, 238514013⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 835119792, 352119633, 628612578⟩, ⟨227779228, 277632652, 515396076, 640630383⟩, ⟨558345748, 854913356, 794246712, 1073741824⟩, ⟨515396076, 558345748, 0, 189937412⟩⟩,
  ⟨⟨145700323, 255943243, 112296817, 238514013⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨787286833, 835119792, 352119633, 628612578⟩, ⟨227779228, 277632652, 515396076, 640630383⟩, ⟨515396076, 685154715, 794246712, 1073741824⟩, ⟨558345748, 878435702, 0, 189937412⟩⟩,
  ⟨⟨145700323, 255943243, 112296817, 238514013⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨787286833, 835119792, 352119633, 628612578⟩, ⟨227779228, 277632652, 515396076, 640630383⟩, ⟨685154715, 854913356, 794246712, 1073741824⟩, ⟨558345748, 878435702, 0, 189937412⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨0, 267093279, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨267093279, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨0, 267093279, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨267093279, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨0, 267093279, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨267093279, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨0, 267093279, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨267093279, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨0, 267093279, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨267093279, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨364749980, 609831669, 794246712, 1073741824⟩, ⟨0, 205039748, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨0, 205039748, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨0, 267093279, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨267093279, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨364749980, 609831669, 794246712, 1073741824⟩, ⟨0, 205039748, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨0, 205039748, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨0, 267093279, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨267093279, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨0, 267093279, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨267093279, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨0, 267093279, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨267093279, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨0, 267093279, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨267093279, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨0, 267093279, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨267093279, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨364749980, 609831669, 794246712, 1073741824⟩, ⟨0, 205039748, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨0, 205039748, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨0, 267093279, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨267093279, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨364749980, 609831669, 794246712, 1073741824⟩, ⟨0, 205039748, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨609831669, 854913356, 794246712, 1073741824⟩, ⟨0, 205039748, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨787286833, 843223690, 352814455, 498231303⟩, ⟨228021597, 279495112, 356435896, 640973094⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨267093279, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨787286833, 843223690, 498231303, 643648153⟩, ⟨228021597, 279495112, 356435896, 640973094⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨267093279, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 854913356, 316034747, 680612415⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨0, 267093279, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 854913356, 316034747, 680612415⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨267093279, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 854913356, 316034747, 498323581⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨0, 205039748, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 854913356, 498323581, 680612415⟩, ⟨0, 279495112, 490753701, 762678935⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨0, 205039748, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 145700323, 0, 240761843⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨787286833, 839096602, 325344600, 482269168⟩, ⟨227592027, 279495112, 339310338, 651191182⟩, ⟨515396076, 685154715, 794246712, 1073741824⟩, ⟨307596332, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 145700323, 0, 240761843⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨787286833, 839096602, 482269168, 639193737⟩, ⟨227592027, 279495112, 339310338, 651191182⟩, ⟨515396076, 685154715, 794246712, 1073741824⟩, ⟨307596332, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 145700323, 0, 240761843⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨112397816, 279495112, 817842920, 1073741824⟩, ⟨794246710, 1031114391, 0, 139747556⟩, ⟨787286833, 839096602, 398013461, 639193737⟩, ⟨227592027, 279495112, 433954881, 644288194⟩, ⟨685154715, 854913356, 816690418, 1073741824⟩, ⟨307596332, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 145700323, 0, 240761843⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨112397816, 279495112, 817842920, 1073741824⟩, ⟨794246710, 1031114391, 139747556, 279495114⟩, ⟨787286833, 839096602, 398013461, 639193737⟩, ⟨227592027, 279495112, 433954881, 644288194⟩, ⟨685154715, 854913356, 816690418, 1073741824⟩, ⟨307596332, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨145700323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 854913356, 316034747, 680612415⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨0, 267093279, 189937412, 195306122⟩⟩,
  ⟨⟨145700323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 854913356, 316034747, 680612415⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨267093279, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨145700323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 854913356, 316034747, 680612415⟩, ⟨0, 279495112, 515396076, 777818693⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨0, 515396076, 189937412, 195306122⟩⟩,
  ⟨⟨145700323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 854913356, 316034747, 680612415⟩, ⟨0, 279495112, 515396076, 777818693⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨515396076, 534186557, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 787286833, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨311062889, 582988123, 794246712, 1073741824⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 787286833, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨582988123, 854913356, 794246712, 1073741824⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 787286833, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨311062889, 582988123, 794246712, 1073741824⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 787286833, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨582988123, 854913356, 794246712, 1073741824⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 787286833, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨311062889, 582988123, 794246712, 1073741824⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 787286833, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨582988123, 854913356, 794246712, 1073741824⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨42627433, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 787286833, 498323581, 777818693⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨311062889, 582988123, 794246712, 1073741824⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨42627433, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 787286833, 498323581, 777818693⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨582988123, 854913356, 794246712, 1073741824⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨287655435, 427402990, 0, 279495112⟩, ⟨914192302, 1041357254, 795646950, 843284741⟩, ⟨42552574, 149249550, 797504974, 837432514⟩, ⟨912728994, 1073741824, 237253240, 286152311⟩, ⟨515139364, 619619947, 551429450, 762787474⟩, ⟨0, 140928003, 241364488, 279495114⟩, ⟨472124163, 601617661, 837909184, 1073741824⟩, ⟨706311130, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨427402990, 567150547, 0, 279495112⟩, ⟨914192302, 1041357254, 795646950, 843284741⟩, ⟨42552574, 149249550, 797504974, 837432514⟩, ⟨912728994, 1073741824, 237253240, 286152311⟩, ⟨515139364, 619619947, 551429450, 762787474⟩, ⟨0, 140928003, 241364488, 279495114⟩, ⟨472124163, 601617661, 837909184, 1073741824⟩, ⟨706311130, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨47655067, 145700323, 0, 212587553⟩, ⟨910223706, 1022511577, 798024803, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨787286833, 831164861, 397052467, 491358338⟩, ⟨228753241, 279495112, 370061180, 642170706⟩, ⟨499602824, 582988123, 847111159, 941753947⟩, ⟨534186557, 630404169, 189937412, 195306122⟩⟩,
  ⟨⟨47655067, 145700323, 0, 212587553⟩, ⟨910223706, 1022511577, 798024803, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨787286833, 831164861, 397052467, 491358338⟩, ⟨228753241, 279495112, 370061180, 642170706⟩, ⟨499602824, 582988123, 847111159, 941753947⟩, ⟨534186557, 630404169, 189937412, 195306122⟩⟩,
  ⟨⟨47655067, 145700323, 0, 212587553⟩, ⟨910223706, 1027941786, 798024803, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 933994268, 42627433, 279495114⟩, ⟨787286833, 839666890, 491358338, 649017328⟩, ⟨227659470, 279495112, 383452505, 642170706⟩, ⟨467065807, 582988123, 847111159, 1073741824⟩, ⟨534186557, 630404169, 189937412, 195306122⟩⟩,
  ⟨⟨47655067, 145700323, 0, 212587553⟩, ⟨910223706, 1027941786, 798024803, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨933994268, 1073741824, 42627433, 279495114⟩, ⟨787286833, 839666890, 491358338, 649017328⟩, ⟨227659470, 279495112, 383452505, 642170706⟩, ⟨467065807, 582988123, 847111159, 1073741824⟩, ⟨534186557, 630404169, 189937412, 195306122⟩⟩,
  ⟨⟨47655067, 145700323, 0, 212587553⟩, ⟨794246712, 1073741824, 506591277, 676831491⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 854913356, 316034747, 498323581⟩, ⟨227659470, 279495112, 351830332, 642170706⟩, ⟨582988123, 854913356, 794246712, 1073741824⟩, ⟨534186557, 630404169, 189937412, 195306122⟩⟩,
  ⟨⟨47655067, 145700323, 0, 212587553⟩, ⟨794246712, 1073741824, 676831491, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 854913356, 316034747, 498323581⟩, ⟨227659470, 279495112, 351830332, 642170706⟩, ⟨582988123, 854913356, 794246712, 1073741824⟩, ⟨534186557, 630404169, 189937412, 195306122⟩⟩,
  ⟨⟨47655067, 145700323, 0, 212587553⟩, ⟨794246712, 1073741824, 506591277, 676831491⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 854913356, 498323581, 680612415⟩, ⟨227659470, 279495112, 351830332, 642170706⟩, ⟨582988123, 854913356, 794246712, 1073741824⟩, ⟨534186557, 630404169, 189937412, 195306122⟩⟩,
  ⟨⟨47655067, 145700323, 0, 212587553⟩, ⟨794246712, 1073741824, 676831491, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 854913356, 498323581, 680612415⟩, ⟨227659470, 279495112, 351830332, 642170706⟩, ⟨582988123, 854913356, 794246712, 1073741824⟩, ⟨534186557, 630404169, 189937412, 195306122⟩⟩,
  ⟨⟨145700323, 279495114, 0, 238514013⟩, ⟨910223706, 1027941786, 798024803, 847071704⟩, ⟨0, 253918456, 794246712, 956938844⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨787286833, 836603333, 400599108, 641724178⟩, ⟨230781461, 279495112, 398354877, 515396076⟩, ⟨467065807, 582988123, 847111159, 1073741824⟩, ⟨534186557, 706311130, 189937412, 195306122⟩⟩,
  ⟨⟨145700323, 279495114, 0, 238514013⟩, ⟨910223706, 1027941786, 798024803, 847071704⟩, ⟨0, 253918456, 794246712, 956938844⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨787286833, 836603333, 400599108, 641724178⟩, ⟨230781461, 279495112, 398354877, 515396076⟩, ⟨467065807, 582988123, 847111159, 1073741824⟩, ⟨706311130, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨145700323, 356425435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨787286833, 854913356, 316034747, 680612415⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨582988123, 854913356, 794246712, 1073741824⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨356425435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨787286833, 854913356, 316034747, 680612415⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨582988123, 854913356, 794246712, 1073741824⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨145700323, 253412070, 117897589, 238514013⟩, ⟨910223706, 959762862, 818543244, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨787286833, 834457684, 446209300, 631109661⟩, ⟨230204443, 277632652, 515396076, 636637834⟩, ⟨466952375, 515396076, 916475290, 1073741824⟩, ⟨534186557, 706311130, 189937412, 195306122⟩⟩,
  ⟨⟨145700323, 253412070, 117897589, 238514013⟩, ⟨910223706, 959762862, 818543244, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨787286833, 834457684, 446209300, 631109661⟩, ⟨230204443, 277632652, 515396076, 636637834⟩, ⟨466952375, 515396076, 916475290, 1073741824⟩, ⟨706311130, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨145700323, 253412070, 117897589, 238514013⟩, ⟨794246712, 1073741824, 506591277, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨787286833, 854913356, 316034747, 515396076⟩, ⟨230204443, 277632652, 515396076, 636637834⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨145700323, 253412070, 117897589, 238514013⟩, ⟨794246712, 1073741824, 506591277, 847071704⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨787286833, 854913356, 515396076, 680612415⟩, ⟨230204443, 277632652, 515396076, 636637834⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩]

def front_2 : List Box8 := [
  ⟨⟨42627433, 279495114, 0, 139747556⟩, ⟨820651021, 1073741824, 847071704, 1007981134⟩, ⟨0, 139747556, 794246712, 1031114391⟩, ⟨821442881, 1073741824, 126918421, 279495114⟩, ⟨794246710, 806077315, 487031972, 630645827⟩, ⟨234534135, 279495112, 361593572, 570259690⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨534186557, 773268390, 189937412, 195306122⟩⟩,
  ⟨⟨42627433, 279495114, 0, 139747556⟩, ⟨820651021, 1073741824, 847071704, 1007981134⟩, ⟨139747556, 279495112, 794246712, 1031114391⟩, ⟨821442881, 1073741824, 126918421, 279495114⟩, ⟨794246710, 806077315, 487031972, 630645827⟩, ⟨234534135, 279495112, 361593572, 570259690⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨534186557, 773268390, 189937412, 195306122⟩⟩,
  ⟨⟨80072677, 242049870, 139747556, 267779546⟩, ⟨820651021, 1073741824, 847071704, 1007981134⟩, ⟨0, 139747556, 794246712, 1073741824⟩, ⟨821442881, 1073741824, 126918421, 279495114⟩, ⟨794246710, 806077315, 487031972, 630645827⟩, ⟨234534135, 279495112, 361593572, 626559741⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨534186557, 690256322, 189937412, 195306122⟩⟩,
  ⟨⟨80072677, 242049870, 139747556, 267779546⟩, ⟨820651021, 1073741824, 847071704, 1007981134⟩, ⟨139747556, 279495112, 794246712, 1073741824⟩, ⟨821442881, 1073741824, 126918421, 279495114⟩, ⟨794246710, 806077315, 487031972, 630645827⟩, ⟨234534135, 279495112, 361593572, 626559741⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨534186557, 690256322, 189937412, 195306122⟩⟩,
  ⟨⟨42627433, 145700323, 0, 216778037⟩, ⟨824664461, 1073741824, 847071704, 999767820⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨821442881, 1073741824, 126918421, 279495114⟩, ⟨794246710, 806077315, 487031972, 630054664⟩, ⟨233837634, 279495112, 361111293, 503098195⟩, ⟨515396076, 685154715, 794246712, 1073741824⟩, ⟨534186557, 634536478, 189937412, 195306122⟩⟩,
  ⟨⟨42627433, 145700323, 0, 216778037⟩, ⟨824664461, 1073741824, 847071704, 999767820⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨821442881, 1073741824, 126918421, 279495114⟩, ⟨794246710, 806077315, 487031972, 630054664⟩, ⟨233837634, 279495112, 503098195, 645085094⟩, ⟨515396076, 685154715, 794246712, 1073741824⟩, ⟨534186557, 634536478, 189937412, 195306122⟩⟩,
  ⟨⟨42627433, 145700323, 0, 216778037⟩, ⟨800981288, 937361557, 847071704, 1065581501⟩, ⟨120665419, 279495112, 821635944, 1057412249⟩, ⟨821442881, 1073741824, 126918421, 279495114⟩, ⟨794246710, 806077315, 487031972, 638326955⟩, ⟨233837634, 279495112, 436287177, 645085094⟩, ⟨685154715, 854913356, 816690418, 1073741824⟩, ⟨534186557, 634536478, 189937412, 195306122⟩⟩,
  ⟨⟨42627433, 145700323, 0, 216778037⟩, ⟨937361557, 1073741824, 847071704, 1065581501⟩, ⟨120665419, 279495112, 821635944, 1057412249⟩, ⟨821442881, 1073741824, 126918421, 279495114⟩, ⟨794246710, 806077315, 487031972, 638326955⟩, ⟨233837634, 279495112, 436287177, 645085094⟩, ⟨685154715, 854913356, 816690418, 1073741824⟩, ⟨534186557, 634536478, 189937412, 195306122⟩⟩,
  ⟨⟨145700323, 356425435, 0, 279495112⟩, ⟨800981288, 1073741824, 847071704, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨821442881, 1073741824, 126918421, 286152311⟩, ⟨794246710, 806077315, 487031972, 647944726⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨356425435, 567150547, 0, 279495112⟩, ⟨800981288, 1073741824, 847071704, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨821442881, 1073741824, 126918421, 286152311⟩, ⟨794246710, 806077315, 487031972, 647944726⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨145700323, 250682730, 123594852, 238514013⟩, ⟨800981288, 1073741824, 847071704, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨821442881, 1073741824, 126918421, 279495114⟩, ⟨794246710, 806077315, 487031972, 631582785⟩, ⟨235914720, 277632652, 515396076, 628533303⟩, ⟨515396076, 558345748, 794246712, 1073741824⟩, ⟨534186557, 741910660, 189937412, 195306122⟩⟩,
  ⟨⟨145700323, 250682730, 123594852, 238514013⟩, ⟨800981288, 1073741824, 847071704, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨821442881, 1073741824, 126918421, 279495114⟩, ⟨794246710, 806077315, 487031972, 631582785⟩, ⟨235914720, 277632652, 515396076, 628533303⟩, ⟨558345748, 854913356, 794246712, 1073741824⟩, ⟨534186557, 741910660, 189937412, 195306122⟩⟩,
  ⟨⟨49583399, 145700323, 0, 210926428⟩, ⟨800981288, 1073741824, 847071704, 1065581501⟩, ⟨0, 139747556, 794246712, 1073741824⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨806077315, 840629920, 405599003, 623498228⟩, ⟨245886257, 279495112, 380552273, 620571253⟩, ⟨295923131, 534186557, 794246712, 1073741824⟩, ⟨534186557, 630404357, 189937412, 195306122⟩⟩,
  ⟨⟨49583399, 145700323, 0, 210926428⟩, ⟨800981288, 1073741824, 847071704, 1065581501⟩, ⟨139747556, 279495112, 794246712, 1073741824⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨806077315, 840629920, 405599003, 623498228⟩, ⟨245886257, 279495112, 380552273, 620571253⟩, ⟨295923131, 534186557, 794246712, 1073741824⟩, ⟨534186557, 630404357, 189937412, 195306122⟩⟩,
  ⟨⟨49583399, 145700323, 0, 210926428⟩, ⟨800981288, 1073741824, 847071704, 1065581501⟩, ⟨0, 139747556, 794246712, 1031114391⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨806077315, 838806946, 415769870, 606958191⟩, ⟨246583983, 279495112, 380552273, 612697111⟩, ⟨295923131, 534186557, 794246712, 1073741824⟩, ⟨534186557, 630404357, 189937412, 195306122⟩⟩,
  ⟨⟨49583399, 145700323, 0, 210926428⟩, ⟨800981288, 1073741824, 847071704, 1065581501⟩, ⟨139747556, 279495112, 794246712, 1031114391⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨806077315, 838806946, 415769870, 606958191⟩, ⟨246583983, 279495112, 380552273, 612697111⟩, ⟨295923131, 534186557, 794246712, 1073741824⟩, ⟨534186557, 630404357, 189937412, 195306122⟩⟩,
  ⟨⟨145700323, 356425435, 0, 279495112⟩, ⟨800981288, 1073741824, 847071704, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨806077315, 854913356, 340482171, 656164991⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨335689826, 534186557, 797304730, 930048384⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨356425435, 567150547, 0, 279495112⟩, ⟨800981288, 1073741824, 847071704, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨806077315, 854913356, 340482171, 656164991⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨335689826, 534186557, 797304730, 930048384⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨145700323, 262148597, 96931067, 238514013⟩, ⟨811051221, 1073741824, 847071704, 1031114391⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨806077315, 835012758, 365926314, 599309988⟩, ⟨215308514, 277632652, 515396076, 656873501⟩, ⟨295923131, 534186557, 794246712, 1073741824⟩, ⟨534186557, 558345748, 189937412, 195306122⟩⟩,
  ⟨⟨145700323, 262148597, 96931067, 238514013⟩, ⟨811051221, 1073741824, 847071704, 1031114391⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨806077315, 835012758, 365926314, 599309988⟩, ⟨215308514, 277632652, 515396076, 656873501⟩, ⟨295923131, 534186557, 794246712, 1073741824⟩, ⟨558345748, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨42627433, 164490805, 0, 230802410⟩, ⟨800981288, 1073741824, 847071704, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 885091828, 0, 279495114⟩, ⟨806077315, 840411813, 413086892, 614242025⟩, ⟨243152787, 279495112, 372830390, 614049813⟩, ⟨534186557, 558345748, 794246712, 1073741824⟩, ⟨534186557, 651948747, 189937412, 195306122⟩⟩,
  ⟨⟨42627433, 164490805, 0, 230802410⟩, ⟨800981288, 1073741824, 847071704, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨885091828, 1073741824, 0, 279495114⟩, ⟨806077315, 840411813, 413086892, 614242025⟩, ⟨243152787, 279495112, 372830390, 614049813⟩, ⟨534186557, 558345748, 794246712, 1073741824⟩, ⟨534186557, 651948747, 189937412, 195306122⟩⟩,
  ⟨⟨42627433, 164490805, 0, 230802410⟩, ⟨800981288, 1073741824, 847071704, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨806077315, 840411813, 413086892, 614242025⟩, ⟨243152787, 279495112, 372830390, 614049813⟩, ⟨558345748, 706629552, 794246712, 1073741824⟩, ⟨534186557, 651948747, 189937412, 195306122⟩⟩,
  ⟨⟨42627433, 164490805, 0, 230802410⟩, ⟨800981288, 1073741824, 847071704, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨806077315, 840411813, 413086892, 614242025⟩, ⟨243152787, 279495112, 372830390, 614049813⟩, ⟨706629552, 854913356, 794246712, 1073741824⟩, ⟨534186557, 651948747, 189937412, 195306122⟩⟩,
  ⟨⟨164490805, 188649996, 0, 279495112⟩, ⟨800981288, 1073741824, 847071704, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨806077315, 854913356, 393080073, 656164991⟩, ⟨0, 279495112, 218828468, 534186557⟩, ⟨534186557, 854913356, 794246712, 1073741824⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨188649996, 567150547, 0, 279495112⟩, ⟨800981288, 1073741824, 847071704, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨806077315, 854913356, 393080073, 656164991⟩, ⟨0, 279495112, 218828468, 534186557⟩, ⟨534186557, 854913356, 794246712, 1073741824⟩, ⟨534186557, 878435702, 189937412, 195306122⟩⟩,
  ⟨⟨164490805, 208978417, 185595096, 225965249⟩, ⟨840093557, 1073741824, 847071704, 973184922⟩, ⟨6059711, 267225056, 794246712, 977427300⟩, ⟨794246710, 903882310, 0, 279495114⟩, ⟨806077315, 821196009, 439980515, 568867436⟩, ⟨252177683, 267435887, 534186557, 573488760⟩, ⟨534186557, 792433140, 794246712, 969882055⟩, ⟨534186557, 626965485, 189937412, 195306122⟩⟩,
  ⟨⟨164490805, 208978417, 185595096, 225965249⟩, ⟨840093557, 1073741824, 847071704, 973184922⟩, ⟨6059711, 267225056, 794246712, 977427300⟩, ⟨903882310, 1073741824, 0, 279495114⟩, ⟨806077315, 821196009, 439980515, 568867436⟩, ⟨252177683, 267435887, 534186557, 573488760⟩, ⟨534186557, 792433140, 794246712, 969882055⟩, ⟨534186557, 626965485, 189937412, 195306122⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234078167, 279495112, 921016813, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 472124163, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 515396076, 195306122, 214096604⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234078167, 279495112, 921016813, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 472124163, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 515396076, 195306122, 214096604⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234078167, 279495112, 921016813, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 472124163, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 199932582, 195306122, 214096604⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234078167, 279495112, 921016813, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 472124163, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 199932582, 195306122, 214096604⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234078167, 279495112, 921016813, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 472124163, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 515396076, 195306122, 214096604⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234078167, 279495112, 921016813, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 472124163, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 515396076, 195306122, 214096604⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234078167, 279495112, 921016813, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 472124163, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 199932582, 195306122, 214096604⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234078167, 279495112, 921016813, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 472124163, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 199932582, 195306122, 214096604⟩⟩,
  ⟨⟨472124163, 567150547, 0, 209973346⟩, ⟨930917681, 1073741824, 786086389, 825334167⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨913330766, 1010361756, 228931540, 272694098⟩, ⟨478967530, 575418243, 302010027, 724442345⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨472124163, 854913356, 794246712, 1073741824⟩, ⟨0, 257698038, 195306122, 214096604⟩⟩,
  ⟨⟨472124163, 567150547, 0, 209973346⟩, ⟨930917681, 1073741824, 786086389, 825334167⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨913330766, 1010361756, 228931540, 272694098⟩, ⟨478967530, 575418243, 302010027, 724442345⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨472124163, 854913356, 794246712, 1073741824⟩, ⟨257698038, 515396076, 195306122, 214096604⟩⟩,
  ⟨⟨503042753, 567150547, 0, 178117435⟩, ⟨947214498, 1073741824, 786086389, 815204622⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨928619950, 991844113, 238866406, 267711745⟩, ⟨478967530, 575418243, 302010027, 478115089⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨525811254, 854913356, 794246712, 1073741824⟩, ⟨14815783, 199932582, 195306122, 214096604⟩⟩,
  ⟨⟨503042753, 567150547, 0, 178117435⟩, ⟨947214498, 1073741824, 786086389, 815204622⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨928619950, 991844113, 238866406, 267711745⟩, ⟨478967530, 575418243, 478115089, 680709494⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨525811254, 854913356, 794246712, 1073741824⟩, ⟨14815783, 199932582, 195306122, 214096604⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 794246710, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨0, 515396076, 195306122, 214096604⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 794246710, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨0, 515396076, 195306122, 214096604⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨0, 515396076, 195306122, 214096604⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨0, 515396076, 195306122, 214096604⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨515396076, 859645220, 195306122, 214096604⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨515396076, 859645220, 195306122, 214096604⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨515396076, 859645220, 195306122, 214096604⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 828281222⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨364749980, 854913356, 794246712, 1073741824⟩, ⟨515396076, 859645220, 195306122, 214096604⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨998846671, 1073741824, 828281222, 838502806⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨997672025, 1073741824, 269207758, 279495114⟩, ⟨295923131, 787286833, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨533601902, 854913356, 794246712, 1073741824⟩, ⟨515396076, 859645220, 195306122, 214096604⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨998846671, 1073741824, 828281222, 838502806⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨997672025, 1073741824, 269207758, 279495114⟩, ⟨295923131, 787286833, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨533601902, 854913356, 794246712, 1073741824⟩, ⟨515396076, 859645220, 195306122, 214096604⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 854913356, 316034747, 680612415⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨515396076, 859645220, 195306122, 214096604⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 854913356, 316034747, 680612415⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨515396076, 859645220, 195306122, 214096604⟩⟩,
  ⟨⟨8160323, 145700323, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 854913356, 316034747, 680612415⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨515396076, 859645220, 195306122, 214096604⟩⟩,
  ⟨⟨145700323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 828281222, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨787286833, 854913356, 316034747, 680612415⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨515396076, 859645220, 195306122, 214096604⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨233740916, 279495112, 921256525, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 429822610, 214096604, 643919214⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨233740916, 279495112, 921256525, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 429822610, 214096604, 643919214⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨233740916, 279495112, 921256525, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 429822610, 214096604, 643919214⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨233740916, 279495112, 921256525, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨0, 429822610, 214096604, 643919214⟩⟩,
  ⟨⟨472124163, 567150547, 0, 209973346⟩, ⟨924081542, 1073741824, 786086389, 829532105⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨913330766, 1019330193, 230334407, 274162317⟩, ⟨478967530, 575418243, 302010027, 724442345⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨472124163, 854913356, 794246712, 1073741824⟩, ⟨0, 429822610, 214096604, 643919214⟩⟩,
  ⟨⟨472124163, 567150547, 0, 209973346⟩, ⟨924081542, 1073741824, 786086389, 829532105⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨913330766, 1019330193, 230334407, 274162317⟩, ⟨478967530, 575418243, 302010027, 724442345⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨472124163, 854913356, 794246712, 1073741824⟩, ⟨0, 429822610, 214096604, 643919214⟩⟩,
  ⟨⟨8160323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨0, 429822610, 214096604, 643919214⟩⟩,
  ⟨⟨8160323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨0, 429822610, 214096604, 643919214⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨794246710, 854913356, 899869400, 1073741824⟩, ⟨0, 429822610, 643919214, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨794246710, 854913356, 899869400, 1073741824⟩, ⟨0, 429822610, 643919214, 1073741824⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨794246710, 854913356, 899869400, 1073741824⟩, ⟨0, 429822610, 643919214, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨794246710, 854913356, 899869400, 1073741824⟩, ⟨0, 429822610, 643919214, 1073741824⟩⟩,
  ⟨⟨472124163, 567150547, 0, 209973346⟩, ⟨930905266, 1073741824, 786086389, 825341548⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨919313194, 1008033291, 232957757, 272249096⟩, ⟨478975402, 575418243, 302034076, 498408780⟩, ⟨0, 173872424, 218828468, 279495114⟩, ⟨472124163, 854913356, 794246712, 1073741824⟩, ⟨0, 429822610, 643919214, 1073741824⟩⟩,
  ⟨⟨472124163, 567150547, 0, 209973346⟩, ⟨930905266, 1073741824, 786086389, 825341548⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨919313194, 1008033291, 232957757, 272249096⟩, ⟨478975402, 575418243, 498408780, 724452750⟩, ⟨0, 173872424, 218828468, 279495114⟩, ⟨472124163, 854913356, 794246712, 1073741824⟩, ⟨0, 429822610, 643919214, 1073741824⟩⟩,
  ⟨⟨8160323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨0, 429822610, 643919214, 1073741824⟩⟩,
  ⟨⟨8160323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨0, 429822610, 643919214, 1073741824⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 279495112, 922210477, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 472124163, 777818693⟩, ⟨794246710, 838602706, 921186456, 1073741824⟩, ⟨429822610, 859645220, 214096604, 643919214⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 279495112, 922210477, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 472124163, 777818693⟩, ⟨794246710, 838602706, 921186456, 1073741824⟩, ⟨429822610, 859645220, 214096604, 643919214⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 279495112, 922210477, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 472124163, 777818693⟩, ⟨794246710, 838602706, 921186456, 1073741824⟩, ⟨429822610, 859645220, 214096604, 643919214⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234852652, 279495112, 922210477, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 472124163, 777818693⟩, ⟨794246710, 838602706, 921186456, 1073741824⟩, ⟨429822610, 859645220, 214096604, 643919214⟩⟩,
  ⟨⟨8160323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨429822610, 859645220, 214096604, 643919214⟩⟩,
  ⟨⟨8160323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨429822610, 859645220, 214096604, 643919214⟩⟩,
  ⟨⟨8160323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨429822610, 859645220, 214096604, 643919214⟩⟩,
  ⟨⟨8160323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨429822610, 859645220, 214096604, 643919214⟩⟩,
  ⟨⟨8160323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨429822610, 859645220, 643919214, 1073741824⟩⟩,
  ⟨⟨8160323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨429822610, 859645220, 643919214, 1073741824⟩⟩,
  ⟨⟨8160323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨429822610, 859645220, 643919214, 1073741824⟩⟩,
  ⟨⟨8160323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨429822610, 859645220, 643919214, 1073741824⟩⟩,
  ⟨⟨8160323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨837909184, 1073741824, 150001616, 279495114⟩, ⟨295923131, 575418243, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨429822610, 859645220, 643919214, 1073741824⟩⟩,
  ⟨⟨8160323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨837909184, 1073741824, 150001616, 279495114⟩, ⟨295923131, 575418243, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨429822610, 859645220, 643919214, 1073741824⟩⟩,
  ⟨⟨8160323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨429822610, 859645220, 643919214, 1073741824⟩⟩,
  ⟨⟨8160323, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨429822610, 859645220, 643919214, 1073741824⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234078167, 279495112, 921016813, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 472124163, 624971429⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨859645220, 878435702, 195306122, 355351099⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234078167, 279495112, 921016813, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 624971429, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨859645220, 878435702, 195306122, 355351099⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234078167, 279495112, 921016813, 1073741824⟩, ⟨794246710, 1031114391, 0, 276225308⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 472124163, 624971429⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨859645220, 878435702, 355351099, 515396076⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234078167, 279495112, 921016813, 1073741824⟩, ⟨794246710, 1031114391, 0, 276225308⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 624971429, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨859645220, 878435702, 355351099, 515396076⟩⟩,
  ⟨⟨120121579, 279495114, 0, 252365459⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234078167, 279495112, 921016813, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨42627433, 279495112, 472124163, 624971429⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨859645220, 878435702, 195306122, 355351099⟩⟩,
  ⟨⟨120121579, 279495114, 0, 252365459⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234078167, 279495112, 921016813, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨42627433, 279495112, 624971429, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨859645220, 878435702, 195306122, 355351099⟩⟩,
  ⟨⟨120121579, 279495114, 0, 252365459⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234078167, 279495112, 921016813, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨42627433, 279495112, 472124163, 624971429⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨859645220, 878435702, 355351099, 515396076⟩⟩,
  ⟨⟨120121579, 279495114, 0, 252365459⟩, ⟨794246712, 1073741824, 506591277, 786086389⟩, ⟨234078167, 279495112, 921016813, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨42627433, 279495112, 624971429, 777818693⟩, ⟨794246710, 839553058, 921186456, 1073741824⟩, ⟨859645220, 878435702, 355351099, 515396076⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨803333046, 1073741824, 794246710, 994894788⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 195306122, 515396076⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨803333046, 1073741824, 794246710, 994894788⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 195306122, 515396076⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨803333046, 1073741824, 794246710, 994894788⟩, ⟨0, 153331638, 794246712, 839132097⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 153380821, 234586862, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 195306122, 515396076⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨803333046, 1073741824, 794246710, 994894788⟩, ⟨0, 153331638, 794246712, 839132097⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 153380821, 234586862, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 195306122, 515396076⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨859645220, 878435702, 195306122, 515396076⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨859645220, 878435702, 195306122, 515396076⟩⟩]

def front_3 : List Box8 := [
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 794246710, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 195306122, 515396076⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 794246710, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 195306122, 515396076⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 794246710, 1065581501⟩, ⟨0, 153639448, 794246712, 839072157⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 153945383, 234526922, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 195306122, 515396076⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 794246710, 1065581501⟩, ⟨0, 153639448, 794246712, 839072157⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 153945383, 234526922, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 195306122, 515396076⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨859645220, 878435702, 195306122, 515396076⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 786086389, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨859645220, 878435702, 195306122, 515396076⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 885091828⟩, ⟨0, 153839203, 794246712, 839250311⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 153380821, 234705075, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 885091828⟩, ⟨0, 153839203, 794246712, 839250311⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 153380821, 234705075, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1031114391, 0, 279495114⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 885091828⟩, ⟨0, 153009046, 794246712, 838512030⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 155703457, 233966795, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 885091828⟩, ⟨0, 153009046, 794246712, 838512030⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 155703457, 233966795, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨575418243, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨798896412, 970350777, 50769266, 259668655⟩, ⟨295923131, 515396076, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 736803494⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨798896412, 970350777, 50769266, 259668655⟩, ⟨295923131, 515396076, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 736803494⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 515396076, 218828468, 498323581⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 758984375⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 515396076, 498323581, 777818693⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 758984375⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨798896412, 970350777, 50769266, 259668655⟩, ⟨295923131, 515396076, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 736803494⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨798896412, 970350777, 50769266, 259668655⟩, ⟨295923131, 515396076, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 736803494⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 498323581, 777818693⟩, ⟨0, 279495112, 218828468, 777818693⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 218828468, 498323581⟩, ⟨0, 153989388, 233248337, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 498323581, 777818693⟩, ⟨0, 153989388, 233248337, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨84016560, 202510929, 0, 228465049⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨87262578, 279495112, 808218264, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 279495112, 273673901, 515871900⟩, ⟨515396076, 710773643, 794246712, 837015391⟩, ⟨859645220, 878435702, 515396076, 758984375⟩⟩,
  ⟨⟨84016560, 202510929, 0, 228465049⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨87262578, 279495112, 808218264, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 279495112, 515871900, 758069900⟩, ⟨515396076, 710773643, 794246712, 837015391⟩, ⟨859645220, 878435702, 515396076, 758984375⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 218828468, 243505318⟩, ⟨0, 279495112, 218828468, 762678935⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 243505318, 777818693⟩, ⟨0, 279495112, 218828468, 762678935⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨859645220, 878435702, 515396076, 1073741824⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨867516953, 1061216786, 794376706, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1031114391, 0, 277607665⟩, ⟨312218238, 575418243, 238352069, 498323581⟩, ⟨0, 279495112, 218828468, 358576025⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨867516953, 1061216786, 794376706, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1031114391, 0, 277607665⟩, ⟨312218238, 575418243, 238352069, 498323581⟩, ⟨0, 279495112, 358576025, 498323581⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨8160323, 279495114, 0, 139747556⟩, ⟨867516953, 1061216786, 794376706, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1031114391, 0, 277607665⟩, ⟨312218238, 575418243, 238352069, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨8160323, 279495114, 139747556, 279495112⟩, ⟨867516953, 1061216786, 794376706, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1031114391, 0, 277607665⟩, ⟨312218238, 575418243, 238352069, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨225619601, 287655435, 0, 175581833⟩, ⟨867516953, 1065218330, 794376706, 885091828⟩, ⟨0, 139747556, 794246712, 1031114391⟩, ⟨784046165, 846548531, 27027761, 177759453⟩, ⟨336238144, 575418243, 498323581, 644560442⟩, ⟨0, 272699656, 218828468, 437066609⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 231593805, 382890183⟩⟩,
  ⟨⟨225619601, 287655435, 0, 175581833⟩, ⟨867516953, 1065218330, 794376706, 885091828⟩, ⟨139747556, 279495112, 794246712, 1031114391⟩, ⟨784046165, 846548531, 27027761, 177759453⟩, ⟨336238144, 575418243, 498323581, 644560442⟩, ⟨0, 272699656, 218828468, 437066609⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 231593805, 382890183⟩⟩,
  ⟨⟨237724495, 287655435, 0, 159429634⟩, ⟨867516953, 1065218330, 794376706, 885091828⟩, ⟨0, 268626688, 794246712, 996558789⟩, ⟨795556600, 846548531, 27027761, 162790436⟩, ⟨336238144, 575418243, 498323581, 644560442⟩, ⟨0, 136349827, 218828468, 437066609⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 382890183, 534186557⟩⟩,
  ⟨⟨237724495, 287655435, 0, 159429634⟩, ⟨867516953, 1065218330, 794376706, 885091828⟩, ⟨0, 268626688, 794246712, 996558789⟩, ⟨795556600, 846548531, 27027761, 162790436⟩, ⟨336238144, 575418243, 498323581, 644560442⟩, ⟨136349827, 272699656, 218828468, 437066609⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 382890183, 534186557⟩⟩,
  ⟨⟨227087445, 279495114, 23362814, 164964584⟩, ⟨867516953, 1065218330, 794376706, 885091828⟩, ⟨0, 139747556, 794246712, 1073741824⟩, ⟨784046165, 836327377, 27027761, 164574894⟩, ⟨336238144, 575418243, 498323581, 601617661⟩, ⟨0, 272699656, 437066609, 655304752⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 231593805, 382890183⟩⟩,
  ⟨⟨227087445, 279495114, 23362814, 164964584⟩, ⟨867516953, 1065218330, 794376706, 885091828⟩, ⟨139747556, 279495112, 794246712, 1073741824⟩, ⟨784046165, 836327377, 27027761, 164574894⟩, ⟨336238144, 575418243, 498323581, 601617661⟩, ⟨0, 272699656, 437066609, 655304752⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 231593805, 382890183⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨867516953, 1061141283, 794376706, 885091828⟩, ⟨0, 152010271, 794246712, 839198875⟩, ⟨784046165, 928893995, 0, 251580918⟩, ⟨295923131, 575418243, 218828468, 358576025⟩, ⟨0, 151839349, 234653639, 279495114⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨867516953, 1061141283, 794376706, 885091828⟩, ⟨0, 152010271, 794246712, 839198875⟩, ⟨784046165, 928893995, 0, 251580918⟩, ⟨295923131, 575418243, 358576025, 498323581⟩, ⟨0, 151839349, 234653639, 279495114⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨867516953, 1061141283, 794376706, 885091828⟩, ⟨0, 152010271, 794246712, 839198875⟩, ⟨928893995, 1073741824, 0, 143076155⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 151839349, 234653639, 279495114⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨867516953, 1061141283, 794376706, 885091828⟩, ⟨0, 152010271, 794246712, 839198875⟩, ⟨928893995, 1073741824, 143076155, 286152311⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 151839349, 234653639, 279495114⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨287655435, 427402990, 0, 279495112⟩, ⟨867516953, 1061141283, 794376706, 885091828⟩, ⟨0, 152010271, 794246712, 839198875⟩, ⟨784046165, 928893995, 0, 251580918⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 151839349, 234653639, 279495114⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨427402990, 567150547, 0, 279495112⟩, ⟨867516953, 1061141283, 794376706, 885091828⟩, ⟨0, 152010271, 794246712, 839198875⟩, ⟨784046165, 928893995, 0, 251580918⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 151839349, 234653639, 279495114⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨364749980, 567150547, 0, 268652098⟩, ⟨867516953, 1061141283, 794376706, 885091828⟩, ⟨0, 152010271, 794246712, 839198875⟩, ⟨928893995, 1073741824, 0, 143076155⟩, ⟨295923131, 547930570, 498323581, 777818693⟩, ⟨0, 151839349, 234653639, 279495114⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨364749980, 567150547, 0, 268652098⟩, ⟨867516953, 1061141283, 794376706, 885091828⟩, ⟨0, 152010271, 794246712, 839198875⟩, ⟨928893995, 1073741824, 143076155, 286152311⟩, ⟨295923131, 547930570, 498323581, 777818693⟩, ⟨0, 151839349, 234653639, 279495114⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 688322196⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 688322196, 870053117⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 695841553⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1031114391, 0, 277607665⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 695841553, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1031114391, 0, 277607665⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 688322196⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 688322196, 870053117⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 695841553⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1031114391, 0, 277607665⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 695841553, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1031114391, 0, 277607665⟩, ⟨295923131, 575418243, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨225619601, 287655435, 0, 175581833⟩, ⟨794246712, 1073741824, 506591277, 688322196⟩, ⟨0, 279495112, 794246712, 1031114391⟩, ⟨784046165, 846548531, 27027761, 177759453⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 272699656, 218828468, 437066609⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨225619601, 287655435, 0, 175581833⟩, ⟨794246712, 1073741824, 688322196, 870053117⟩, ⟨0, 279495112, 794246712, 1031114391⟩, ⟨784046165, 846548531, 27027761, 177759453⟩, ⟨295923131, 575418243, 498323581, 777818693⟩, ⟨0, 272699656, 218828468, 437066609⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨227249571, 287655435, 0, 175581833⟩, ⟨794246712, 1073741824, 506591277, 695841553⟩, ⟨0, 279495112, 794246712, 1031114391⟩, ⟨785486919, 844133027, 34999617, 174645572⟩, ⟨314390754, 575418243, 498323581, 634341478⟩, ⟨0, 272699656, 218828468, 437066609⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨227249571, 287655435, 0, 175581833⟩, ⟨794246712, 1073741824, 695841553, 885091828⟩, ⟨0, 279495112, 794246712, 1031114391⟩, ⟨785486919, 844133027, 34999617, 174645572⟩, ⟨314390754, 575418243, 498323581, 634341478⟩, ⟨0, 272699656, 218828468, 437066609⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨867516953, 1061138227, 794376706, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 928893995, 0, 286152311⟩, ⟨575418243, 838268221, 239089812, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨867516953, 1061138227, 794376706, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨928893995, 1073741824, 0, 286152311⟩, ⟨575418243, 838268221, 239089812, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨867516953, 1061138227, 794376706, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 928893995, 0, 286152311⟩, ⟨575418243, 838268221, 239089812, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨867516953, 1061138227, 794376706, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨928893995, 1073741824, 0, 286152311⟩, ⟨575418243, 838268221, 239089812, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨150001616, 279495114, 0, 235832640⟩, ⟨867516953, 1061138227, 794376706, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 928893995, 0, 286152311⟩, ⟨575418243, 838268221, 239089812, 498323581⟩, ⟨0, 279495112, 498323581, 762678935⟩, ⟨379085553, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨150001616, 279495114, 0, 235832640⟩, ⟨867516953, 1061138227, 794376706, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨928893995, 1073741824, 0, 286152311⟩, ⟨575418243, 838268221, 239089812, 498323581⟩, ⟨0, 279495112, 498323581, 762678935⟩, ⟨379085553, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨150001616, 279495114, 0, 235832640⟩, ⟨867516953, 1061138227, 794376706, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 928893995, 0, 286152311⟩, ⟨575418243, 838268221, 239089812, 498323581⟩, ⟨0, 279495112, 498323581, 762678935⟩, ⟨379085553, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨150001616, 279495114, 0, 235832640⟩, ⟨867516953, 1061138227, 794376706, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨928893995, 1073741824, 0, 286152311⟩, ⟨575418243, 838268221, 239089812, 498323581⟩, ⟨0, 279495112, 498323581, 762678935⟩, ⟨379085553, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨229957100, 287655435, 0, 170069713⟩, ⟨875524171, 1057058351, 794376706, 876541882⟩, ⟨0, 139747556, 794246712, 1031114391⟩, ⟨786272291, 844372099, 41862717, 174082241⟩, ⟨575418243, 789876195, 498323581, 625030969⟩, ⟨15718361, 272699656, 233367422, 437066609⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 233461488, 315250542⟩⟩,
  ⟨⟨229957100, 287655435, 0, 170069713⟩, ⟨875524171, 1057058351, 794376706, 876541882⟩, ⟨139747556, 279495112, 794246712, 1031114391⟩, ⟨786272291, 844372099, 41862717, 174082241⟩, ⟨575418243, 789876195, 498323581, 625030969⟩, ⟨15718361, 272699656, 233367422, 437066609⟩, ⟨364749980, 575418243, 802853686, 1073741824⟩, ⟨878435702, 1073741824, 233461488, 315250542⟩⟩,
  ⟨⟨241223863, 287655435, 0, 155838860⟩, ⟨867516953, 1061155356, 794376706, 885091828⟩, ⟨0, 259332455, 794246712, 969510369⟩, ⟨797399587, 844372099, 41862717, 159709260⟩, ⟨575418243, 745410413, 498323581, 579050175⟩, ⟨22496920, 265246711, 230317180, 410223064⟩, ⟨364749980, 575418243, 802853686, 938297756⟩, ⟨878435702, 1073741824, 315250542, 534186557⟩⟩,
  ⟨⟨241223863, 287655435, 0, 155838860⟩, ⟨867516953, 1061155356, 794376706, 885091828⟩, ⟨0, 259332455, 794246712, 969510369⟩, ⟨797399587, 844372099, 41862717, 159709260⟩, ⟨575418243, 745410413, 498323581, 579050175⟩, ⟨22496920, 265246711, 230317180, 410223064⟩, ⟨364749980, 575418243, 938297756, 1073741824⟩, ⟨878435702, 1073741824, 315250542, 534186557⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 695841553⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 695841553, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 695841553⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 695841553, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨118201321, 279495114, 0, 253270540⟩, ⟨794246712, 1073741824, 506591277, 695841553⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨118201321, 279495114, 0, 253270540⟩, ⟨794246712, 1073741824, 695841553, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨118201321, 279495114, 0, 253270540⟩, ⟨794246712, 1073741824, 506591277, 695841553⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨118201321, 279495114, 0, 253270540⟩, ⟨794246712, 1073741824, 695841553, 885091828⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨575418243, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨229639395, 287655435, 0, 170483249⟩, ⟨794246712, 1073741824, 506591277, 688322196⟩, ⟨0, 279495112, 794246712, 1031114391⟩, ⟨786272291, 842821769, 41862717, 174229858⟩, ⟨575418243, 787725506, 498323581, 619680738⟩, ⟨22692100, 272699656, 233614165, 437066609⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨229639395, 287655435, 0, 170483249⟩, ⟨794246712, 1073741824, 688322196, 870053117⟩, ⟨0, 279495112, 794246712, 1031114391⟩, ⟨786272291, 842821769, 41862717, 174229858⟩, ⟨575418243, 787725506, 498323581, 619680738⟩, ⟨22692100, 272699656, 233614165, 437066609⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨229639395, 287655435, 0, 170483249⟩, ⟨794246712, 1073741824, 506591277, 695841553⟩, ⟨0, 279495112, 794246712, 1031114391⟩, ⟨786272291, 842316723, 44658408, 174229858⟩, ⟨575418243, 787871162, 498323581, 619426839⟩, ⟨22692100, 272699656, 233614165, 437066609⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨229639395, 287655435, 0, 170483249⟩, ⟨794246712, 1073741824, 695841553, 885091828⟩, ⟨0, 279495112, 794246712, 1031114391⟩, ⟨786272291, 842316723, 44658408, 174229858⟩, ⟨575418243, 787871162, 498323581, 619426839⟩, ⟨22692100, 272699656, 233614165, 437066609⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨8160323, 287655435, 0, 139747556⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 232027085, 794246712, 917918367⟩, ⟨794246710, 963709592, 0, 259668655⟩, ⟨311062889, 515396076, 225349483, 485605738⟩, ⟨0, 242049870, 218828468, 358576025⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨8160323, 287655435, 139747556, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 232027085, 794246712, 917918367⟩, ⟨794246710, 963709592, 0, 259668655⟩, ⟨311062889, 515396076, 225349483, 485605738⟩, ⟨0, 242049870, 218828468, 358576025⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨8160323, 279495114, 0, 139747556⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 963709592, 0, 259668655⟩, ⟨311062889, 515396076, 225349483, 485605738⟩, ⟨0, 279495112, 358576025, 498323581⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨8160323, 279495114, 139747556, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 963709592, 0, 259668655⟩, ⟨311062889, 515396076, 225349483, 485605738⟩, ⟨0, 279495112, 358576025, 498323581⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨237468623, 287655435, 0, 162949708⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 233164374, 794246712, 919625333⟩, ⟨796497134, 845000846, 35396341, 160608478⟩, ⟨336811458, 515396076, 485605738, 600791437⟩, ⟨0, 236171773, 228548005, 358576025⟩, ⟨295923131, 435670688, 794246712, 1073741824⟩, ⟨878435702, 1067217343, 332940331, 534186557⟩⟩,
  ⟨⟨237468623, 287655435, 0, 162949708⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 233164374, 794246712, 919625333⟩, ⟨796497134, 845000846, 35396341, 160608478⟩, ⟨336811458, 515396076, 485605738, 600791437⟩, ⟨0, 236171773, 228548005, 358576025⟩, ⟨435670688, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1067217343, 332940331, 534186557⟩⟩,
  ⟨⟨237468623, 279495114, 0, 147398003⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 139747556, 794246712, 1073741824⟩, ⟨796497134, 836320579, 35396341, 147474305⟩, ⟨336811458, 515396076, 485605738, 621376324⟩, ⟨0, 279495112, 358576025, 498323581⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨237468623, 279495114, 0, 147398003⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨139747556, 279495112, 794246712, 1073741824⟩, ⟨796497134, 836320579, 35396341, 147474305⟩, ⟨336811458, 515396076, 485605738, 621376324⟩, ⟨0, 279495112, 358576025, 498323581⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨8160323, 269244123, 0, 139747556⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 139747556, 794246712, 1073741824⟩, ⟨794246710, 961182014, 0, 259668655⟩, ⟨311062889, 515396076, 225349483, 485605738⟩, ⟨0, 270888138, 498323581, 708991844⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨8160323, 269244123, 0, 139747556⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨139747556, 279495112, 794246712, 1073741824⟩, ⟨794246710, 961182014, 0, 259668655⟩, ⟨311062889, 515396076, 225349483, 485605738⟩, ⟨0, 270888138, 498323581, 708991844⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨77756708, 242049870, 139747556, 268461195⟩, ⟨812369595, 1030995239, 885091828, 1065581501⟩, ⟨0, 139747556, 794246712, 1073741824⟩, ⟨794246710, 923740208, 0, 235832640⟩, ⟨448301665, 515396076, 248319633, 279495114⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨452285353, 575418243, 794246712, 833260654⟩, ⟨878435702, 940055090, 352409039, 534186557⟩⟩,
  ⟨⟨77756708, 242049870, 139747556, 268461195⟩, ⟨812369595, 1030995239, 885091828, 1065581501⟩, ⟨139747556, 279495112, 794246712, 1073741824⟩, ⟨794246710, 923740208, 0, 235832640⟩, ⟨448301665, 515396076, 248319633, 279495114⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨452285353, 575418243, 794246712, 833260654⟩, ⟨878435702, 940055090, 352409039, 534186557⟩⟩,
  ⟨⟨287655435, 427402990, 0, 139747556⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨313772446, 515396076, 245836519, 498323581⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨287655435, 427402990, 139747556, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨313772446, 515396076, 245836519, 498323581⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩]

def front_4 : List Box8 := [
  ⟨⟨427402990, 567150547, 0, 242049870⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨295923131, 435670688, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨427402990, 567150547, 0, 242049870⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨435670688, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨287655435, 427402990, 0, 139747556⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨933994268, 987337107, 0, 164233574⟩, ⟨319032078, 515396076, 241707943, 498323581⟩, ⟨0, 151961501, 233711496, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨287655435, 427402990, 139747556, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨933994268, 987337107, 0, 164233574⟩, ⟨319032078, 515396076, 241707943, 498323581⟩, ⟨0, 151961501, 233711496, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨427402990, 567150547, 0, 242049870⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨295923131, 435670688, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨427402990, 567150547, 0, 242049870⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨435670688, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨287655435, 427402990, 0, 273872265⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨313309812, 515396076, 498323581, 771297679⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨295923131, 435670688, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨287655435, 427402990, 0, 273872265⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨313309812, 515396076, 498323581, 771297679⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨435670688, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨427402990, 567150547, 0, 242049870⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨295923131, 515396076, 498323581, 771297679⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨295923131, 435670688, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨427402990, 567150547, 0, 242049870⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨295923131, 515396076, 498323581, 771297679⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨435670688, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨371168734, 567150547, 0, 266726541⟩, ⟨812369595, 1030995239, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨311062889, 515396076, 498323581, 634810628⟩, ⟨0, 150904642, 235255834, 279495114⟩, ⟨295923131, 435670688, 831691954, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨371168734, 567150547, 0, 266726541⟩, ⟨812369595, 1030995239, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨311062889, 515396076, 634810628, 771297679⟩, ⟨0, 150904642, 235255834, 279495114⟩, ⟨295923131, 435670688, 831691954, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨371168734, 567150547, 0, 266726541⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨295923131, 515396076, 498323581, 634810628⟩, ⟨0, 150904642, 235255834, 279495114⟩, ⟨435670688, 575418243, 818351263, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨371168734, 567150547, 0, 266726541⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨295923131, 515396076, 634810628, 771297679⟩, ⟨0, 150904642, 235255834, 279495114⟩, ⟨435670688, 575418243, 818351263, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 963709592, 0, 259668655⟩, ⟨311062889, 515396076, 225349483, 485605738⟩, ⟨0, 279495112, 218828468, 358576025⟩, ⟨575418243, 715165799, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 963709592, 0, 259668655⟩, ⟨311062889, 515396076, 225349483, 485605738⟩, ⟨0, 279495112, 358576025, 498323581⟩, ⟨575418243, 715165799, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨235096176, 279495114, 0, 151153254⟩, ⟨812369595, 943055711, 885091828, 1065581501⟩, ⟨155403857, 274092873, 837909186, 1019055301⟩, ⟨794246710, 838585838, 0, 151060188⟩, ⟨336340073, 515396076, 335383086, 485605738⟩, ⟨0, 259608894, 322369479, 498323581⟩, ⟨715165799, 830122485, 831691954, 998068422⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨235096176, 279495114, 0, 151153254⟩, ⟨943055711, 1073741824, 885091828, 1065581501⟩, ⟨155403857, 274092873, 837909186, 1019055301⟩, ⟨794246710, 838585838, 0, 151060188⟩, ⟨336340073, 515396076, 335383086, 485605738⟩, ⟨0, 259608894, 322369479, 498323581⟩, ⟨715165799, 830122485, 831691954, 998068422⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨237468623, 287655435, 0, 162949708⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨796497134, 845000846, 35396341, 160608478⟩, ⟨336811458, 515396076, 485605738, 621376324⟩, ⟨0, 279495112, 218828468, 358576025⟩, ⟨575418243, 715165799, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨237468623, 287655435, 0, 162949708⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨796497134, 845000846, 35396341, 160608478⟩, ⟨336811458, 515396076, 485605738, 621376324⟩, ⟨0, 279495112, 358576025, 498323581⟩, ⟨575418243, 715165799, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨8160323, 279495114, 0, 139747556⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 961182014, 0, 259668655⟩, ⟨311062889, 515396076, 225349483, 485605738⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 715165799, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨8160323, 279495114, 139747556, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 961182014, 0, 259668655⟩, ⟨311062889, 515396076, 225349483, 485605738⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 715165799, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨248262823, 265689318, 86799384, 128413510⟩, ⟨812369595, 943055711, 885091828, 1065581501⟩, ⟨174588719, 271242569, 855484412, 1006325299⟩, ⟨794246710, 810945859, 0, 95161961⟩, ⟨330528636, 515396076, 374266987, 485605738⟩, ⟨0, 155111554, 498323581, 545315095⟩, ⟨715165799, 826131771, 831691954, 993282551⟩, ⟨878435702, 1073741824, 324267317, 476170730⟩⟩,
  ⟨⟨248262823, 265689318, 86799384, 128413510⟩, ⟨943055711, 1073741824, 885091828, 1065581501⟩, ⟨174588719, 271242569, 855484412, 1006325299⟩, ⟨794246710, 810945859, 0, 95161961⟩, ⟨330528636, 515396076, 374266987, 485605738⟩, ⟨0, 155111554, 498323581, 545315095⟩, ⟨715165799, 826131771, 831691954, 993282551⟩, ⟨878435702, 1073741824, 324267317, 476170730⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨515396076, 685154715, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨685154715, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨54892575, 279495114, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨515396076, 685154715, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨54892575, 279495114, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨685154715, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨238013523, 287655435, 0, 159012653⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 259371196, 794246712, 969606809⟩, ⟨795800938, 845697042, 29434380, 161595469⟩, ⟨515396076, 740626062, 498323581, 574333862⟩, ⟨0, 265246711, 218828468, 410223064⟩, ⟨295923131, 515396076, 800767726, 937254776⟩, ⟨878435702, 1073741824, 315250542, 534186557⟩⟩,
  ⟨⟨238013523, 287655435, 0, 159012653⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 259371196, 794246712, 969606809⟩, ⟨795800938, 845697042, 29434380, 161595469⟩, ⟨515396076, 740626062, 498323581, 574333862⟩, ⟨0, 265246711, 218828468, 410223064⟩, ⟨295923131, 515396076, 937254776, 1073741824⟩, ⟨878435702, 1073741824, 315250542, 534186557⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨515396076, 685154715, 218828468, 498323581⟩, ⟨0, 153989388, 233248337, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 311062889, 534186557⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨515396076, 685154715, 218828468, 498323581⟩, ⟨0, 153989388, 233248337, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 311062889, 534186557⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨515396076, 685154715, 498323581, 777818693⟩, ⟨0, 153989388, 233248337, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 311062889, 534186557⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨515396076, 685154715, 498323581, 777818693⟩, ⟨0, 153989388, 233248337, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 311062889, 534186557⟩⟩,
  ⟨⟨84330898, 202510929, 0, 228243209⟩, ⟨812369595, 943055711, 885091828, 1065581501⟩, ⟨86380057, 245872972, 807929852, 940835840⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 279495112, 273673901, 515871900⟩, ⟨515396076, 641662545, 795199787, 837482333⟩, ⟨878435702, 1031101500, 324267317, 534186557⟩⟩,
  ⟨⟨84330898, 202510929, 0, 228243209⟩, ⟨943055711, 1073741824, 885091828, 1065581501⟩, ⟨86380057, 245872972, 807929852, 940835840⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 279495112, 273673901, 515871900⟩, ⟨515396076, 641662545, 795199787, 837482333⟩, ⟨878435702, 1031101500, 324267317, 534186557⟩⟩,
  ⟨⟨84330898, 202510929, 0, 228243209⟩, ⟨812369595, 943055711, 885091828, 1065581501⟩, ⟨86380057, 244436660, 940835840, 1073741824⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 230462975, 414253175, 515871900⟩, ⟨515396076, 659358610, 794246712, 837482333⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨84330898, 202510929, 0, 228243209⟩, ⟨943055711, 1073741824, 885091828, 1065581501⟩, ⟨86380057, 244436660, 940835840, 1073741824⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 230462975, 414253175, 515871900⟩, ⟨515396076, 659358610, 794246712, 837482333⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨84330898, 202510929, 0, 228243209⟩, ⟨812369595, 943055711, 885091828, 1065581501⟩, ⟨86380057, 245872972, 807929852, 940835840⟩, ⟨933994268, 1073741824, 0, 248106717⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 279495112, 273673901, 515871900⟩, ⟨515396076, 642235574, 795152937, 837482333⟩, ⟨878435702, 1031101500, 324267317, 534186557⟩⟩,
  ⟨⟨84330898, 202510929, 0, 228243209⟩, ⟨943055711, 1073741824, 885091828, 1065581501⟩, ⟨86380057, 245872972, 807929852, 940835840⟩, ⟨933994268, 1073741824, 0, 248106717⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 279495112, 273673901, 515871900⟩, ⟨515396076, 642235574, 795152937, 837482333⟩, ⟨878435702, 1031101500, 324267317, 534186557⟩⟩,
  ⟨⟨84330898, 202510929, 0, 228243209⟩, ⟨812369595, 943055711, 885091828, 1065581501⟩, ⟨86380057, 244436660, 940835840, 1073741824⟩, ⟨933994268, 1073741824, 0, 248106717⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 230462975, 414253175, 515871900⟩, ⟨515396076, 664303229, 794246712, 837482333⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨84330898, 202510929, 0, 228243209⟩, ⟨943055711, 1073741824, 885091828, 1065581501⟩, ⟨86380057, 244436660, 940835840, 1073741824⟩, ⟨933994268, 1073741824, 0, 248106717⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 230462975, 414253175, 515871900⟩, ⟨515396076, 664303229, 794246712, 837482333⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨84330898, 202510929, 0, 228243209⟩, ⟨812369595, 943055711, 885091828, 1065581501⟩, ⟨86380057, 245872972, 807929852, 940835840⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 279495112, 515871900, 758069900⟩, ⟨515396076, 641662545, 795199787, 837482333⟩, ⟨878435702, 1031101500, 324267317, 534186557⟩⟩,
  ⟨⟨84330898, 202510929, 0, 228243209⟩, ⟨943055711, 1073741824, 885091828, 1065581501⟩, ⟨86380057, 245872972, 807929852, 940835840⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 279495112, 515871900, 758069900⟩, ⟨515396076, 641662545, 795199787, 837482333⟩, ⟨878435702, 1031101500, 324267317, 534186557⟩⟩,
  ⟨⟨84330898, 202510929, 0, 228243209⟩, ⟨812369595, 943055711, 885091828, 1065581501⟩, ⟨86380057, 279495112, 940835840, 1073741824⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 279495112, 515871900, 758069900⟩, ⟨515396076, 716571386, 794246712, 837482333⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨84330898, 202510929, 0, 228243209⟩, ⟨943055711, 1073741824, 885091828, 1065581501⟩, ⟨86380057, 279495112, 940835840, 1073741824⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 279495112, 515871900, 758069900⟩, ⟨515396076, 716571386, 794246712, 837482333⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨84330898, 202510929, 0, 228243209⟩, ⟨812369595, 943055711, 885091828, 1065581501⟩, ⟨86380057, 245872972, 807929852, 940835840⟩, ⟨933994268, 1073741824, 0, 248106717⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 279495112, 515871900, 758069900⟩, ⟨515396076, 642235574, 795152937, 837482333⟩, ⟨878435702, 1031101500, 324267317, 534186557⟩⟩,
  ⟨⟨84330898, 202510929, 0, 228243209⟩, ⟨943055711, 1073741824, 885091828, 1065581501⟩, ⟨86380057, 245872972, 807929852, 940835840⟩, ⟨933994268, 1073741824, 0, 248106717⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 279495112, 515871900, 758069900⟩, ⟨515396076, 642235574, 795152937, 837482333⟩, ⟨878435702, 1031101500, 324267317, 534186557⟩⟩,
  ⟨⟨84330898, 202510929, 0, 228243209⟩, ⟨812369595, 943055711, 885091828, 1065581501⟩, ⟨86380057, 279495112, 940835840, 1073741824⟩, ⟨933994268, 1073741824, 0, 248106717⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 279495112, 515871900, 758069900⟩, ⟨515396076, 716571386, 794246712, 837482333⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨84330898, 202510929, 0, 228243209⟩, ⟨943055711, 1073741824, 885091828, 1065581501⟩, ⟨86380057, 279495112, 940835840, 1073741824⟩, ⟨933994268, 1073741824, 0, 248106717⟩, ⟨515396076, 634163825, 235207476, 277632652⟩, ⟨103195779, 279495112, 515871900, 758069900⟩, ⟨515396076, 716571386, 794246712, 837482333⟩, ⟨878435702, 1073741824, 324267317, 534186557⟩⟩,
  ⟨⟨202510929, 261207597, 99438978, 192631363⟩, ⟨812369595, 954767258, 885091828, 1038994616⟩, ⟨174439312, 279495112, 855364984, 1073741824⟩, ⟨794246710, 933994268, 0, 121024933⟩, ⟨515396076, 610648892, 234308271, 243505318⟩, ⟨181119377, 250258271, 510027366, 598444486⟩, ⟨522506391, 605965528, 794246712, 802769843⟩, ⟨878435702, 949653041, 340119402, 534186557⟩⟩,
  ⟨⟨202510929, 261207597, 99438978, 192631363⟩, ⟨812369595, 954767258, 885091828, 1038994616⟩, ⟨174439312, 279495112, 855364984, 1073741824⟩, ⟨794246710, 933994268, 121024933, 242049870⟩, ⟨515396076, 610648892, 234308271, 243505318⟩, ⟨181119377, 250258271, 510027366, 598444486⟩, ⟨522506391, 605965528, 794246712, 802769843⟩, ⟨878435702, 949653041, 340119402, 534186557⟩⟩,
  ⟨⟨202510929, 261207597, 99438978, 192631363⟩, ⟨812369595, 954256769, 885091828, 1038753839⟩, ⟨174439312, 274975733, 855364984, 1023683210⟩, ⟨933994268, 1031969233, 0, 110692346⟩, ⟨524055434, 600806006, 235073052, 243505318⟩, ⟨193228111, 250258271, 510027366, 590502691⟩, ⟨522506391, 605965528, 794246712, 802557139⟩, ⟨878435702, 945146076, 365562452, 534186557⟩⟩,
  ⟨⟨202510929, 261207597, 99438978, 192631363⟩, ⟨812369595, 954256769, 885091828, 1038753839⟩, ⟨174439312, 274975733, 855364984, 1023683210⟩, ⟨933994268, 1031969233, 110692346, 212527537⟩, ⟨524055434, 600806006, 235073052, 243505318⟩, ⟨193228111, 250258271, 510027366, 590502691⟩, ⟨522506391, 605965528, 794246712, 802557139⟩, ⟨878435702, 945146076, 365562452, 534186557⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨515396076, 854913356, 243505318, 510662005⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨515396076, 854913356, 243505318, 510662005⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨515396076, 854913356, 510662005, 777818693⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 0, 267093279⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨515396076, 854913356, 510662005, 777818693⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 267093279, 534186557⟩⟩,
  ⟨⟨202510929, 276232696, 42579532, 192631363⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨515396076, 816366026, 243505318, 708991844⟩, ⟨0, 265967707, 515396076, 708991844⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 0, 257698038⟩⟩,
  ⟨⟨202510929, 276232696, 42579532, 192631363⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨784046165, 1073741824, 0, 286152311⟩, ⟨515396076, 816366026, 243505318, 708991844⟩, ⟨0, 265967707, 515396076, 708991844⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 257698038, 515396076⟩⟩,
  ⟨⟨202510929, 276232696, 42579532, 192631363⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 816366026, 243505318, 286454991⟩, ⟨0, 265967707, 515396076, 708991844⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 515396076, 534186557⟩⟩,
  ⟨⟨202510929, 276232696, 42579532, 192631363⟩, ⟨812369595, 1073741824, 885091828, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 816366026, 286454991, 708991844⟩, ⟨0, 265967707, 515396076, 708991844⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 515396076, 534186557⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 969029783, 0, 259138780⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 969029783, 0, 259138780⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 969029783, 0, 259138780⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 969029783, 0, 259138780⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 969029783, 0, 259138780⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 969029783, 0, 259138780⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 969029783, 0, 259138780⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 969029783, 0, 259138780⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨311062889, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨311062889, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨287655435, 427402990, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨811366079, 1073741824, 96314524, 279495114⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨427402990, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨811366079, 1073741824, 96314524, 279495114⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨295923131, 515396076, 498323581, 771297679⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨295923131, 515396076, 498323581, 771297679⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨295923131, 515396076, 498323581, 771297679⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨311062889, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨295923131, 515396076, 498323581, 771297679⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨311062889, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨311062889, 567150547, 0, 139747556⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨834342740, 1073741824, 144241455, 279495114⟩, ⟨295923131, 515396076, 498323581, 771297679⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨311062889, 567150547, 139747556, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 151902731, 794246712, 839129212⟩, ⟨834342740, 1073741824, 144241455, 279495114⟩, ⟨295923131, 515396076, 498323581, 771297679⟩, ⟨0, 155703457, 233711496, 279495114⟩, ⟨295923131, 575418243, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 969029783, 0, 259138780⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 969029783, 0, 259138780⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 969029783, 0, 259138780⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 969029783, 0, 259138780⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 969029783, 0, 259138780⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 969029783, 0, 259138780⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 969029783, 0, 259138780⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨8160323, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 969029783, 0, 259138780⟩, ⟨295923131, 515396076, 225349483, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨254381609, 287655435, 0, 132259576⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨804736458, 836702597, 76937365, 147597283⟩, ⟨337532573, 515396076, 498323581, 604113024⟩, ⟨0, 279495112, 218828468, 383379518⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨254381609, 287655435, 0, 132259576⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨804736458, 836702597, 76937365, 147597283⟩, ⟨337532573, 515396076, 498323581, 604113024⟩, ⟨0, 279495112, 383379518, 547930570⟩, ⟨575418243, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1017262404, 794246710, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 685154715, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1017262404, 794246710, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨685154715, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 218828468, 498323581⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨42627433, 279495114, 0, 279495112⟩, ⟨794246712, 1017262404, 794246710, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 685154715, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨42627433, 279495114, 0, 279495112⟩, ⟨794246712, 1017262404, 794246710, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨685154715, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨42627433, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨42627433, 279495114, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 218828468, 498323581⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩]

def front_5 : List Box8 := [
  ⟨⟨247597079, 287655435, 0, 145818142⟩, ⟨863768478, 1073741824, 506591277, 601617661⟩, ⟨0, 259574517, 794246712, 970114663⟩, ⟨800955113, 839947545, 62225950, 154369572⟩, ⟨515396076, 726859344, 498323581, 564897551⟩, ⟨0, 265246711, 218828468, 410223064⟩, ⟨311062889, 515396076, 800767726, 937254776⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨247597079, 287655435, 0, 145818142⟩, ⟨863768478, 1073741824, 506591277, 601617661⟩, ⟨0, 259574517, 794246712, 970114663⟩, ⟨800955113, 839947545, 62225950, 154369572⟩, ⟨515396076, 726859344, 498323581, 564897551⟩, ⟨0, 265246711, 218828468, 410223064⟩, ⟨311062889, 515396076, 937254776, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1017262404, 794246710, 903882310⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨515396076, 685154715, 218828468, 498323581⟩, ⟨0, 154503138, 233896202, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1017262404, 794246710, 903882310⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨515396076, 685154715, 218828468, 498323581⟩, ⟨0, 154503138, 233896202, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 685154715, 218828468, 498323581⟩, ⟨0, 154503138, 233896202, 279495114⟩, ⟨315878853, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨685154715, 854913356, 218828468, 498323581⟩, ⟨0, 154503138, 233896202, 279495114⟩, ⟨315878853, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 685154715, 218828468, 498323581⟩, ⟨0, 154503138, 233896202, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨685154715, 854913356, 218828468, 498323581⟩, ⟨0, 154503138, 233896202, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1017262404, 794246710, 903882310⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨515396076, 685154715, 498323581, 777818693⟩, ⟨0, 154503138, 233896202, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1017262404, 794246710, 903882310⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨515396076, 685154715, 498323581, 777818693⟩, ⟨0, 154503138, 233896202, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 685154715, 498323581, 777818693⟩, ⟨0, 154503138, 233896202, 279495114⟩, ⟨315878853, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨685154715, 854913356, 498323581, 777818693⟩, ⟨0, 154503138, 233896202, 279495114⟩, ⟨315878853, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 1073741824, 42627433, 279495114⟩, ⟨515396076, 685154715, 498323581, 777818693⟩, ⟨0, 154503138, 233896202, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 1073741824, 42627433, 279495114⟩, ⟨685154715, 854913356, 498323581, 777818693⟩, ⟨0, 154503138, 233896202, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨8160323, 202510929, 0, 266210315⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 657056245, 218828468, 277632652⟩, ⟨103195779, 279495112, 273673901, 515871900⟩, ⟨525811254, 690362306, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨8160323, 202510929, 0, 266210315⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 657056245, 218828468, 277632652⟩, ⟨103195779, 279495112, 273673901, 515871900⟩, ⟨690362306, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨81143344, 202510929, 0, 230463019⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 637561727, 232991374, 277632652⟩, ⟨103195779, 279495112, 273673901, 515871900⟩, ⟨515396076, 685154715, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨81143344, 202510929, 0, 230463019⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 637561727, 232991374, 277632652⟩, ⟨103195779, 279495112, 273673901, 515871900⟩, ⟨685154715, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨55482381, 202510929, 0, 246109991⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 657056245, 218828468, 277632652⟩, ⟨129962952, 279495112, 515871900, 745764786⟩, ⟨525811254, 690362306, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨55482381, 202510929, 0, 246109991⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 657056245, 218828468, 277632652⟩, ⟨129962952, 279495112, 515871900, 745764786⟩, ⟨690362306, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨82031150, 202510929, 0, 229851347⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 636966802, 233384475, 277632652⟩, ⟨103195779, 279495112, 515871900, 758069900⟩, ⟨515396076, 685154715, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨82031150, 202510929, 0, 229851347⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 636966802, 233384475, 277632652⟩, ⟨103195779, 279495112, 515871900, 758069900⟩, ⟨685154715, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨8160323, 202510929, 0, 266210315⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 657056245, 218828468, 277632652⟩, ⟨103195779, 279495112, 273673901, 515871900⟩, ⟨515396076, 685154715, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨8160323, 202510929, 0, 266210315⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 657056245, 218828468, 277632652⟩, ⟨103195779, 279495112, 273673901, 515871900⟩, ⟨685154715, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨84029170, 202510929, 0, 228456162⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨835352431, 1043695761, 145904133, 279495114⟩, ⟨515396076, 634090120, 235254771, 277632652⟩, ⟨103195779, 279495112, 273673901, 515871900⟩, ⟨515396076, 685154715, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨84029170, 202510929, 0, 228456162⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨835352431, 1043695761, 145904133, 279495114⟩, ⟨515396076, 634090120, 235254771, 277632652⟩, ⟨103195779, 279495112, 273673901, 515871900⟩, ⟨685154715, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨42627433, 202510929, 0, 252607561⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 657056245, 218828468, 277632652⟩, ⟨103195779, 279495112, 515871900, 758069900⟩, ⟨515396076, 685154715, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨42627433, 202510929, 0, 252607561⟩, ⟨806195824, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 657056245, 218828468, 277632652⟩, ⟨103195779, 279495112, 515871900, 758069900⟩, ⟨685154715, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨82031150, 202510929, 0, 229851347⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨835352431, 1043695761, 145904133, 279495114⟩, ⟨515396076, 636130279, 233933536, 277632652⟩, ⟨103195779, 279495112, 515871900, 758069900⟩, ⟨515396076, 685154715, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨82031150, 202510929, 0, 229851347⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨835352431, 1043695761, 145904133, 279495114⟩, ⟨515396076, 636130279, 233933536, 277632652⟩, ⟨103195779, 279495112, 515871900, 758069900⟩, ⟨685154715, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 690244943, 218828468, 243505318⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 690244943, 218828468, 243505318⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 690244943, 218828468, 243505318⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 690244943, 218828468, 243505318⟩, ⟨0, 279495112, 218828468, 490753701⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨202510929, 271141902, 67820261, 192631363⟩, ⟨794246712, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 690244943, 218828468, 243505318⟩, ⟨166693733, 260811308, 490753701, 614625009⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨202510929, 271141902, 67820261, 192631363⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 690244943, 218828468, 243505318⟩, ⟨166693733, 260811308, 490753701, 614625009⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨202510929, 271141902, 67820261, 192631363⟩, ⟨794246712, 1073741824, 506591277, 705236794⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 690244943, 218828468, 243505318⟩, ⟨166693733, 260811308, 490753701, 614625009⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨202510929, 271141902, 67820261, 192631363⟩, ⟨794246712, 1073741824, 705236794, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 690244943, 218828468, 243505318⟩, ⟨166693733, 260811308, 490753701, 614625009⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 243505318, 510662005⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 510662005, 777818693⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 243505318, 510662005⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨794246712, 1073741824, 506591277, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 510662005, 777818693⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨202510929, 276865029, 38252772, 192631363⟩, ⟨794246712, 1073741824, 506591277, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 243505318, 286454991⟩, ⟨0, 249926923, 515396076, 669775036⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 558345748⟩⟩,
  ⟨⟨202510929, 276865029, 38252772, 192631363⟩, ⟨794246712, 1073741824, 506591277, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 286454991, 777818693⟩, ⟨0, 249926923, 515396076, 669775036⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 558345748⟩⟩,
  ⟨⟨202510929, 276865029, 38252772, 192631363⟩, ⟨794246712, 1073741824, 506591277, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 243505318, 510662005⟩, ⟨0, 249926923, 515396076, 669775036⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 558345748, 1073741824⟩⟩,
  ⟨⟨202510929, 276865029, 38252772, 192631363⟩, ⟨794246712, 1073741824, 506591277, 903882310⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨515396076, 854913356, 510662005, 777818693⟩, ⟨0, 249926923, 515396076, 669775036⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 558345748, 1073741824⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 987966882, 0, 266007854⟩, ⟨311062889, 534186557, 218828468, 487881798⟩, ⟨0, 279495112, 218828468, 358576025⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 675276290⟩⟩,
  ⟨⟨8160323, 287655435, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 987966882, 0, 266007854⟩, ⟨311062889, 534186557, 218828468, 487881798⟩, ⟨0, 279495112, 358576025, 498323581⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 675276290⟩⟩,
  ⟨⟨8160323, 279495114, 0, 139747556⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 987966882, 0, 266007854⟩, ⟨311062889, 534186557, 218828468, 487881798⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 675276290⟩⟩,
  ⟨⟨8160323, 279495114, 139747556, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 987966882, 0, 266007854⟩, ⟨311062889, 534186557, 218828468, 487881798⟩, ⟨0, 279495112, 498323581, 777818693⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 675276290⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 933994268, 11719945, 242049870⟩, ⟨295923131, 534186557, 218828468, 358576025⟩, ⟨0, 153007448, 233437225, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 686397487⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 933994268, 11719945, 242049870⟩, ⟨295923131, 534186557, 358576025, 498323581⟩, ⟨0, 153007448, 233437225, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 686397487⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨295923131, 534186557, 218828468, 358576025⟩, ⟨0, 153007448, 233437225, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 686397487⟩⟩,
  ⟨⟨287655435, 567150547, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨295923131, 534186557, 358576025, 498323581⟩, ⟨0, 153007448, 233437225, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 686397487⟩⟩,
  ⟨⟨287655435, 427402990, 0, 279495112⟩, ⟨820282479, 1030995239, 903882310, 1062293283⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨837909184, 1073741824, 150001616, 279495114⟩, ⟨333368373, 534186557, 221886487, 358576025⟩, ⟨0, 153007448, 235193160, 279495114⟩, ⟨365853265, 515396076, 800767726, 905164210⟩, ⟨878435702, 959807078, 686397487, 799241814⟩⟩,
  ⟨⟨427402990, 567150547, 0, 279495112⟩, ⟨820282479, 1030995239, 903882310, 1062293283⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨837909184, 1073741824, 150001616, 279495114⟩, ⟨333368373, 534186557, 221886487, 358576025⟩, ⟨0, 153007448, 235193160, 279495114⟩, ⟨365853265, 515396076, 800767726, 905164210⟩, ⟨878435702, 959807078, 686397487, 799241814⟩⟩,
  ⟨⟨287655435, 427402990, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨811366079, 1073741824, 96314524, 279495114⟩, ⟨295923131, 534186557, 358576025, 498323581⟩, ⟨0, 153007448, 235193160, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1057229662, 686397487, 831388680⟩⟩,
  ⟨⟨427402990, 567150547, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨811366079, 1073741824, 96314524, 279495114⟩, ⟨295923131, 534186557, 358576025, 498323581⟩, ⟨0, 153007448, 235193160, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1057229662, 686397487, 831388680⟩⟩,
  ⟨⟨287655435, 427402990, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨295923131, 534186557, 498323581, 777818693⟩, ⟨0, 153007448, 233437225, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 686397487⟩⟩,
  ⟨⟨427402990, 567150547, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨295923131, 534186557, 498323581, 777818693⟩, ⟨0, 153007448, 233437225, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 686397487⟩⟩,
  ⟨⟨374433454, 567150547, 0, 265682318⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨295923131, 534186557, 498323581, 638071136⟩, ⟨0, 153007448, 233437225, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 686397487⟩⟩,
  ⟨⟨374433454, 567150547, 0, 265682318⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨933994268, 1073741824, 0, 269244123⟩, ⟨295923131, 534186557, 638071136, 777818693⟩, ⟨0, 153007448, 233437225, 279495114⟩, ⟨295923131, 515396076, 800767726, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 686397487⟩⟩,
  ⟨⟨287655435, 427402990, 0, 257165886⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨824673017, 957071778, 126815804, 253979564⟩, ⟨365160328, 534186557, 498323581, 740097498⟩, ⟨0, 153007448, 235193160, 279495114⟩, ⟨295923131, 515396076, 800767726, 937254776⟩, ⟨878435702, 1073741824, 686397487, 793996366⟩⟩,
  ⟨⟨287655435, 427402990, 0, 257165886⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨824673017, 957071778, 126815804, 253979564⟩, ⟨365160328, 534186557, 498323581, 740097498⟩, ⟨0, 153007448, 235193160, 279495114⟩, ⟨295923131, 515396076, 937254776, 1073741824⟩, ⟨878435702, 1073741824, 686397487, 793996366⟩⟩,
  ⟨⟨427402990, 567150547, 0, 242049870⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨824673017, 1046836162, 131278908, 279495114⟩, ⟨382835345, 534186557, 498323581, 756387530⟩, ⟨0, 153007448, 235193160, 279495114⟩, ⟨295923131, 515396076, 800767726, 937254776⟩, ⟨878435702, 1073741824, 686397487, 838608421⟩⟩,
  ⟨⟨427402990, 567150547, 0, 242049870⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 151473947, 794246712, 838852146⟩, ⟨824673017, 1046836162, 131278908, 279495114⟩, ⟨382835345, 534186557, 498323581, 756387530⟩, ⟨0, 153007448, 235193160, 279495114⟩, ⟨295923131, 515396076, 937254776, 1073741824⟩, ⟨878435702, 1073741824, 686397487, 838608421⟩⟩,
  ⟨⟨8160323, 202510929, 0, 266210315⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨81379726, 279495112, 806356599, 1045540738⟩, ⟨794246710, 958592126, 0, 254672468⟩, ⟨433108392, 534186557, 238999585, 279495114⟩, ⟨0, 139747556, 358576025, 498323581⟩, ⟨515396076, 725706959, 794246712, 838092041⟩, ⟨878435702, 1073741824, 534186557, 675276290⟩⟩,
  ⟨⟨8160323, 202510929, 0, 266210315⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨81379726, 279495112, 806356599, 1045540738⟩, ⟨794246710, 958592126, 0, 254672468⟩, ⟨433108392, 534186557, 238999585, 279495114⟩, ⟨139747556, 279495112, 358576025, 498323581⟩, ⟨515396076, 725706959, 794246712, 838092041⟩, ⟨878435702, 1073741824, 534186557, 675276290⟩⟩,
  ⟨⟨8160323, 202510929, 0, 266210315⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨80072677, 242049870, 805962278, 933994268⟩, ⟨794246710, 958592126, 23012749, 254672468⟩, ⟨433108392, 534186557, 238999585, 279495114⟩, ⟨42627433, 279495112, 498323581, 638071136⟩, ⟨515396076, 635898169, 795838467, 838092041⟩, ⟨878435702, 960868525, 534186557, 675276290⟩⟩,
  ⟨⟨8160323, 202510929, 0, 266210315⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨80072677, 242049870, 805962278, 933994268⟩, ⟨794246710, 958592126, 23012749, 254672468⟩, ⟨433108392, 534186557, 238999585, 279495114⟩, ⟨42627433, 279495112, 638071136, 777818693⟩, ⟨515396076, 635898169, 795838467, 838092041⟩, ⟨878435702, 960868525, 534186557, 675276290⟩⟩,
  ⟨⟨8160323, 202510929, 0, 266210315⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨42627433, 279495112, 933994268, 1073741824⟩, ⟨794246710, 958592126, 0, 254672468⟩, ⟨433108392, 534186557, 238999585, 279495114⟩, ⟨42627433, 279495112, 498323581, 638071136⟩, ⟨515396076, 725706959, 794246712, 838092041⟩, ⟨878435702, 1073741824, 534186557, 675276290⟩⟩,
  ⟨⟨8160323, 202510929, 0, 266210315⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨42627433, 279495112, 933994268, 1073741824⟩, ⟨794246710, 958592126, 0, 254672468⟩, ⟨433108392, 534186557, 238999585, 279495114⟩, ⟨42627433, 279495112, 638071136, 777818693⟩, ⟨515396076, 725706959, 794246712, 838092041⟩, ⟨878435702, 1073741824, 534186557, 675276290⟩⟩,
  ⟨⟨202510929, 384830738, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 534186557, 243505318, 510662005⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 838608421⟩⟩,
  ⟨⟨384830738, 567150547, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 534186557, 243505318, 510662005⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 838608421⟩⟩,
  ⟨⟨202510929, 384830738, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 534186557, 510662005, 777818693⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 838608421⟩⟩,
  ⟨⟨384830738, 567150547, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨295923131, 534186557, 510662005, 777818693⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨515396076, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 838608421⟩⟩,
  ⟨⟨202510929, 276865029, 38252772, 192631363⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨794246710, 977427300, 0, 262375745⟩, ⟨423823221, 534186557, 243505318, 286454991⟩, ⟨0, 265967707, 515396076, 708991844⟩, ⟨515396076, 711867033, 794246712, 840653832⟩, ⟨878435702, 1073741824, 534186557, 558345748⟩⟩,
  ⟨⟨202510929, 276865029, 38252772, 192631363⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨42627433, 279495112, 794246712, 1073741824⟩, ⟨794246710, 977427300, 0, 262375745⟩, ⟨423823221, 534186557, 243505318, 286454991⟩, ⟨0, 265967707, 515396076, 708991844⟩, ⟨515396076, 711867033, 794246712, 840653832⟩, ⟨878435702, 1073741824, 558345748, 816366026⟩⟩,
  ⟨⟨106891577, 202510929, 0, 210492809⟩, ⟨820282479, 944802676, 903882310, 1035589066⟩, ⟨80086509, 242049870, 805966414, 933994268⟩, ⟨794246710, 933994268, 26385586, 242049870⟩, ⟨534186557, 624899389, 240902918, 274802183⟩, ⟨116877472, 279495112, 282986735, 392389300⟩, ⟨457306330, 534186557, 797304730, 827825597⟩, ⟨878435702, 954126655, 534186557, 742632755⟩⟩,
  ⟨⟨106891577, 202510929, 0, 210492809⟩, ⟨820282479, 944802676, 903882310, 1035589066⟩, ⟨80086509, 242049870, 805966414, 933994268⟩, ⟨794246710, 933994268, 26385586, 242049870⟩, ⟨534186557, 624899389, 240902918, 274802183⟩, ⟨116877472, 279495112, 392389300, 501791862⟩, ⟨457306330, 534186557, 797304730, 827825597⟩, ⟨878435702, 954126655, 534186557, 742632755⟩⟩,
  ⟨⟨110108927, 202510929, 0, 210492809⟩, ⟨820282479, 944802676, 903882310, 1035589066⟩, ⟨42627433, 248106717, 933994268, 1073741824⟩, ⟨794246710, 933994268, 26385586, 134217728⟩, ⟨534186557, 624899389, 240902918, 274802183⟩, ⟨116877472, 234744945, 399605837, 501791862⟩, ⟨457306330, 534186557, 797304730, 827825597⟩, ⟨878435702, 954126655, 534186557, 742632755⟩⟩,
  ⟨⟨110108927, 202510929, 0, 210492809⟩, ⟨820282479, 944802676, 903882310, 1035589066⟩, ⟨42627433, 248106717, 933994268, 1073741824⟩, ⟨794246710, 933994268, 134217728, 242049870⟩, ⟨534186557, 624899389, 240902918, 274802183⟩, ⟨116877472, 234744945, 399605837, 501791862⟩, ⟨457306330, 534186557, 797304730, 827825597⟩, ⟨878435702, 954126655, 534186557, 742632755⟩⟩,
  ⟨⟨106891577, 202510929, 0, 210492809⟩, ⟨820282479, 944802676, 903882310, 1035589066⟩, ⟨80086509, 242049870, 805966414, 933994268⟩, ⟨933994268, 1047518616, 0, 112440230⟩, ⟨534186557, 624899389, 240902918, 274802183⟩, ⟨116877472, 279495112, 282986735, 501791862⟩, ⟨457306330, 534186557, 797304730, 827825597⟩, ⟨878435702, 954126655, 534186557, 742632755⟩⟩,
  ⟨⟨106891577, 202510929, 0, 210492809⟩, ⟨820282479, 944802676, 903882310, 1035589066⟩, ⟨80086509, 242049870, 805966414, 933994268⟩, ⟨933994268, 1047518616, 112440230, 224880465⟩, ⟨534186557, 624899389, 240902918, 274802183⟩, ⟨116877472, 279495112, 282986735, 501791862⟩, ⟨457306330, 534186557, 797304730, 827825597⟩, ⟨878435702, 954126655, 534186557, 742632755⟩⟩,
  ⟨⟨106891577, 202510929, 0, 210492809⟩, ⟨820282479, 944802676, 903882310, 1035589066⟩, ⟨42627433, 248106717, 933994268, 1073741824⟩, ⟨933994268, 1047518616, 0, 112440230⟩, ⟨534186557, 624899389, 240902918, 274802183⟩, ⟨116877472, 234744945, 399605837, 501791862⟩, ⟨457306330, 534186557, 797304730, 827825597⟩, ⟨878435702, 954126655, 534186557, 742632755⟩⟩,
  ⟨⟨106891577, 202510929, 0, 210492809⟩, ⟨820282479, 944802676, 903882310, 1035589066⟩, ⟨42627433, 248106717, 933994268, 1073741824⟩, ⟨933994268, 1047518616, 112440230, 224880465⟩, ⟨534186557, 624899389, 240902918, 274802183⟩, ⟨116877472, 234744945, 399605837, 501791862⟩, ⟨457306330, 534186557, 797304730, 827825597⟩, ⟨878435702, 954126655, 534186557, 742632755⟩⟩,
  ⟨⟨110671312, 202510929, 0, 210492809⟩, ⟨820282479, 947781778, 903882310, 1035589066⟩, ⟨80086509, 242049870, 805966414, 933994268⟩, ⟨794246710, 933994268, 38125667, 242049870⟩, ⟨534186557, 624899389, 240902918, 274802183⟩, ⟨116877472, 279495112, 501791862, 616222100⟩, ⟨457306330, 534186557, 797304730, 827825597⟩, ⟨878435702, 950426783, 534186557, 738389510⟩⟩,
  ⟨⟨110671312, 202510929, 0, 210492809⟩, ⟨820282479, 947781778, 903882310, 1035589066⟩, ⟨80086509, 242049870, 805966414, 933994268⟩, ⟨794246710, 933994268, 38125667, 242049870⟩, ⟨534186557, 624899389, 240902918, 274802183⟩, ⟨116877472, 279495112, 616222100, 730652336⟩, ⟨457306330, 534186557, 797304730, 827825597⟩, ⟨878435702, 950426783, 534186557, 738389510⟩⟩,
  ⟨⟨110671312, 202510929, 0, 210492809⟩, ⟨820282479, 947781778, 903882310, 1035589066⟩, ⟨42627433, 161061274, 933994268, 1073741824⟩, ⟨794246710, 933994268, 38125667, 242049870⟩, ⟨534186557, 624899389, 240902918, 274802183⟩, ⟨116877472, 279495112, 501791862, 730652336⟩, ⟨457306330, 534186557, 797304730, 827825597⟩, ⟨878435702, 950426783, 534186557, 738389510⟩⟩,
  ⟨⟨110671312, 202510929, 0, 210492809⟩, ⟨820282479, 947781778, 903882310, 1035589066⟩, ⟨161061274, 279495112, 933994268, 1073741824⟩, ⟨794246710, 933994268, 38125667, 242049870⟩, ⟨534186557, 624899389, 240902918, 274802183⟩, ⟨116877472, 279495112, 501791862, 730652336⟩, ⟨457306330, 534186557, 797304730, 827825597⟩, ⟨878435702, 950426783, 534186557, 738389510⟩⟩,
  ⟨⟨112998892, 202510929, 0, 204997437⟩, ⟨820282479, 947781778, 903882310, 1035589066⟩, ⟨80086509, 242049870, 805966414, 933994268⟩, ⟨933994268, 1048079643, 0, 112646722⟩, ⟨534186557, 622991051, 242015406, 274802183⟩, ⟨116877472, 279495112, 501791862, 716660991⟩, ⟨457306330, 534186557, 797304730, 827825597⟩, ⟨878435702, 950426783, 534186557, 738389510⟩⟩,
  ⟨⟨112998892, 202510929, 0, 204997437⟩, ⟨820282479, 947781778, 903882310, 1035589066⟩, ⟨80086509, 242049870, 805966414, 933994268⟩, ⟨933994268, 1048079643, 112646722, 225293446⟩, ⟨534186557, 622991051, 242015406, 274802183⟩, ⟨116877472, 279495112, 501791862, 716660991⟩, ⟨457306330, 534186557, 797304730, 827825597⟩, ⟨878435702, 950426783, 534186557, 738389510⟩⟩,
  ⟨⟨112998892, 202510929, 0, 204997437⟩, ⟨820282479, 947781778, 903882310, 1035589066⟩, ⟨42627433, 161061274, 933994268, 1073741824⟩, ⟨933994268, 1048079643, 0, 225293446⟩, ⟨534186557, 622991051, 242015406, 274802183⟩, ⟨116877472, 279495112, 501791862, 716660991⟩, ⟨457306330, 534186557, 797304730, 827825597⟩, ⟨878435702, 950426783, 534186557, 738389510⟩⟩,
  ⟨⟨112998892, 202510929, 0, 204997437⟩, ⟨820282479, 947781778, 903882310, 1035589066⟩, ⟨161061274, 279495112, 933994268, 1073741824⟩, ⟨933994268, 1048079643, 0, 225293446⟩, ⟨534186557, 622991051, 242015406, 274802183⟩, ⟨116877472, 279495112, 501791862, 716660991⟩, ⟨457306330, 534186557, 797304730, 827825597⟩, ⟨878435702, 950426783, 534186557, 738389510⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 854913356, 243505318, 510662005⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨295923131, 534186557, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 854913356, 510662005, 777818693⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨295923131, 534186557, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 803964191⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 854913356, 243505318, 510662005⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨295923131, 534186557, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨202510929, 567150547, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 854913356, 510662005, 777818693⟩, ⟨0, 279495112, 218828468, 515396076⟩, ⟨295923131, 534186557, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 803964191, 1073741824⟩⟩,
  ⟨⟨202510929, 276865029, 38252772, 192631363⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 816366026, 243505318, 286454991⟩, ⟨0, 247630003, 515396076, 665288333⟩, ⟨295923131, 534186557, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 558345748⟩⟩,
  ⟨⟨202510929, 276865029, 38252772, 192631363⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 816366026, 286454991, 708991844⟩, ⟨0, 247630003, 515396076, 665288333⟩, ⟨295923131, 534186557, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 558345748⟩⟩]

def front_6 : List Box8 := [
  ⟨⟨202510929, 276865029, 38252772, 192631363⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 816366026, 243505318, 708991844⟩, ⟨0, 247630003, 515396076, 665288333⟩, ⟨295923131, 534186557, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 558345748, 816043786⟩⟩,
  ⟨⟨202510929, 276865029, 38252772, 192631363⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 816366026, 243505318, 708991844⟩, ⟨0, 247630003, 515396076, 665288333⟩, ⟨295923131, 534186557, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 816043786, 1073741824⟩⟩,
  ⟨⟨102964028, 221301411, 0, 231255224⟩, ⟨820282479, 947012153, 903882310, 1065581501⟩, ⟨111161238, 273561327, 814716383, 1016455533⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨534186557, 655029738, 235190787, 277665287⟩, ⟨141762674, 276619490, 314510579, 515396076⟩, ⟨534186557, 713311398, 794246712, 836736562⟩, ⟨878435702, 1073741824, 534186557, 686397487⟩⟩,
  ⟨⟨102964028, 221301411, 0, 231255224⟩, ⟨947012153, 1073741824, 903882310, 1065581501⟩, ⟨111161238, 273561327, 814716383, 1016455533⟩, ⟨794246710, 933994268, 0, 242049870⟩, ⟨534186557, 655029738, 235190787, 277665287⟩, ⟨141762674, 276619490, 314510579, 515396076⟩, ⟨534186557, 713311398, 794246712, 836736562⟩, ⟨878435702, 1073741824, 534186557, 686397487⟩⟩,
  ⟨⟨102964028, 221301411, 0, 231255224⟩, ⟨820282479, 947012153, 903882310, 1065581501⟩, ⟨111161238, 273561327, 814716383, 1016455533⟩, ⟨933994268, 1073741824, 0, 251692684⟩, ⟨534186557, 655029738, 235190787, 277665287⟩, ⟨141762674, 276619490, 314510579, 515396076⟩, ⟨534186557, 713311398, 794246712, 836736562⟩, ⟨878435702, 1073741824, 534186557, 686397487⟩⟩,
  ⟨⟨102964028, 221301411, 0, 231255224⟩, ⟨947012153, 1073741824, 903882310, 1065581501⟩, ⟨111161238, 273561327, 814716383, 1016455533⟩, ⟨933994268, 1073741824, 0, 251692684⟩, ⟨534186557, 655029738, 235190787, 277665287⟩, ⟨141762674, 276619490, 314510579, 515396076⟩, ⟨534186557, 713311398, 794246712, 836736562⟩, ⟨878435702, 1073741824, 534186557, 686397487⟩⟩,
  ⟨⟨98772981, 221301411, 0, 231255224⟩, ⟨820282479, 947012153, 903882310, 1065581501⟩, ⟨111161238, 273561327, 814716383, 1016455533⟩, ⟨845211534, 943639502, 160908127, 247367954⟩, ⟨534186557, 655029738, 235190787, 277665287⟩, ⟨141762674, 276619490, 314510579, 515396076⟩, ⟨534186557, 713311398, 794246712, 836736562⟩, ⟨878435702, 1021281105, 686397487, 771305666⟩⟩,
  ⟨⟨98772981, 221301411, 0, 231255224⟩, ⟨947012153, 1073741824, 903882310, 1065581501⟩, ⟨111161238, 273561327, 814716383, 1016455533⟩, ⟨845211534, 943639502, 160908127, 247367954⟩, ⟨534186557, 655029738, 235190787, 277665287⟩, ⟨141762674, 276619490, 314510579, 515396076⟩, ⟨534186557, 713311398, 794246712, 836736562⟩, ⟨878435702, 1021281105, 686397487, 771305666⟩⟩,
  ⟨⟨101696954, 221301411, 0, 231255224⟩, ⟨820282479, 947012153, 903882310, 1065581501⟩, ⟨111161238, 273561327, 814716383, 1016455533⟩, ⟨943639502, 1065511014, 102034607, 242860995⟩, ⟨534186557, 652244351, 235190787, 277665287⟩, ⟨141762674, 276619490, 314510579, 515396076⟩, ⟨534186557, 708944724, 794246712, 836736562⟩, ⟨878435702, 1048537838, 686397487, 797094132⟩⟩,
  ⟨⟨101696954, 221301411, 0, 231255224⟩, ⟨947012153, 1073741824, 903882310, 1065581501⟩, ⟨111161238, 273561327, 814716383, 1016455533⟩, ⟨943639502, 1065511014, 102034607, 242860995⟩, ⟨534186557, 652244351, 235190787, 277665287⟩, ⟨141762674, 276619490, 314510579, 515396076⟩, ⟨534186557, 708944724, 794246712, 836736562⟩, ⟨878435702, 1048537838, 686397487, 797094132⟩⟩,
  ⟨⟨128298801, 221301411, 20127308, 208255917⟩, ⟨820282479, 947012153, 903882310, 1065581501⟩, ⟨162201847, 279495112, 846127943, 1073741824⟩, ⟨821782950, 828281222, 120972082, 133666043⟩, ⟨559979911, 643925594, 240429785, 273490222⟩, ⟨150001616, 279495112, 515396076, 719016461⟩, ⟨575960483, 708932155, 794246712, 828198440⟩, ⟨989613724, 1073741824, 534186557, 547148407⟩⟩,
  ⟨⟨128298801, 221301411, 20127308, 208255917⟩, ⟨947012153, 1073741824, 903882310, 1065581501⟩, ⟨162201847, 279495112, 846127943, 1073741824⟩, ⟨821782950, 828281222, 120972082, 133666043⟩, ⟨559979911, 643925594, 240429785, 273490222⟩, ⟨150001616, 279495112, 515396076, 719016461⟩, ⟨575960483, 708932155, 794246712, 828198440⟩, ⟨989613724, 1073741824, 534186557, 547148407⟩⟩,
  ⟨⟨98772981, 221301411, 6975293, 231255224⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨104992092, 279495112, 814716383, 1073741824⟩, ⟨828281222, 1073741824, 0, 145700323⟩, ⟨534186557, 652488098, 235190787, 277665287⟩, ⟨141762674, 279495112, 515396076, 739198783⟩, ⟨534186557, 713311398, 794246712, 836736562⟩, ⟨878435702, 1073741824, 534186557, 558345748⟩⟩,
  ⟨⟨98772981, 221301411, 6975293, 231255224⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨104992092, 279495112, 814716383, 1073741824⟩, ⟨828281222, 1073741824, 145700323, 279495114⟩, ⟨534186557, 652488098, 235190787, 277665287⟩, ⟨141762674, 279495112, 515396076, 739198783⟩, ⟨534186557, 713311398, 794246712, 836736562⟩, ⟨878435702, 1073741824, 534186557, 558345748⟩⟩,
  ⟨⟨98772981, 221301411, 6975293, 231255224⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨104992092, 279495112, 814716383, 1073741824⟩, ⟨794246710, 933994268, 0, 279495114⟩, ⟨534186557, 655029738, 235190787, 277665287⟩, ⟨141762674, 279495112, 515396076, 734217782⟩, ⟨534186557, 713311398, 794246712, 836736562⟩, ⟨878435702, 1073741824, 558345748, 698477083⟩⟩,
  ⟨⟨98772981, 221301411, 6975293, 231255224⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨104992092, 279495112, 814716383, 1073741824⟩, ⟨933994268, 1073741824, 0, 279495114⟩, ⟨534186557, 655029738, 235190787, 277665287⟩, ⟨141762674, 279495112, 515396076, 734217782⟩, ⟨534186557, 713311398, 794246712, 836736562⟩, ⟨878435702, 1073741824, 558345748, 698477083⟩⟩,
  ⟨⟨102892838, 221301411, 6975293, 231255224⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨104992092, 279495112, 814716383, 944229105⟩, ⟨830094513, 1073741824, 136943443, 279495114⟩, ⟨534186557, 655029738, 235190787, 277665287⟩, ⟨141762674, 279495112, 515396076, 734217782⟩, ⟨534186557, 713311398, 794246712, 836736562⟩, ⟨878435702, 1073741824, 698477083, 838608421⟩⟩,
  ⟨⟨102892838, 221301411, 6975293, 231255224⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨104992092, 279495112, 944229105, 1073741824⟩, ⟨830094513, 1073741824, 136943443, 279495114⟩, ⟨534186557, 655029738, 235190787, 277665287⟩, ⟨141762674, 279495112, 515396076, 734217782⟩, ⟨534186557, 713311398, 794246712, 836736562⟩, ⟨878435702, 1073741824, 698477083, 838608421⟩⟩,
  ⟨⟨221301411, 394225979, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨96314524, 279495112, 811366080, 1067682113⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 697205855, 231324338, 262295800⟩, ⟨0, 279495112, 257375798, 515396076⟩, ⟨534186557, 694339813, 794246712, 823881493⟩, ⟨878435702, 1073741824, 534186557, 686397487⟩⟩,
  ⟨⟨221301411, 394225979, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨96314524, 279495112, 811366080, 1067682113⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 697205855, 231324338, 262295800⟩, ⟨0, 279495112, 257375798, 515396076⟩, ⟨534186557, 694339813, 794246712, 823881493⟩, ⟨878435702, 1073741824, 686397487, 838608421⟩⟩,
  ⟨⟨221301411, 253019992, 118736694, 170713807⟩, ⟨820282479, 1030995239, 903882310, 1062293283⟩, ⟨139703413, 279495112, 831628573, 1047381718⟩, ⟨794246710, 828281222, 0, 279495114⟩, ⟨534186557, 618389259, 238733200, 262295800⟩, ⟨164713272, 219141168, 515396076, 567791384⟩, ⟨534186557, 618311421, 794246712, 819018475⟩, ⟨878435702, 1073741824, 534186557, 558345748⟩⟩,
  ⟨⟨221301411, 253019992, 118736694, 170713807⟩, ⟨820282479, 1030995239, 903882310, 1062293283⟩, ⟨139703413, 279495112, 831628573, 1047381718⟩, ⟨828281222, 1073741824, 0, 279495114⟩, ⟨534186557, 618389259, 238733200, 262295800⟩, ⟨164713272, 219141168, 515396076, 567791384⟩, ⟨534186557, 618311421, 794246712, 819018475⟩, ⟨878435702, 1073741824, 534186557, 558345748⟩⟩,
  ⟨⟨221301411, 253019992, 118736694, 170713807⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨139703413, 279495112, 831628573, 1047381718⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 618389259, 238733200, 262295800⟩, ⟨164713272, 219141168, 515396076, 567791384⟩, ⟨534186557, 622021516, 794246712, 819018475⟩, ⟨878435702, 1073741824, 558345748, 698477083⟩⟩,
  ⟨⟨221301411, 253019992, 118736694, 170713807⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨139703413, 279495112, 831628573, 1047381718⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 618389259, 238733200, 262295800⟩, ⟨164713272, 219141168, 515396076, 567791384⟩, ⟨534186557, 622021516, 794246712, 819018475⟩, ⟨878435702, 1073741824, 698477083, 838608421⟩⟩,
  ⟨⟨221301411, 567150547, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 854913356, 262295800, 286454991⟩, ⟨0, 279495112, 218828468, 534186557⟩, ⟨534186557, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 558345748⟩⟩,
  ⟨⟨221301411, 567150547, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 854913356, 286454991, 777818693⟩, ⟨0, 279495112, 218828468, 534186557⟩, ⟨534186557, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 558345748⟩⟩,
  ⟨⟨221301411, 567150547, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 854913356, 262295800, 520057246⟩, ⟨0, 279495112, 218828468, 534186557⟩, ⟨534186557, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 558345748, 1073741824⟩⟩,
  ⟨⟨221301411, 567150547, 0, 279495112⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 854913356, 520057246, 777818693⟩, ⟨0, 279495112, 218828468, 534186557⟩, ⟨534186557, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 558345748, 1073741824⟩⟩,
  ⟨⟨221301411, 248924314, 127099192, 170713807⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨121611442, 279495112, 822090924, 1073741824⟩, ⟨794246710, 975418389, 0, 261629549⟩, ⟨534186557, 597283495, 262295800, 267664509⟩, ⟨150018384, 202921195, 534186557, 579518206⟩, ⟨534186557, 634972024, 794246712, 825237482⟩, ⟨878435702, 1073741824, 534186557, 539555267⟩⟩,
  ⟨⟨221301411, 248924314, 127099192, 170713807⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨121611442, 279495112, 822090924, 1073741824⟩, ⟨794246710, 975418389, 0, 261629549⟩, ⟨534186557, 597283495, 262295800, 267664509⟩, ⟨150018384, 202921195, 534186557, 579518206⟩, ⟨534186557, 634972024, 794246712, 825237482⟩, ⟨878435702, 1073741824, 539555267, 816366026⟩⟩,
  ⟨⟨221301411, 267128297, 82219169, 170713807⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 762678935, 267664509, 286454991⟩, ⟨0, 202921195, 534186557, 621482537⟩, ⟨534186557, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 838608421⟩⟩,
  ⟨⟨221301411, 267128297, 82219169, 170713807⟩, ⟨820282479, 1073741824, 903882310, 1065581501⟩, ⟨0, 279495112, 794246712, 1073741824⟩, ⟨794246710, 1073741824, 0, 279495114⟩, ⟨534186557, 762678935, 286454991, 650611821⟩, ⟨0, 202921195, 534186557, 621482537⟩, ⟨534186557, 854913356, 794246712, 1073741824⟩, ⟨878435702, 1073741824, 534186557, 838608421⟩⟩]

/-- The frontier: subtree roots of the localization tree. -/
def frontier : List Box8 := front_0 ++ (front_1 ++ (front_2 ++ (front_3 ++ (front_4 ++ (front_5 ++ (front_6))))))

noncomputable def skel_0 : List ℕ := [
  112439769971,
  24311988852,
  65970697843,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652926207655986,
  100619057812,
  200867255566968107789467329111227956085902084514419061031010,
  200867255571568624688435880022407657281155939827113456042082,
  200867255566968107783631894850785265385046758198821983556386,
  200867255572240880995059295123607547394121022357678106284834,
  200867255571568624688280108094572581508201131769030660009058,
  200867255572497113427027780772742528446518062219286966381666,
  200867255572240880995059295123614529481440259129736789919138,
  200867255572431899944527599674858779902030417725934832092578,
  145508261571422520836534641633271453247051451367330634793042,
  200867255572431899944527599674862666548955630688600448400162,
  73653535171,
  36819895683,
  63785418436,
  32985348979,
  52285768542334382966779502860250165669957170128020570531506,
  79996342996,
  147054917731765907448811827579763779695602262721138457346834,
  147054917740030320924558670631969759393275861772810600841234,
  200867255572431899944527599674929598318318808685219988452130,
  200867255572431899944523943233114685608018217616699148992546,
  200867255575045795421138208884365244697842832070710434725922,
  177111576386281802122347381738078418708689647019574400201506,
  33,
  7888018665877167222878050541670982746200,
  147054917731765907448819197335270133755620252335487196004882,
  147054917740030320924566040387476113453286095974196133756946,
  38632653532178576512,
  79996342996,
  147054917731765907448811827579763779695602262721138457346834,
  147054917740030320924558670631969759393275861772810600841234,
  200867255572431899944527599674929598318318808685219988452130,
  200867255575045795421141865326180157408206014797356898189346,
  177212425704960026563552085100536341871777997828446855443234,
  33,
  7888018665877167222878050541670982746200,
  52285768168189963802412871004885253022585476558164632535042,
  52285768170051840169976017796335689764143711636731272888322,
  147054917731765907448819197335270133755620252335487196004882,
  147054917740030320924566040387476113453286095974196133756946,
  38720988502709764096,
  32985348979,
  52285768542334382964914429656263973954749817242989535583794,
  52285768543351977031583695323763572900884057962340129806770,
  30623966896022206578068430763736300287790756255132887178802,
  147054917731765907451446827857206450224675130579877367906322,
  113536847038251782216297608166700876134623487309559134945298,
  30623966896022206578068430763747400585754935906590938628146,
  30623966897228025075629453079658949580977184563420070936626,
  145508261572563666435566511799993856251330540551475002097474,
  113787107375988148311293189523902525368551149487694968012610,
  30623966897228025075586055619126400247719822425487023424946,
  30623966897493333730946109035751878116419398048328921907250,
  29484474899376169201726618909822479007958045390455644767666,
  200867255572497113427027780772747343668790688624389518262370,
  200867255572659403615718650112250003993666302879887742156258,
  194562604087112537583280234096025446496790999225640180252770,
  113536847038251782216297608166711590383729087689322343170066,
  112545945186697238470644039248696778742717835105997305151506,
  200867255572431899944527599674870817145720938449975340138274,
  200867255572780782820326294895725366284126692208631043030818,
  29484474899376169201726618909825316361579047408063043600434,
  194562604087112537583257819467688596539138624789586804036834,
  193804288178365715430396320992437559758430803040038601883746,
  193804288178365715430396320992440396996351403657362577293410,
  192979930354543655987767074849629808640943608154524588441698,
  200867255572780782820326294895731662771194137277061645456418,
  200867255572974314131677014378369325148360157630733378638882,
  192979930354543655987757953921019480097639956994902717658722,
  192536486718998529223683757328565231311947574360607880642658,
  79996342996,
  200867255572974314131663135003783088688285995616895684837410,
  200867255573116729608762530277133198447168793754416289516322,
  195699290750832191085362947432245859145985313808996246749218,
  29484474899376169201711756964047035798250064847644837738546,
  29484474899470595565838776698642480210408738568135675740210,
  29078916753664858215804743158342092058889521230354363119666,
  113787107375988148311293189523934373933686036720171639876290,
  113787107377185405326280552511045246085712678928640162922562,
  110582907446056942201299323282364895439463080138025812339394,
  116914786166936277803004674019078289717581247916010884825170,
  195699290750832191085362947432249051897917299237832405531810,
  193124611066527834289623659413243630608481678741581710166050,
  110582907446056942201299323282419965002447856038568155306050,
  110582907446909491066122841760856457496245152148208235468866,
  192536486718998529223656531641681961565186480312849404110946,
  191529395077210445851602949732117995968159857058155819280482,
  10469306143937378471200563372944219695784,
  193124611066527834289606289091172473748136670112269657402658,
  193124611066779458040407892631851000235225836204307403205922,
  110582907446909491066122841760876658478779267365852294224706,
  116914786166936277802720570306349352129393377339147940790354,
  116914786168864756173385845155534328436499922023412481917010,
  191529395077210445851602949732120953298330305195887709651042,
  191529395077210445851543017442807219013911287702468499331042,
  191529395077905609341378911376548366018284905812830344959970,
  190105478679417722576519873830973910399526302580525445939298,
  112545945186697238470644039248740667933032694209246130077714,
  112545945187534386536656967003771887171077188813216108511250,
  193124611066779458040407892631877284856122901071083794594722,
  193124611067787981801641371558975544028586170257774672347170,
  185876258855246334810084626655272726436304293878081890548642,
  110582907447213730506958799592889375831503589067623370397250,
  116914786168864756173308718007266087168147427892259767451730,
  116914786169274680413661659234030981928724546089191452180562,
  190105478679417722576519873830978139224403723540165587632226,
  190105478679417722576504753639419580166286513959412724652002,
  190105478679564473632074972620245292396554520781428443305954,
  189318764086970399633018168086790693624153500282017057603682,
  10076372183216802882348849039053110059816,
  52285768168189963802528786264291575553986111227081768566786,
  52285768174370934600829488369272159749842281400670957338626,
  112545945187534386536656967003788941787488366684266718822418,
  112545945187819816692714539163345720107560626398025943613458,
  185876258855246334809996877893070240048229027985524565859362,
  185876258855547828515136409607988779138792235928840597916834,
  181176176408123313971225844856890266515161366028034283265058,
  33,
  7888018665877167222878050541670982746200,
  113787107377185405326280552511013397520568375398868535214146,
  113787107377185405326280552511036100686793887730622596225474,
  17887687172,
  5,
  21,
  79996342996,
  199079406465491555728300704833740168396054047775480117985314,
  116914786166936277803004674019078289717581247916010884825170,
  200867255572497113427017395529988351474407547660316353956962,
  119551266355,
  37,
  53,
  7888018665877167222878050541670982746200,
  52285768168189963802412871004885253022585476558164632535042,
  52285768170051840169976017796335689764143711636731272888322,
  119551266355,
  69,
  85,
  142676033589880935415338150999595292277035069483223359684690,
  35532011344434468854911889595674603808150417467537524523122,
  63785418436,
  79027398356,
  147054917731765907448795953399769409688358922437954217656722,
  147054917740030320924542796451975389386031031276987215773714,
  200867255572431899944527599674931385372773478455362596464034,
  200867255572431899944518665932679288930687282838386453250082,
  200867255575139257321586257834954544336053557300512191152162,
  176893415020431500693211543481282664054150118177798443328930,
  33,
  7734483279331212245827255526163610599512,
  147054917731765907448819343845255905733461546584240712709138,
  147054917740030320924566186897461885431127403357165798293522,
  142676033596208658009248939758198040403314987588092023537746,
  140559237464234571665949061032901592657333207047540284850258,
  35532011344434468854574900889249202339519014672995094364274,
  35532011346291155420591377132245419815640486865682514837618,
  38720988502709764096,
  79027398356,
  196247575077034276420920097951980213316737131673318349340706,
  115498671989093275514010342326635856661520184296552108392530,
  10638602362176634883855428240543285024296,
  200867255572497113427002906314051357217825945978599600326370,
  200867255572664072964888146900414646553548349332642195343074,
  119551266355,
  2579074930110770280610048022943599893304,
  45280804009053721396201113209228118672751192197589479981106,
  82731370772,
  101,
  117,
  52285768168189963805363203436446355290003822098369840624386,
  50257341580720920224598607021376874994312103474812161307394,
  196247575077034276420909012844403557780453032389182912228770,
  196247575077239554911129916128061764037088609810644455157154,
  50368093005596546188155193587271820613248596716253198522802,
  82731370772,
  133,
  149,
  7734483279331212245827255526163610599512,
  142676033596208658009248939758198040403314987588092023537746,
  140559237464234571665949061032901592657333207047540284850258,
  35532011344434468854574900889249202339519014672995094364274,
  35532011346291155420591377132245419815640486865682514837618,
  119551266355,
  2579074930110770280610048022943599893304,
  45280804009053721396201113209228118672751192197589479981106,
  82731370772,
  165,
  181,
  52285768168189963805363203436446355290003822098369840624386,
  50257341580720920224598607021376874994312103474812161307394,
  50368093005596546188155193587271820613248596716253198522802,
  35532011346291155420507066877345202091777598501063583858802,
  35532011346920034083073910292409849888220995727150354006130,
  82731370772,
  197,
  213,
  36819895683,
  63785418436,
  32985348979,
  79996342996,
  147054917731765907448830017443027417821376866456088172560402,
  147054917740030320924576860495233397519036335174207812927506,
  196496721961339341097570065048463780098642891806739838428834,
  116914786166936277802914393129850997033238261336073054453842,
  116914786167640522792114816035185177902446968227728568877138,
  10652108641838212171359172559281318303272,
  196496721961339341097560145418866246798878794977226371528482,
  196496721962078372156784125518812467433562344706107590574114,
  186257608546421219783376271934793307399719586109203298018978,
  93222493392199973538696495185438189395494409996759602298946,
  200867255572497113427004269018164192960780884510598145440098,
  200867255572654769590532712439586239480596166132656619583842,
  198598908876401484986715799122378054164309185251136340230242,
  10097045191399227206641310654627519519016,
  5053601493314665039979843675643119423688,
  50056832154798975232,
  7888018665877167222878050541670982746200,
  147054917731765907448830017443027417821376866456088172560402,
  147054917740030320924576860495233397519036335174207812927506,
  93222493392199973537803105747869689572833365128281614660930,
  93222493393820245199906518539889167981883721703010186183490,
  38676839056246708976,
  79996342996,
  147054917731765907448830017443027417821376866456088172560402,
  147054917740030320924576860495233397519036335174207812927506,
  196496721961339341097570065048463780098642891806739838428834,
  116914786166936277802914393129850997033238261336073054453842,
  116914786167640522792114816035185177902446968227728568877138,
  10652108641838212171359172559281318303272,
  147054917740030320924576860495235798025350470314998492037138,
  147054917740136295590225281822208692074573339160548361633810,
  145900035872553748483038193291142259947894254698447966830610,
  196496721961339341097560145418866246798878794977226371528482,
  196496721962078372156784125518812467433562344706107590574114,
  186257608546421219783376271934793307399719586109203298018978,
  93222493392199973538696495185438189395494409996759602298946,
  200867255572497113427004269018164192960780884510598145440098,
  200867255572654769590532712439586239480596166132656619583842,
  198598908876401484986715799122378054164309185251136340230242,
  10097045191399227206641310654627519519016,
  5053601493314665039979843675643119423688,
  50056832154798975232,
  7888018665877167222878050541670982746200,
  52285768168189963802412871004885253022585476558164632535042,
  52285768170051840169976017796335689764143711636731272888322,
  147054917731765907448830017443027417821376866456088172560402,
  147054917740030320924576860495233397519036335174207812927506,
  93222493392199973537885774811032008614494512689760883749058,
  93222493393509157818799991132169755243030351742812376697922,
  38628809777042578608,
  32985348979,
  52285768542334382964914429656263973954749817242989535583794,
  52285768543351977031583695323763572900884057962340129806770,
  30623966896022206578068430763736300287790756255132887178802,
  30623966896022206578068430763747400585754935906590938628146,
  30623966897228025075629453079658949580977184563420070936626,
  145508261572563666437737293671798257234043168189668319051586,
  113765003297848788975606805188671522758427104399179426316098,
  147054917731765907451446827857204671859377226692206534852626,
  113706257760523845240130705759999518728016171063692287279122,
  30623966897228025075586055619126400247719822425487023424946,
  30623966897493333730946109035751878116419398048328921907250,
  29484474899376169201726618909822479007958045390455644767666,
  113706257760523845240130705760012011342419675331126328557586,
  112545945186697238470644039248696778742717835105997305151506,
  29484474899376169201726618909825316361579047408063043600434,
  29484474899376169201714432568815925517483215909166394525106,
  200867255572497113427027780772747263088690363295649593557090,
  200867255572657041391861038569641606913283012255497584852450,
  194615387820548175432983146982389174634708927265392847487074,
  200867255572431899944527599674870817145720938449975340138274,
  200867255572780782820326294895725366284126692208631043030818,
  194615387820548175432983146982391742088554747458272698040418,
  194615387820548175432961078442951164041182900063085570643170,
  193162747045496160904853218984415545272495478528526998569058,
  200867255572780782820326294895731049687604315483936921531042,
  200867255572955108268216924367389914277087263705256595075746,
  193162747045496160904842613180598133390399582678061296473314,
  192645824626256218903530554451868838231164002577987472982114,
  79996342996,
  200867255572955108268216924367391762538131978399913835072290,
  200867255572955108268203475486949363584762559072169457877026,
  200867255573113484588999716770330437744448066092160177769250,
  195530140620144825691080963721963090128701529642017130283042,
  29078916753570431851680399028515537366082057733631492421682,
  113765003297848788975028813244867111565327078314137980021186,
  113765003299162381921621750020327397182776556225994451583042,
  110556850158101108986660683317357771593452222182068335389378,
  116914786166936277802806173909662765909325795244134505644114,
  116914786168363093854135341918698917857353255331176384561234,
  195530140620144825691080963721966436121425889785155699205538,
  191179669194024078430895514570449468690623131703579260048546,
  110556850158101108986362214628591866917242006578781949830338,
  110556850158509037353576030330465717554345672498625180378306,
  192645824626256218903509225743742167783948975170119663433826,
  192645824626438974337977900552109396138120373766721463203938]

noncomputable def skel_1 : List ℕ := [
  192080203195457175657053346509073237845669935323833882902626,
  10363870633761048617040668080373737218984,
  191179669194024078430859886915680205136561142607339019190818,
  191179669194364214274915888158408720122593947558857311928866,
  190626575989257878066750643014348179042789167086345857434402,
  110556850158509037353514560178149810391149133260902103110466,
  110556850158750208980244784431514565032968437722740183651138,
  116914786168363093854043480188043502156337801007695453487186,
  116914786168899402166847365952327758509543384636437229994066,
  192080203195457175657053346509075322014998500580283195064418,
  192080203195457175656958579373950207221317222710278693533410,
  192080203196217666348704275985976467097093830363360789477090,
  188868575001791265880609314671876916685743845228334476570466,
  10333887391051324397525961770991960533544,
  112545945186697238470644039248756429386050671587645208920082,
  112545945187798866013723378960505420603089267795066164871186,
  190626575989257878066744822327886311075607603965930198936738,
  190626575989659908975757200826942308598026898175813374323874,
  188911421272639617951848356531630398658690754632360469639458,
  110556850158750208979845609948515210759190044518190218939714,
  110556850159722897926245199219392051461059213274750371695938,
  116914786168899402166716578768786073821247082742919934771282,
  116914786169569649495637269875620490194701338202394257784914,
  188868575001791265880609314671885431426549633549748473430114,
  188868575001791265880558282273482165089635671291009782737250,
  188868575002200583470951994721889412761481610387682644975202,
  186921060325601741507783904310377301884284938423813060651362,
  10240908667556010530956932818649547938472,
  52285768168189963802528786264291575553986111227081768566786,
  52285768174370934600829488369272159749842281400670957338626,
  112545945187798866013723378960590557867520715025919349096466,
  112545945188971571432712163537426915509376010718484916862994,
  188911421272639617951828157533477491766005438287480688244642,
  188911421273498111402599802297025273198129935094622073672610,
  179754399928676567982718486361716077358390274468506694088610,
  33,
  7888018665877167222878050541670982746200,
  200867255572955108268216924367391995931650435370076050201122,
  113765003297848788975028813244867111565327078314137980021186,
  113765003299162381921621750020327397182776556225994451583042,
  200867255572955108268216924367399680489769044527903476460578,
  200867255573271104252493803664659456233867549950034334187554,
  191852152257585359986292885401489659515845563845180371676194,
  10400326013684691068371262553300193130920,
  113765003299162381921497362008004098209279190362058352962754,
  113765003299777152008903126431162228768895006651985098386626,
  192645824626256218903442353158663027159989280134479480751970,
  192645824626940135848715313117521108432441523268029341632354,
  189881096414203031842271089999839872860447545134172837249122,
  112545945186697238470644039248740667933032694209246130077714,
  112545945187534386536656967003771887171077188813216108511250,
  191852152257585359986250435930649422776895188152228580228514,
  191852152257838867366010741923141189212666467458121721681186,
  189999718528335901249933898672679537545072130556541078404514,
  113765003299777152008826852898525771586567176368848162085314,
  113765003299990983836622680891401593227335158716072863029698,
  189881096414203031842271089999847303164203065446886646218850,
  189881096414203031842256143669103866608099284053927549676386,
  189881096414354904011335576005429317240859296014885063753826,
  189361897513396603001049229834686668552271376311004832989282,
  10299905380002806674320491161869985730600,
  52285768168189963802528786264291575553986111227081768566786,
  52285768174370934600829488369272159749842281400670957338626,
  112545945187534386536656967003789163500233599370299162230802,
  112545945187823397617452336031804844588942709694200677400594,
  189999718528335901249914447202987124037838800116293659476514,
  189999718528890416030478070858820524786040413071421177807394,
  189305778844264745489357608293080974839783521046224071022242,
  29484474899376169201714432568835694840705808928865196703794,
  29484474900805598360284695589990505565846646488173071302706,
  29152536404068488749235392329924080314076547282407956414514,
  113765003299990983836285380251657692397780016014216666821314,
  113765003301041722037056818330760412218583323188540258923202,
  145508261578079958206066856891895869785854144831009436085970,
  189361897513396603001049229834688666788591469433484908429410,
  189361897513396603000987319756908456420765916264113071821666,
  189361897513958427765468764107959085290182334496317127627618,
  188783130331737348460036678399402311839453804982166207368930,
  10262286834350614090735227640430171262504,
  8595855200,
  79996342996,
  198564680648136482778133036206426009825109950225346585428002,
  116914786166936277803004674019078289717581247916010884825170,
  200867255572497113427015339329726347673537473523901828631010,
  119551266355,
  229,
  245,
  7888018665877167222878050541670982746200,
  52285768168189963802412871004885253022585476558164632535042,
  52285768170051840169976017796335689764143711636731272888322,
  145508261572563666437638000476405268362882972660133086955842,
  138976759591082541615936372484397575816404658010686878452034,
  119551266355,
  261,
  277,
  142676033589880935415338150999595292277035069483223359684690,
  35532011344434468854911889595674603808150417467537524523122,
  63785418436,
  79027398356,
  147054917731765907448830017443027417821376866456088172560402,
  147054917740030320924576860495233397519036335174207812927506,
  196247575077034276420920097951980213316737131673318349340706,
  115498671989093275513913271515427959111121043319248509730898,
  115498671989797520503113694420762139980329750210904024154194,
  10638602362176634883855428240543285024296,
  147054917740030320924576860495234850713914542601175482499090,
  196247575077034276420909012844421052540188330889492995277858,
  196247575077780601217609487366298501700729431057949972758562,
  186234476880641940275829033988106882706520685603622301886114,
  93222493392199973538696495185438189395494409996759602298946,
  200867255572497113427002906314051357217825945978599600326370,
  200867255572664072964888146900414646553548349332642195343074,
  198558951187805899502343077927290424824898692110447762473058,
  10095791221284672034592372814041963153192,
  5053601493314665039979843675643119423688,
  51650883427861581008,
  7734483279331212245827255526163610599512,
  147054917731765907448830017443027417821376866456088172560402,
  147054917740030320924576860495233397519036335174207812927506,
  142676033596208658009248939758198040403314987588092023537746,
  140559237464234571665949061032901592657333207047540284850258,
  35532011344434468854492126732781521976741383870520137613426,
  35532011346909314916291543292492520178472466645218895069298,
  200867255572431899944527599674878410762853532248221019622306,
  200867255573015215963290553766978611598074363459925950070818,
  189079041151808951999039956345034606590275858657529431673762,
  93222493392199973538696495185438189395494409996759602298946,
  93222493400710120972924666570406547368461829319831200989250,
  200867255572497113427027780772745521744387758560829281140834,
  195892994856692692760595484156814458663327487622475772067938,
  10249995359413368017170231090744513783080,
  43632371214181963424,
  79027398356,
  196247575077034276420920097951980213316737131673318349340706,
  115498671989093275514010342326635856661520184296552108392530,
  10638602362176634883855428240543285024296,
  200867255572497113427002906314051357217825945978599600326370,
  200867255572664072964888146900414646553548349332642195343074,
  119551266355,
  2579074930110770280610048022943599893304,
  45280804009053721396201113209228118672751192197589479981106,
  91541222339,
  293,
  309,
  52285768168189963805363203436446355290003822098369840624386,
  50257341580720920224598607021376874994312103474812161307394,
  196247575077034276420909012844403557780453032389182912228770,
  196247575077239554911129916128061764037088609810644455157154,
  50368093005596546188155193587271820613248596716253198522802,
  91541222339,
  325,
  341,
  7734483279331212245827255526163610599512,
  142676033596208658009248939758198040403314987588092023537746,
  140559237464234571665949061032901592657333207047540284850258,
  35532011344434468854574900889249202339519014672995094364274,
  35532011346291155420591377132245419815640486865682514837618,
  119551266355,
  2579074930110770280610048022943599893304,
  45280804009053721396201113209228118672751192197589479981106,
  91541222339,
  357,
  373,
  52285768168189963805363203436446355290003822098369840624386,
  50257341580720920224598607021376874994312103474812161307394,
  50368093005596546188155193587271820613248596716253198522802,
  35532011346291155420507066877345202091777598501063583858802,
  35532011346920034083073910292409849888220995727150354006130,
  91541222339,
  389,
  405,
  73653535171,
  199340685912129600307595118689138027800779468336920468127762,
  157067691744939098159555030868154749627364655033008117704082,
  52285768542334382967211796388746578158810546290970972913714,
  52285768542334382966974869307225614310347034398518991755698,
  52285768552128598206500554103737824369267569866088926913586,
  51493841753631252064454054713731655538775652976394998749618,
  157067691744939098159555030868172603143035498201662082777106,
  156073449532010323296780508990622049812475576647906368636178,
  51493841753631252064454054713745531395993318510826946035762,
  51493841753631252064196542264268666131839103752225120950706,
  51493841753808411710309961555552178630167262527895954784306,
  51288150434282931984902015394856920779993241624285961361842,
  145508261560389937335473691587606922622734419359266603769026,
  145508261564013772322192399133484241816433434304199967349954,
  135524455694667519031182004965809258181612811267728357170370,
  200867255566968107789467329110467365726241557543333472397026,
  156073449532010323296780508990641027440264035629366585065490,
  155090614421205007821813130292616175330784377729841312563218,
  51288150434282931984774744268432077127014823395880641573682,
  51288150434378380176015743550720686437673576070711240294450,
  51015615034142991172140752775193853022733733324459287327538,
  155090614421205007821813130292630461285111775645593203900434,
  154398097420733180674829363921854470677499141149226283565074,
  51015615034142991172140752775201526006436513374249662021682,
  51015615034142991172108551296041035611803746189007166452530,
  154226999868347349618789745672408564570137556291307903647762,
  36819895683,
  51015615034142991171533254154306203993982632635405161398322,
  51015615034855176576264785903762594601841347988607918407730,
  47113162656381423500770931837325613537275260512051362201650,
  35532011344434468857304252168580481822888975994715445290738,
  27945931872702519619830889467407901678377906513114992895730,
  2554009665235583919488760624849635428152,
  34669583304507785216,
  142676033578848351911276183875731282262982987025667585998930,
  62816473812,
  50833524931650126364212732505864858591608359853328139519026,
  32985348979,
  52285768168189963805363203436716671181188700149197941457794,
  38070675886950800638552383481712543850180551746762018341762,
  50833524931650126364212732505877431767504678015423043600434,
  50833524931794264399654142406344731867283206867705428705330,
  50583340732087087741348951062514296376041848311184512484402,
  50583340732087087741348951062519224319222023006987510349874,
  50583340732087087741288964720583896302822936166451260654642,
  50583340732151149201684178922485233729244543437349758959666,
  38070675886950800638552383481744375306191087839810762416258,
  35528137827262939427323591194687538394556662719902163771522,
  50583340732151149201660955096993631682342314556081454416946,
  64644578244,
  154226999868347349618789745672425534708129351776925390995474,
  153625484331297123118905256190041181680189632229865762586642,
  50431125500311319043791168160478932070068847383194826838066,
  200867255566968107789467329110594130785792143835203050143842,
  88366375267,
  421,
  437,
  88366375267,
  453,
  469,
  65875827396,
  154226999868347349618789745672416482502989226816998001868818,
  154031006559238621424669171956574068791079174381275065614354,
  200867255566968107789467329110594130785792143835203050143842,
  50833524931692988265815879465902520272469651993580806340658,
  50833524931692988265789218400737796980633625480106152570034,
  84930401379,
  485,
  501,
  84930401379,
  517,
  533,
  51015615034142991172057978040685171939578473219498406389042,
  50645035088867586012095876708892533221798589578246805071154,
  35532011344434468854905921506789934105963165034273323352178,
  52285768168189963805363203436713617420401254147293532471426,
  38296994910737647319631196523910577528210980805443804545154,
  154226999868347349618789745672416466914457468954470755860498,
  154031717807779438332559733289020003577976630196255454134290,
  50645035088867586012095876708909445808590309804683697324082,
  50645035089072804830400916736798699127854727991271679328306,
  50282178607042051658647577943502511540772298470487861044530,
  38296994910737647319631196523943313902976430311387026957698,
  35711081914392529428412574761983019351213561821074652145026,
  50282178607042051658647577943509817209643791731402142122034,
  50282178607042051658574938937544695991768226958668767503666,
  50282178607126535766840137977549991248501251988281247137842,
  50113544608668642075348337241776026354440674831866533324082,
  200867255566968107789467329110594130785792143835203050143842,
  35711081914392529428412574762001987685387670807875178357378,
  34032855812759634529785287202310262375523413728250794762882,
  154031717807779438332559733289050602470358265089947166834706,
  152719396342760166331400883510260092474084804795111785365522,
  50113544608668642075348337241779495275272396372221559308338,
  50113544608668642075319075809444307010073283894894962455730,
  50113544608705204147072066766084854820459774661480278917170,
  50113544608705204147058199459532332532944063484460004062386,
  127341829136699534839501537955432755314488021912899839380802,
  34032855812759634529785287202318154507726381068203836480130,
  33289718943098000148160018741444922425260793127126020037250,
  61208604356,
  192892847487004797328637625998948746794649173808571454010210,
  152552042479432417327098749054845843103464268317729157546002,
  88366375267,
  152552042479432417327098749054892338029521250730242176188434,
  152552042479787849435222222908730150322627454148222612065938,
  89456475398806484263840442163830017696719155229487346257986,
  89456475403166910991552468659226958762549906250511007125570,
  192892847487004797326968880100632598811223292800969160912994,
  192892847488892954382294064811493238900462698202042971058274,
  152552042479787849434172807151755773795304615047215886431506,
  148869054986414201669899197832020886007455587751647787414802,
  50113544608705204147058199459565463631717233828342439870514,
  50113544608705204146469602127733037431026289310037298848818,
  49,
  10456742215174675300474632427418021519720,
  200867255566968107783631894850553656677692542581516979197858,
  200867255568415045989000726090722958926889992190717560936354,
  89456475398806484263840442163830017696719155229487346257986,
  89456475403166910991552468659226958762549906250511007125570,
  192892847488081930595405257821632560564795624795778110233698,
  190117664370768121031023159589167835084527616557622314170466,
  152552042479432417326100976288074646045061288607349626922898,
  149343748660069541467748614971217762517470016526187112195986,
  50113544608705204147058199459610500245851269816195567583282,
  50113544608705204146894036151297334478244201420923432938290,
  50113544609711421523245185794105377636235923130302479728690,
  49031033122981937896522793724736859853843383495000326144050]

noncomputable def skel_2 : List ℕ := [
  190117664370768121031023159589427223103446392913591191732322,
  190117664375501991464434768482539372359716189513429238677602,
  183994184842043379670737285664790643528777839029187006116706,
  13603100848,
  88366375267,
  152719396342760166331400883510301540349712079292586937810962,
  152719396342760166330871676369680166833121966813740219702802,
  152719396343115598438995150223517979126514427190135877758482,
  151799979085501764660165612877897669144896984642267933310994,
  50113544608705204146979865670151950819694273806144335049906,
  50113544609063941121007018644227042730299804308274161972402,
  49588685464260427806132373095310506479890563020457842311218,
  127341829144372584558618050142969356194323358031189855187138,
  119418403853685663342242497460438873785609871153456503337154,
  200867255566968107787798583212266359537672824403685604441442,
  200867255568811036841166285457150045671281710866841395117410,
  36818305480183005440,
  10889035743403784368642078952282426958184,
  200867255566968107783631894850549903156639664955584766804130,
  200867255568378176193097681191007378396804114879467309760674,
  50113544608705204146979865670151950819694273806144335049906,
  50113544609063941121007018644227042730299804308274161972402,
  49588685464260427806132373095310506479890563020457842311218,
  127341829144372584558618050142969356194323358031189855187138,
  119418403853685663342242497460438873785609871153456503337154,
  33289718943098000148160018741465723337500527198492030711554,
  31186496770650919285275482015716397958994744669501039359746,
  152719396342760166331400883510292073744807294110389480980498,
  152719396342760166330506215885963209465367728191367689116050,
  149130387005806930007217893954851406488603937790530732792210,
  49588685464260427806132373095344395751958491148668358361138,
  49588685464260427806084455943220587887885256615370922975922,
  49284407651503783428492882608664596213667159292468885717042,
  118763879348257104428686953342805455967558886017994176257602,
  31186496770650919285275482015759031105812773196920980899586,
  26032339748155359186758153759992048777481468578367793923842,
  149130387005806930007217893954866435460070757976096030851090,
  149130387005806930007175334411380636986568981132767309520658,
  148067535498798664502741938162828074702878515122297162956818,
  49284407651503783428492882608716997828487957670812222226482,
  49284407651503783428176031688173569191975870528608471133618,
  49,
  73653535203,
  199340685912485032415718592542704273455885976194797583047058,
  36819895683,
  142676033578848351917111618136200940266677688891005367589314,
  63785418452,
  62816473796,
  199340685912485032415718592542776330588974554103529825370130,
  177110109170864391363020203991692428502963282639800716230674,
  91806379214356971249615886502990643652567211699882844250178,
  91806379214965638206713128837388588418471930800234239123522,
  177110109170864391363020203991717841545113341284959215681554,
  173519380266160710795299993641920300574939416185634574827538,
  200867255566968107786632911928044616126338667974177697929698,
  32985348979,
  549,
  565,
  142676033590692366241563030349144385254634327011776833019970,
  140047004939772467271179491791599435593080966270741266325570,
  52285768544555918784353970529136667814253858091214185693234,
  32985348979,
  581,
  597,
  62816473796,
  199340685912485032415718592542776330588974554103529825370130,
  177110109170864391363020203991692428502963282639800716230674,
  91806379214356971249615886502990643652567211699882844250178,
  91806379214965638206713128837388588418471930800234239123522,
  177110109170864391363020203991717593205304834431273427533842,
  173551467265692009499983018592944329009031379714238236852242,
  200867255566968107786632911928044616126338667974177697929698,
  32985348979,
  613,
  629,
  142676033590692366241563030349144385254634327011776833019970,
  140047004939772467271179491791599435593080966270741266325570,
  52285768544555918784353970529136667814253858091214185693234,
  32985348979,
  645,
  661,
  142676033578848351911276183875731282262982987025667585998930,
  63785418436,
  199340685912485032415718592542761753885631417600890235781138,
  179525126278665603665507472921440197767618116784266804199442,
  62816473812,
  178401044727956875333368669508530276322799225094510003355666,
  32985348979,
  677,
  693,
  35532011344434468854903690492439556431347414539762751504498,
  119551266355,
  709,
  725,
  52285768544191069533228272631475492214423177588611288662066,
  62816473812,
  32985348979,
  741,
  757,
  35532011344434468854904365582302009175371151284404960100466,
  119551266355,
  773,
  789,
  36819895683,
  142676033578848351917111618136200940266677688891005367589314,
  63785418452,
  62816473796,
  91806379214356971249617391620042511435724910431665480294466,
  91806379214876780190572801232451033959181066115334999138370,
  32985348979,
  805,
  821,
  32985348979,
  837,
  853,
  62816473796,
  91806379214356971249617391620042511435724910431665480294466,
  91806379214876780190572801232451033959181066115334999138370,
  32985348979,
  869,
  885,
  32985348979,
  901,
  917,
  142676033578848351911276183875731282262982987025667585998930,
  63785418436,
  62816473812,
  32985348979,
  933,
  949,
  35532011344434468854903690492439556431347414539762751504498,
  119551266355,
  965,
  981,
  52285768544212464876882971504493506247196616424095999852594,
  62816473812,
  32985348979,
  997,
  1013,
  35532011344434468854905921506789934105963165034273323352178,
  119551266355,
  1029,
  1045,
  106019996436,
  200867255566968107789467329110213835604779201718159494296418,
  73653535171,
  36819895683,
  63785418436,
  63785418452,
  78058453731,
  154948398373865621291167421969537691793811704452511239766034,
  154948398373865621290723900210905253980981748061022070657938,
  154948398386544743729359284555120962171657031226653812609938,
  53531145094722782956249468844100972087750798920404543995954,
  53531145094722782956081977527031605541264088282830191827378,
  53531145105054350418490011336743761770896780881967925404722,
  200867255566968107786981905529550154411857645063108189749346,
  200867255570440723424091953350390392772299520026920729182306,
  196622256391441300928040626250343454646775007957882151561698,
  93222493392199973535862078002680875813231062532358351981250,
  93222493398941230608562383640996062853844129786086784657090,
  154948398386544743729125348033766418347123626600380096223122,
  154948398386747616831350960587614094701612933902614814261266,
  53531145105054350418039190719767739462474932162820685411506,
  53531145105585723471395898539038477985278099306121993893042,
  93222493398941230608562383641058328861502675811441778672194,
  93222493399808200825209619096566923295238716700765271147074,
  35532011344434468860900901855873196852321575474299728927218,
  2854774789268592813777415486297450302776,
  154847082697050913549705103198326225151826619732660116783122,
  52661299925715848557640521352224965175373929240282257162290,
  52661299925715848557527570327005840531348863809462322472114,
  52661299926158689351135687241729491861775911268922645545010,
  93222493399808200825209619096569892310794150329442012634050,
  2831524769068994098539856779800831215416,
  154847082697050913549705103198361105322772197346237504028690,
  154847082697050913549269368252282496657423899314375742997650,
  154847082697676251532974515272122192425761943693734004654098,
  150809418828780083351111316602506180718991906417129758147730,
  17,
  200867255566968107783631894850342255153459695331104494557602,
  89205233907,
  1061,
  1077,
  52285768168189963802446030777193491949339510448136233418754,
  78058453731,
  154948398373865621291167421969537691793811704452511239766034,
  154948398373865621290723900210905253980981748061022070657938,
  154948398386544743729359284555120962171657031226653812609938,
  53531145094722782956249468844108720671819821552422268960818,
  53531145094722782956081977527039354125331892592742422387122,
  53531145105149508569375000823298909731074189097856952479794,
  200867255566968107786981905529550154411857645063108189749346,
  200867255570440723424091953350390392772299520026920729182306,
  53531145105245033985657478611046171273543814555659784945714,
  93222493392199973535862078002681134551690571490221346952514,
  93222493399138602874824406296429126910455006469173827396290,
  154948398386544743729132663270155757791440276823131995078418,
  154948398386739927516991365278792183300947879478235095891986,
  53531145105245033985195930323394633541857882650706401536178,
  53531145105639950564484690860747371260340654271872189573298,
  93222493399138602874824406296491423020828398744374087300546,
  93222493399836410004757614324317678443992169964700006135234,
  35532011344434468860900901855873196852321575474299728927218,
  2852771799911123849671420691406144347192,
  154948398386739927516991365278804295422195613574122451238930,
  154438690968479003533439214353803410068313545793154154758162,
  52624351293656254641401389220640548955798206287575905206322,
  52624351293656254641292162634014533264361371696408204122674,
  52624351294064276436432640148752912405597556264636583510066,
  93222493399836410004757614324320467709750723387247619445058,
  2829924720200028538655422030831699705016,
  154438690968479003533439214353826045582150339987599741943826,
  154438690968479003533005245285598374047661845614377982517138,
  154438690969095454539080348954475797862332295008882895355922,
  150853477701418982207090099237460056173603134221161029722002,
  17,
  200867255566968107783631894850342255153607269283694170970530,
  89205233907,
  1093,
  1109,
  63785418452,
  78058453731,
  154948398373865621291167421969537691793811704452511239766034,
  154948398373865621290723900210905253980981748061022070657938,
  154948398386544743729359284555120962171657031226653812609938,
  53531145094722782956249468844100972087750798920404543995954,
  53531145094722782956081977527031605541264088282830191827378,
  53531145105054350418490011336743761770896780881967925404722,
  200867255566968107786981905529550154411857645063108189749346,
  200867255570440723424091953350390392772299520026920729182306,
  145508261572563666435566511800408496734019066414446942540226,
  133792802900962197364262082787779096700346587399320076734914,
  35532011344434468860889711847670766189350038698474413332978,
  154948398386544743729236414387061557272455154597353241768466,
  154948398386640311002972282385607332517986281997165473562642,
  53531145105054350417842952646648082114051460369348362612914,
  53531145105890318504386791743258349508065243417143422070962,
  2811277985510316924581227032342131466808,
  154948398386640311002972282385651151672688810675195504230418,
  154948398386640311002891043232365890073804444495525624736786,
  154948398386716818152021185054825507333442335512354239807506,
  152892984949366210574574714032359826298627077994514678284306,
  51858925518762565446514407724451458281190453046785362362418,
  51858925518830609114392563448387876148963579816775228850226,
  133792802900962197364262082787858611947319951307103217404482,
  120810877717281093231626921631320056487293377440853192100418,
  35532011344434468860889711847695358332982140189168954769522,
  152892984949366210574574714032369196257641927526979756621842,
  152892984949366210574087239927042272409271980478283166677650,
  17,
  200867255566968107783631894850342255153607269283694170970530,
  89205233907,
  1125,
  1141,
  52285768168189963802446030777193491949339510448136233418754,
  78058453731,
  154948398373865621291167421969537691793811704452511239766034,
  154948398373865621290723900210905253980981748061022070657938,
  154948398386544743729359284555120962171657031226653812609938,
  53531145094722782956249468844108720671819821552422268960818,
  53531145094722782956081977527039354125331892592742422387122,
  53531145105149508569375000823298909731074189097856952479794,
  200867255566968107786981905529550154411857645063108189749346,
  200867255570440723424091953350390392772299520026920729182306,
  145508261572563666435566511800408572919957478838178999817922,
  133765673689129144238988751795850786919755655395867189434050,
  35532011344434468860889711847670766189350038698474413332978,
  154948398386544743729237957929138419173703664714709687400594,
  154948398386638960893210312541501541718728280440392403386386,
  53531145105149508568725209311756848453632304918081283667762,
  53531145105928679227060825898152900448610687913834143921970,
  2810568263435545484272817359109378990264,
  154948398386638960893210312541546837370896354481083837841426,
  154948398386638960893129095769900573401630499565964823466386,
  154948398386715241724540386879239402732377456466224079699986,
  152841260418777266722790718693532519947351496861574406078482,
  133765673689129144238988751795930255776561957082657886629826,
  120814169626953043554654330302296253762398728980547525734338,
  35532011344434468860889711847695358332982140189168954769522,
  152841260418777266722790718693541925000632863839807889997842,
  152841260418777266722343614939679024680895781061126326341906,
  152841260419398640705033580175375189151999964622811192885266,
  150170170827021563424208687366256701744034228836780628005138,
  17,
  200867255566968107783631894850342255153607269283694170970530,
  89205233907,
  1157,
  1173,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782463168447528444207807303912593802919970,
  158562653492175037098363866189038532319796127598328022040610,
  52285768551865706995090750622058493440347805643395618046034,
  52285768552511230986141148853292131484884247308030049255506,
  158562653492175037098279478201803508600895204503152201039906,
  157474638715184177407294978484382658324214987094008321277986,
  200867255566968107787015828173609315506229646294983138466146,
  154948398373865621291167421969537691793811704452511239766034,
  154948398373865621290738590232838529190926382032500184024466]

noncomputable def skel_3 : List ℕ := [
  154948398386534917507077014987112621529049729265109684422034,
  157474638715184177407260750031912402990767998747981922697250,
  157056794976158800711646276095577585853158857973036511920162,
  52285768552578650799383604276222189555601937648038520553554,
  200867255566968107786898605591798023405806869889202729359842,
  156865227608456486832039850345105698162363383654045622206498,
  53531145094722782956249468844099424490335067749743817916466,
  53531145094722782956081977527030057943848604932744517622194,
  53531145105033348778811581054158919557421682619390266748978,
  200867255566968107786898605592178838047132927667261051613282,
  200867255570816030548616602094170302529848106886063658479714,
  154948398386534917506969371381708942039534774667166755855890,
  154948398386614825911747575817118753405732096137005432053266,
  156865227608456486832039850345312888292108114411559741437730,
  156865227608456486832023789942374742357051286444018117902370,
  156865227609072009918029148501104886333654402626306894608162,
  154268439169823054325543356023272596759100202155479828267042,
  145508261560389937335473691587724545792340479028639219267522,
  145508261568053581410409722723613440323512178506290087540674,
  131682463187647203781714658348840429289567664256193016575938,
  200867255570816030548531535883440542302743074806749044830690,
  200867255571223771885667456096064842638334508788966676394466,
  8362908844693502179976002908195510528168,
  154948398386614825911601069319921227392512026086266267500050,
  154948398386753481491771220923385698893863413294190997798418,
  154268439169823054325297878425547222695905471921692474364322,
  154268439170245270718981792545435682615069693994979723071906,
  153014152929731282389043603367217171308422281245618335964578,
  33,
  36819895683,
  63785418436,
  63785418452,
  78058453731,
  154948398373865621291167421969537691793811704452511239766034,
  154948398373865621290723900210905253980981748061022070657938,
  154948398386544743729359284555120962171657031226653812609938,
  200867255566968107786981905529550154411857645063108189749346,
  200867255570440723424091953350390392772299520026920729182306,
  198868217278807601190506637072598403317698415598876137357282,
  93222493392199973538337062805713732670239607915893569866306,
  93222493396217349165788238735848006157933190570151283104194,
  89205233907,
  1189,
  1205,
  200867255566968107783631894850342255153459695331104494557602,
  89205233907,
  1221,
  1237,
  52285768168189963802446030777193491949339510448136233418754,
  78058453731,
  154948398373865621291167421969537691793811704452511239766034,
  154948398373865621290723900210905253980981748061022070657938,
  154948398386544743729359284555120962171657031226653812609938,
  200867255566968107786981905529550154411857645063108189749346,
  200867255570440723424091953350390392772299520026920729182306,
  93222493392199973538533902759338378381968338886980338040514,
  93222493396217349165985078689472651869679111262044765657538,
  89205233907,
  1253,
  1269,
  200867255566968107783631894850342255153607269283694170970530,
  89205233907,
  1285,
  1301,
  63785418452,
  78058453731,
  154948398373865621291167421969537691793811704452511239766034,
  154948398373865621290723900210905253980981748061022070657938,
  154948398386544743729359284555120962171657031226653812609938,
  200867255566968107786981905529550154411857645063108189749346,
  200867255570440723424091953350390392772299520026920729182306,
  89205233907,
  1317,
  1333,
  200867255566968107783631894850342255153518724911920462797218,
  89205233907,
  1349,
  1365,
  52285768168189963802446030777193491949339510448136233418754,
  78058453731,
  154948398373865621291167421969537691793811704452511239766034,
  154948398373865621290723900210905253980981748061022070657938,
  154948398386544743729359284555120962171657031226653812609938,
  200867255566968107786981905529550154411857645063108189749346,
  200867255570440723424091953350390392772299520026920729182306,
  145508261572563666438285239791499673339688799316206926139458,
  141679172741303628332995953337196048635457299431735622864962,
  89205233907,
  1381,
  1397,
  200867255566968107783631894850342255153607269283694170970530,
  89205233907,
  1413,
  1429,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782331208494498657172610395195594168598562,
  156897435830779592311121179269240231772794202068102842155042,
  52285768551865706995161408442253529962775277612272942317650,
  52285768552305407434417828365965693824936954508578866069586,
  200867255566968107786706349726415127819048476787411726530530,
  200867255567267313313431311894935000039532720249898318329826,
  52285768168189963803890189605423703287929602720895590389506,
  52285768179048072985164869879367329632256746093043557521154,
  154948398373865621291167421969537691793811704452511239766034,
  154948398373865621290377998571980009416749913231696268892178,
  154948398386876468664081957877709884439401283063985732589586,
  52285768552305407434365725431559932347381909748335983460434,
  52285768552458467292351551387088163050387739239542348054610,
  2834417172489868895462871420350587143560,
  52285768179048072984713675001228095941386469757051511767042,
  52285768179429078951511136471834820875853279947531971723266,
  156897435830779592311121179269335566638180809226035924796066,
  156897435830907286987913967139765726687654835728460237766690,
  156607176461247606263580443255017661718352206061162223383202,
  52285768552458467292351551387101977861015288126474531163474,
  52285768552515061879601981793581876596582815158711359635538,
  200867255567267313313431311895315295220545662366985532473442,
  200867255571782780571174394778968471276985231964354469953634,
  8489692047305270355503560412098596644648,
  156607176461247606263555708988456449462003700765664549004450,
  156607176461753405893799858849759508576565758649142543377570,
  154943364648012942448824210371505281511438934093421409320866,
  145508261560389937335790987565292008382818314765885760067650,
  145508261570105744331214498769601908585754958847175462088514,
  128860001874075448069105801742304282399987963399883832678466,
  52285768552515061879533417006504684106458033974075753234514,
  52285768552651700200498246837937559738168641033143475765330,
  8399496628179466912180158776821575957160,
  38302803810545080432,
  100772714691,
  199340685913967444486164555190939373776541975233555215679506,
  158332966608881563274451812957400047480958350119608755683346,
  53531145094722782956249468844244717549375840993780925726770,
  53531145106426964552337784949327646487067865182270052630578,
  200867255566968107789467329110606615388704319766473966290402,
  36819895683,
  53531145106448434551221527340877036676523178630527385027890,
  145508261560389937337622294349854819698954324671465745966786,
  142676033578848351916425803716178658729085516739927531428290,
  63785418452,
  62816473796,
  89205233907,
  53531145106448434551221527340929090124842294728284142829618,
  53531145106448434551004809581348771188019878896834571206962,
  53531145106476870483833085181021258657900293973926670714162,
  52132712432666585628622608117066251735017619829566453383474,
  158332966608881563274451812957463960154215553326314267082770,
  156705915980900923326519411800695481741357002090716025799954,
  52132712432666585628622608117073325389324612038036847329330,
  52132712432666585628598473834497025022565459522373206212914,
  52132712432682180121576833826810717046860457503408955326514,
  52086703519314060195111700942954344812521016831147530846514,
  91806379214356971249056861918081280975174847833486351401026,
  156705915980900923326519411800704793272891982430682451279890,
  156515396030500038659769180921449338026081333934075341176850,
  88704771171,
  1445,
  1461,
  88704771171,
  1477,
  1493,
  35532011344434468860985911367278267274482684353756234619378,
  35532011344434468860900901856024554055622322419011180665330,
  88704771171,
  158332966608881563274451812957407431802925676096402541772818,
  158115546048887730232939104833790384739710485674955129225234,
  142676033590692366241004067301261061085243256730864862443970,
  200867255567994003742456242048642674531124688006646968877154,
  92771293683,
  1509,
  1525,
  10889035743406639912818772983698809119848,
  200867255566968107783631894850469020213157855575563748717346,
  200867255567713761423725408125526180459747292363098734932770,
  199733652041537494792893924065194145887654467767781960974370,
  142676033590692366241004067301065760056463006942502966001730,
  158332966608881563274451812957405406217019702591500339642386,
  158174396159937937221038062426505165796203035247049036529682,
  92771293683,
  1541,
  1557,
  52285768168189963802446030777193491949339510448136233418754,
  62816473796,
  89205233907,
  53531145106448434551221527340929090124842294728284142829618,
  53531145106448434551019743387704277489217173502299519919794,
  52153105361276495815235352965323572611852883198323027945138,
  158332966608881563274451812957464613203192879277776499114002,
  156692179642696003833466245698949358312949714177888255690002,
  52153105361287104915645981284601801673691045029959721549874,
  91806379214356971249056861918081280975174847833486351401026,
  52153105361287104915645981284606554449853051589133611302962,
  52153105361287104915628442872056976011793357837040640510514,
  52153105361306222447230598078145674123143901513733111808050,
  52112098010533389435379365190153302214284677012599301130802,
  52112098010533389435379365190155813200737285257291997642802,
  52112098010533389435363022232969478793958177449422884882994,
  52112098010541950613043680800609292374543141434326014492722,
  88704771171,
  1573,
  1589,
  88704771171,
  1605,
  1621,
  35532011344434468860985911367278267274482684353756234619378,
  35532011344434468860900901856024554055622322419011180665330,
  88704771171,
  158332966608881563274451812957407431802925676096402541772818,
  158115546048887730232939104833790384739710485674955129225234,
  142676033590692366241004067301261061085243256730864862443970,
  200867255568093039478968769013168931753559680075643437898978,
  92771293683,
  1637,
  1653,
  10889035743406639912818772983698809119848,
  200867255566968107783631894850543332002551856909136163797154,
  200867255568314997964169529106240219936306506135152578558114,
  142676033590692366241004067301065760056463006942502966001730,
  92771293683,
  1669,
  1685,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782328010668388497431992892171692265177122,
  156859535001119017471920788925100207207884565676750450720802,
  52285768551865706995070163357697294083492276986698572759122,
  52285768552568729537562105871490282879519264837506378498130,
  156859535001119017471920788925336060874365046363674913506466,
  156859535001923014347736383796184180861086555645341644326050,
  153406394527136651472302791140059685648600286756832525942818,
  200867255566968107786818284887259623749433552432547496748386,
  200867255571463902956146970979093949287079912342756640187746,
  8316177310974497760736457564723376133288,
  73786976298608208368,
  6902229891926494061810893932670965094600,
  65970697827,
  10889035743360790166024401303189587418600,
  36819895683,
  127323668354275973260037791348129251202154334298305105701698,
  127323668356314882133333040026783219694182249587702073600834,
  119651076218830164890747254506666813452987360940886306744642,
  145508261560389937332472674509891146405588430246915305556050,
  145508261564894608546839519516776789745622409218270252277458,
  125705448470219220210342018388056422667731719321798182881362,
  52285768168189963802446030777193491949339510448136233418754,
  89205233907,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652919335708338,
  63629620564,
  200867255566968107783424770244473210599574003695334218268706,
  181247215575422754831022046197554524177009216905320274591778,
  92994794528299948115438735081086079203591074754048629274962,
  92994794529753591701904877634480758680828832312384216234322,
  181247215575422754830874369050380699398484674410393194463266,
  175537866584701598953012361776615480761120438166703180873762,
  119551266355,
  1701,
  1717,
  119551266355,
  1733,
  1749,
  52285768168189963802446030777499592325765787253318287053442,
  45489325918182331213154732919303726344221151216318851273346,
  125705448470219220210342018388110801416707100349748906021970,
  125705448471301864113402680009270190383630255385638902944850,
  116188866482637918990262478083145804777871883419058327296978,
  116975075980951655776117197316510399334356432984614212361922,
  118898431411,
  2551333613669351699255714205393551633080,
  116975075980951655776117197316526832879308969758235958444098,
  116975075982163609766200965370130196889049224914978803286082,
  115183707672816677524924822820966347220523505691101834441666,
  114938684232257660624896391616973390088067388919342025550418,
  114938684232257660624896391616990077753001517779152014379730,
  114938684232944391514785662261215461593987145093959244578898,
  119551266323,
  1765,
  1781,
  35532011344434468860588797617936707554853798970939140768498,
  114624775568007503345668343133289987254497817338655906418898,
  114624775568239313973264626362310342338736267410394597818450,
  18313747892,
  1797,
  1813,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  52285768168189963805363203436386259847525951702226129138434,
  52285768168189963804641696478400379631291662338657318415490,
  52285768178718317136959003299445039430270830643084106564738,
  200867255566968107782333605997008266421964612025043312967714,
  156925924496359651346349750794421183689951854801446026346530,
  52285768551865706995173902203745283355239247749820276801618,
  52285768552267605319287092563705884716083499104991686164562,
  200867255567252138004090720646465668245985435383939220451682,
  156908317260278166741526215099372312674571225177688020724834,
  2785612036173327457222999421340967273736,
  8506016922731918073392703673781780837480,
  51385472319934325394032360568333364777074565839088911314434,
  51385472319934325393296950819719360685023545015471102516226]

noncomputable def skel_4 : List ℕ := [
  1,
  18649641347,
  2441615158328037850729165376858320150920,
  127323668354275973260113652529237261344169481146657955479618,
  127323668354681474548372980492999167069516456210680281278914,
  120229625647365887405331691678028938214515684546397166731330,
  145508261560389937332472674509944545818376392477132560383442,
  145508261565419832126151589550889525883586563606664838252882,
  118683876040841834968953761127162530118594213982547268451794,
  35532011344434468859811998285782675689969110815293777012466,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652926207655986,
  35532011344434468859267546500737415108792878485790801055090,
  87699803619,
  61954278468,
  199340685913967444486164555190658215544466469988135900020754,
  174513318862375752057424638861025438007341559576787364610066,
  118683876040841834968953761127166033913846771254136692015954,
  118683876041667999613063411789139183547458338281200657630034,
  182849484747800550020449920482545591998367985340357480651234,
  174513318862375752057424638861038455005124987774947158917138,
  173267894232429490431004569177287242300569408033255543799826,
  63213129684,
  1829,
  1845,
  61999189844,
  1861,
  1877,
  10889035743398386559719981220278326840808,
  200867255566968107783631894850532641511669119847735641866530,
  200867255568215868015719766942996523899241465015682136899874,
  197577120650317814847637175756654065925349511014821585223714,
  120229625649576931200975529785179595291494075144663363705666,
  118683876043667028612527529524515193793042449152029917341394,
  120229625649576931200899203345877686983758265872471770370114,
  120229625649861557789675197983039273521690099361868427874754,
  119551266355,
  2579074930110770280610048022943599893304,
  45280804009053721396201113209228118672751192197589479981106,
  120229625649861557789675197983055707066596604922313735929922,
  120229625650329668899196973295968830877431232697198595539010,
  120229625651090779264188645484509611512328421020669518050498,
  118136308203852034015500231932795869662828025639454738831554,
  119551266323,
  1893,
  1909,
  17887687220,
  1925,
  1941,
  65970697812,
  45622455683,
  127323668354275973260033976044341117890075879497530156801602,
  127323668355809034373547097564155755007837261754153301990978,
  122783788562356717035429333219178660349993781532594437440962,
  89205233907,
  1957,
  1973,
  2747278514699393064412790753332781084040,
  96416282754865401169104200354569472517713608756480540934226,
  52285768551865706995298560164799202130372886081902013841490,
  50678343659860608296436343533449827472813591975237456315266,
  50678343671187446997350628686297522011012887471688804811650,
  200867255566968107783631894850745621375507026596163442501154,
  200867255566968107782345047872677172634107691932382524342306,
  33,
  52285768168189963802446030777518249092366455949482107338754,
  44619343427310625786408384659842161624777500111911392378882,
  127323668354275973260030851610130108963010230482648609234882,
  127323668355847691713554337749917761812240658631446925749186,
  118856610475837230887078102707244834690512592471228479825730,
  145508261573307278465569768298684907304317148746041916122194,
  145508261573307278465550880710389698759252714839363739975762,
  123623863639161270606870051534167233623570284267740422251730,
  44619343427310625786169540312564978989590699918732350717954,
  44619343432201842002034817765340372844721850616753692868610,
  118856610475837230887046273024934788834649917326759740863298,
  117595943950543363161917267222728485970054723279804572136258,
  119844141293286864753879615689848312909868574907674862288978,
  71468255859,
  44619343432312989656558724811039883360897278702656902135810,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652898719865266,
  71468255843,
  1989,
  2005,
  87699803619,
  2021,
  2037,
  24999183732,
  68375879411,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652926207655986,
  106019996436,
  200867255566968107789467329110213835604779201718159494296418,
  73653535171,
  36819895683,
  52285768542334382966779502860250165669957170128020570531506,
  63785418436,
  63785418452,
  34187939827,
  2053,
  2069,
  34187939827,
  2085,
  2101,
  63785418452,
  34187939827,
  2117,
  2133,
  34187939827,
  2149,
  2165,
  142676033578848351911276183875731282262982987025667585998930,
  63785418436,
  62816473812,
  34187939827,
  2181,
  2197,
  36536347794992823276964771024122073437583764215536671522930,
  78058453731,
  2213,
  2229,
  62816473812,
  34187939827,
  2245,
  2261,
  36536347794992823276964771024122073437583764215536671522930,
  78058453731,
  2277,
  2293,
  36819895683,
  63785418436,
  63785418452,
  34187939827,
  2309,
  2325,
  34187939827,
  2341,
  2357,
  52285768542334382966779502860250165669957170128020570531506,
  63785418452,
  34187939827,
  2373,
  2389,
  34187939827,
  2405,
  2421,
  142676033578848351911276183875731282262982987025667585998930,
  63785418436,
  62816473812,
  34187939827,
  2437,
  2453,
  36536347794992823276964771024122073437583764215536671522930,
  78058453731,
  2469,
  2485,
  62816473812,
  34187939827,
  2501,
  2517,
  36536347794992823276964771024122073437583764215536671522930,
  78058453731,
  2533,
  2549,
  100772714691,
  199340685913967444486164555190944181098397453089922797797394,
  158190519726609286109565045772686628297796344653278194171922,
  52285768542334382967211796388951525754512568295922832769074,
  52285768554005398564014171210609425514818691731556149493810,
  52024891493870932679481574500845776580851333990676396035378,
  158190519726609286109565045772747843522262256132975742681106,
  156661740749331090441386020679238695861171709575506255889682,
  52024891493870932679481574500862681451319044616479932678194,
  52024891493870932679198785453359433356779065447196719369522,
  52024891493958942831461644352868244009115077899741269327922,
  51873134214888160488035859031773767047526814609118298164530,
  145508261560389937337622294350484509402883715855711208682306,
  46728351752731289229544349980933658132278656503396128994114,
  200867255566968107789467329110608073596444648877045469493602,
  70,
  6902229891926494061810893932670965094600,
  65970697827,
  10889035743360790166024401303189587418600,
  36819895683,
  52285768542334382966779502860250165669957170128020570531506,
  127323668354275973260081205217131169889468165477412383514690,
  127323668355877955479972530115966572994254966575794546565186,
  120408682188104710530846696449156863272027144596534663340098,
  145508261560389937332472674509935654598714861656125021821138,
  145508261564626314509884441710663116945799915618151086102738,
  121819773288448788760793983932062888088123779387629305272530,
  6603863142586058107382826156165617824728,
  121819773289088303049462521887411058250737767990876607058898,
  121819773290206060390517272258189384995653438734068605490002,
  119908252990379980244896529404434471852880146447438076154834,
  34187939827,
  52285768168189963802528786264237841344151018032977437268610,
  30644588051738644218950462093351664926517309236692075420290,
  52285768542334382964988037471806223198036368502232478824370,
  32420209370772108807217241478007302366065241162154152212402,
  120408682188104710530809436455911583736166557816175170968770,
  113548377227191218915826442734907054113373903570981028388034,
  199340685913967444486164555190532693619617214308078275526674,
  194560739721262995850935973427379878372218241586101697380370,
  32420209370772108807199483893739546868356513348523374852914,
  32420209370997486410260421457945665394237550132720977313842,
  113548377227191218915826442734923488876628746497720284348482,
  113548377229042925098231628381098425571275392393577779691586,
  94439120133891362095573279641145845099103381134394869678146,
  106106456909823553528063240873816553643561843243804988434130,
  194560739721262995850935973427489483553758246012324216307730,
  176150284504536254429109707345754805528580431920881123459090,
  192892847487004797322802191738596219982039313532501660532770,
  32420209370997486410260421457965951936911428110397827186738,
  32420209370997486410216202326596744268992666101365740928690,
  32420209374116913646795377676391924104928953923971642818610,
  28611693622033045617349487322669821385691240860486962773682,
  94439120133891362095573279641153719418539975090045737500738,
  106106456909823553528063240873832925424707547130705545920338,
  200867255567252138004090720646355178817850635259361353662306,
  175772705999629931637856803011634395862520383171504696852322,
  9528657485422731560914229819786410175336,
  30644588051738644218950462093395195577974873071663509393538,
  25198839892523415082771649372742662556615103946469736435842,
  176150284504536254428520244279550857060204729906255179009298,
  28611693622033045617349487322674933267128717042711439343666,
  28611693622033045617026232890477463734495840375457259429810,
  28611693624227986880840156979555985676852310078090547273650,
  94439120133891362095573279641171352879000547953216124354626,
  94439120133891362095351170786694768922690444463724946847042,
  94439120135695014179018675800971041889189493990519287578690,
  79320878770331370190763640591920706772427215569715026523458,
  65,
  52285768168189963802446030777193491949339510448136233418754,
  63773606852,
  2565,
  2581,
  142676033578848351911276183875731282262982987025667585998930,
  62816473812,
  34187939827,
  2597,
  2613,
  36536347794992823276964771024122073437583764215536671522930,
  63785418436,
  2629,
  2645,
  18649641347,
  2441615158328037850729165376858320150920,
  52285768542334382966779502860250165669957170128020570531506,
  127323668354275973260184465915513957874917447821413427161538,
  127323668354681474548443793879275863600258677713429113317826,
  123792141630926427434011924717056591294184024940687987812802,
  145508261560389937332472674509944829712893805025983591650002,
  145508261565637662886989257963768068012278840447246312572242,
  121819773289460137137898800185167839154591094191421912979666,
  36536347794992823280302716224784815775609943539096068184178,
  123792141630926427433866810374030645526142083860864552380482,
  119575384743407049278751318192280690088459600026899965519938,
  87699803619,
  61730453572,
  2661,
  2677,
  10889035743398386559719981220278326840808,
  200867255566968107783631894850506995812695358326519944962338,
  200867255567995867592732539143509515827911786937758826094882,
  119575384745401011087211214331753139986974830397726933194690,
  121819773292067500020634900169642244594846348665123615696594,
  119575384746572224577634988616725304224620424395297661818690,
  121819773293582488383747189049886339885301787939071770227154,
  120528416075729614799935986751515458721809208398395822663634,
  17887687220,
  2693,
  2709,
  65970697812,
  34187939827,
  2725,
  2741,
  65970697843,
  2757,
  2773,
  108425178132,
  200867255566968107789467329110087070545228615426289916549602,
  100772714691,
  36819895683,
  63785418436,
  63785418452,
  74622479843,
  2789,
  2805,
  52285768168189963802446030777193491949339510448136233418754,
  74622479843,
  2821,
  2837,
  63785418452,
  74622479843,
  2853,
  2869,
  52285768168189963802528786263784515313275008865578958559618,
  52285768168189963802446030777274875111852201036756950188034]

noncomputable def skel_5 : List ℕ := [
  74622479843,
  2885,
  2901,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782463168447528444207807303912593802919970,
  158562653492175037098363866189038532319796127598328022040610,
  158562653492175037098306323989013697150043496331196988653602,
  157811674181343458894327527864069152169433906341598642307106,
  52285768551865706995115040267892357778599878889818388693074,
  52285768552441976762405832068922053146343756839323625848914,
  200867255566968107787443057376716518927432515926842999518050,
  158463575360647939285183909928869231454631706190616526323730,
  158463575373177100449844061029529929354406464951816505010962,
  157811674181343458894270543328896369402359714734714434617378,
  157106030885142147271758892420052256755625134917548410667042,
  200867255566968107786898605591671258346256283597340023560674,
  53531145094722782956249468844093988791504612215972501127218,
  53531145104963430149814664405617733927785461785134730909490,
  52285768552523795975175949665342058207777699066758188499026,
  200867255566968107786898605592031067063246486484117789893986,
  200867255568639052665728523319524886594609663509279169340770,
  158463575373177100449560694612813698909891669674360723360274,
  158463575373238089503187238596695933234411382841773094488594,
  157106030885142147271758892420120977258679669719820576987554,
  157106030885208329306530543461706433450408477615554335840674,
  156660350801397693301574794862573768899611030941343437291554,
  145508261560389937337622294349854819698983839461873730086594,
  145508261562068910354055254204039222118989320643371397336386,
  52285768552523795975139890167638809210655498752245616345170,
  8492574634060830733027903812280056038568,
  158463575373238089503187238596705303816499565398452588249106,
  157937762721382355309954310272544946139872512159748951375890,
  156660350801397693301537201081723160229552595292174971340962,
  53531145105056618996807737554149316400710919572992091488306,
  145508261562068910352354909974628837214661472869752369205442,
  145508261565016110850236123820627362923977584051135600617154,
  52285768552523795975082884974831845124359008940951133487186,
  52285768552699118684422861237794320264241203191955450757202,
  157937762721382355309909258132472111696435725433986590751250,
  157755139837236611345340025698212276951283907381221042159634,
  200867255568639052665728523319545373058632402739579318593250,
  200867255568869876659574343432012208480549298859145962088162,
  156660350801397693301537201081745395990346850959412434404898,
  156660350801473428592257844542539600838638503602071641884194,
  52285768552699118684365349704772805815818330036533364523090,
  52285768552847289103966397821177254812592881374479542911058,
  70582969668,
  53531145105056618996657583062760477598048014085354522508978,
  103157125652234843373932363297287393769344452938344278978626,
  90407824627,
  53531145105056618996657583062791806707317867309377685291058,
  52212349819152678422521151624184211310701595724739778707506,
  200867255568869876659398199182651708049315554191620751848418,
  200867255569392210811298198661090022906370489292100174443490,
  157755139837236611345340025698220025148116696326051863724050,
  157755139837236611345167112913346012114076019453056314466066,
  157755139837382464882855376968350524178307451681054079541010,
  156954998885234742725930745661887428721110322115416722243602,
  103157125652234843373932363297333846819519905323178348511298,
  156954998885234742725930745661898180012741804158107554676754,
  156954998885234742725865623965969279421057291580882537897746,
  156954998885273482212761622235854882918845314124727931592466,
  156660350801473428592257844542666727794101306373617222773026,
  154027772642448989903222146405471735412034031819580641470754,
  52212349819152678422521151624212782948112172929017404457010,
  52212349819462796069743355740028844511367601145426053431346,
  8349862286135123645337819717252049236776,
  52285768168189963802731595604946601373231073730021367680770,
  52285768180166429352695235999004619971697530925694606053122,
  52215663804987988493292709295307178245929640156642798049666,
  52212349819462796069635747202911369735303025663592413475634,
  52069114053682726979295403706008878965902324540249952432946,
  103157125652234843372981536743456321216085989378328518066882,
  103157125661998992895921448637841532118880447975574439068354,
  52285768552847289103303261690919362153295827997174349693010,
  52285768554055078734114204911811907630804070211815890485330,
  200867255569392210810757982035852896028669646176164659299298,
  200867255571669019503992286950647941938787400054408995374050,
  2532805472,
  54707582851,
  51233889942851145480744725545110570231483367127779836847746,
  17527825028,
  103157125652234843373105219363950766539784999971087390093378,
  103157125655899336146368428472105094536162982731618972348482,
  52285768552847289103966397821359249086249906339683161447506,
  52285768553277566389472864409791031024642645521594531814482,
  50258252633324750243640212383555555575480305192826979745874,
  200867255568869876659365685060288382166009037071501267793378,
  200867255569498204510948581955313483359535879783565372650978,
  157755139837236611344748101848380755840117444877635687887506,
  157755139837388748727182053428777122119617420515303958824978,
  155557856074315784476726434902444981822583446757617250415250,
  156660350801473428592257844542722617858523398598635024742818,
  156660350801473428591780970612844440879016009178171339440162,
  33,
  50553471095209369953199497468024550902112469468867419891330,
  103157125652234843373483185738030953679095397216812763388866,
  103157125654147831916581647604838583880823848807026503130050,
  157755139837236611345097487052002656389699680190134231448338,
  157755139837425166410670497696430753700194161097704178974738,
  157411604734416294537618065294248477903079611240776013658898,
  156660350801473428592257844542606887250510845917937410030882,
  154849460197551527898394824305367802619202078062755657334050,
  53531145105056618996160241696997039635755980421618908831282,
  53531145105439140194059200205333935946330737665224505597490,
  103157125654147831916581647604846469422955916182174700778690,
  103157125654317106071460238026843282879008524700531014179778,
  8394406057733636426426922175127903830824,
  2849225592981521034143345325170142222520,
  157411604734416294537618065294311008859124598342745386385426,
  157411604734416294537566470718219553307041160442261928075410,
  157411604734464021181221333863351072376260704284149693808658,
  154682528930500569758336045332435136251659849202162439553042,
  154849460197809517945552818225642581813051694421262422318370,
  154849460198040712819955992807359515236507334919996145926178,
  153490800385492253408167023688521860093986579596090038099234,
  52558935321993456158957182517408222669274468306317972865074,
  52558935321993456158905538979579983902053373286520821007922,
  52558935322125215364291473885478305452464793242448820061746,
  103157125654317106071460238026881850387035642169178185531458,
  103157125654317106071069084668973271446659541817287097171138,
  103157125658763893567022138115369015987611817151167274925250,
  52285768552847289103731592188429989712441373680858038272082,
  52285768553374530377810413653322155540379185948728060018770,
  200867255568869876659008688456532109650415212920987844373090,
  200867255570903815079493242759032915075985312701748842621538,
  8320752961724480130032977415304318158888,
  2838625518951964864373120435202759115064,
  37921243245107311376,
  2454677303925319176011432840936469788552,
  156660350801473428592234026614847093428827859400284801335330,
  156385890615273687887862984932025051331158367356580597334050,
  103157125652234843373105219363950766539784999971087390093378,
  103157125655899336146368428472105094536162982731618972348482,
  52285768552847289103966397821359249086249906339683161447506,
  52285768553277566389472864409791031024642645521594531814482,
  50258252633324750243640212383555555575480305192826979745874,
  45280804009053721392248518742894754573973284465689117370370,
  42519059223914973000490953208024675390128894544311303317506,
  157755139837236611344748101848380755840117444877635687887506,
  157755139837835241267816429733040199923911360132037128224786,
  155557856074762277017360811206708059626877386374323332526738,
  156385890615273687887862984932208706154142970958259140487330,
  156385890615273687887426118400074695356625612274867921485858,
  33,
  145508261574876753258506071632140070554656714269183783137346,
  142696338223890592972904961446215358243046210880700776219458,
  90407824755,
  53531145105056618996807737554180645509980388512731303510066,
  53531145105056618996672688772709908758247840079750104298290,
  52226386782398390332996086261004440247568193506102559847218,
  200867255568869876659398199192792912851141389403594377491554,
  200867255569392210811298198671231227708196324504073800086626,
  157755139837236611345340025698219583410872408393350482231314,
  157755139837236611345167729549303545396741726158445788406162,
  157755139837380453765066830021373850178317293166139226071442,
  156980663508736995787630362775824057707840184000030674255890,
  142696338223890592972904961446262041414143884673883622604866,
  139512502599352410478947068758192228897695762152085430206530,
  156980663508736995787630362775834750040726057996984638242834,
  156980663508736995787567391552807691022875750062998106022290,
  156980663508775328547200374434101701433676995281844001972626,
  156430340468847181799002136126371261214380564460298280370210,
  52226386782398390332996086261032692905651135555910374522930,
  52226386782705239745030845561795189756756977503167458574386,
  52071415603073901252851813609606176380170693328218849751858,
  156980663508775328547178100900347259278767529128898956650386,
  156430340468847181799002136126377750175945828464946815415714,
  52071415603073901252730469368350892611020220117690709390130,
  200867255569392210811227385284954531177454103001324074257122,
  200867255569627200122581175479494898244437662471396925590242,
  156980663508775328547178100900380173384233720587208376713234,
  156980663508775328547126973367334661119443309316815755778450,
  156980663509000288621001440004678602376877142201497265215890,
  155104406133607518922635542128495809122854960495223533207570,
  139512502599352410478947068758237999086594311836486340201410,
  135628757441836492960806221857659786444954323652074727295938,
  52285768168189963803313212999044050897196721818738788648706,
  52285768179572072766951050973221998870849238467132487354114,
  155104406133607518922635542128502422424331474616269475414034,
  155104406133607518922465773208387818615358748440376207055250,
  155104406133643053199913198291758306233388474797451088861586,
  156430340468847181799002136126526234560370618324053310889762,
  156430340468847181798982211427639557692914771735466670555170,
  156430340469654242109001025545201376178998136831996292235298,
  152940111993957922349337228532403579630184258833678914084642,
  52071415603073901252730469368396916396015047263451636301874,
  52071415603503232063250287381748882765739691427988934492210,
  51610505596966402974342308588747277666683111229599557825330,
  200867255569627200122581175479607319703731159333258045898978,
  200867255571743870344143268498872000222705357169970104451298,
  8290900084201276639901535051665474154920,
  38101200587553432464,
  142696338223890592972904961446235947234373256474686111902786,
  54707582723,
  2917,
  2933,
  6902229891926494061810893932670965094600,
  18649641347,
  2441615158328037850729165376858320150920,
  145508261560389937332472674509937319719311426639048944415698,
  145508261565419832126151589550882299784507607235733873625426,
  120132292912473779806566885097711671465948957153082015160530,
  36536347794992823281605856103587718153109751980380644211058,
  45039849952167140793899645258985329003711030122285723103874,
  39769223268565773142147082629154923177424701330446582362754,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652905591812914,
  120132292912473779806566885097719340704820108217890288192594,
  36536347794992823281278478734154451921554505382757866529522,
  120132292913236933216000514859324724610037499683859496697938,
  74622479843,
  158463575360647939285183909928869231454631706190616526323730,
  158463575360647939284719442363579825732541576081142192765458,
  158463575373341659608225984397007465246487945908897159019026,
  127323668354275973260045134979892035758797596677795777708098,
  127323668355045375233748649903989381996309665163349735080002,
  123162209077316311094390779254159653077558421166025542969794,
  200867255566968107786709679631818212955389613716960814484706,
  200867255569270679198053872219596901387482095858503279103202,
  121413105618134997571131138734677201731002153318969435469250,
  120132292914030998637877744573853279622548779372999193599442,
  62893867332,
  91919489999145177131013280552701503656952731355449378052546,
  120132292914030998637877744573855862216291691528096531386834,
  176175991781324461896702318344739641983027297421126861615842,
  158463575373341659608170915535421747379687369819167171123602,
  91919489999145177131001549632917353207474936485698270396354,
  91919490001146027256359213782133138244177491772738080866242,
  91919490001146027256284723884597226189746608965895385501890,
  91919490001702549408809216057674228415776408532422759534786,
  176175991781324461896702318344800998649683628415272619119586,
  176175991781324461896702318344816467842520192515319672890594,
  119551266355,
  2949,
  2965,
  52285768544191069533228272631475492214423177588611288662066,
  120132292914614273104080309216315830018057877556564198515282,
  119551266355,
  2981,
  2997,
  63785418436,
  86634430868,
  3013,
  3029,
  86634430868,
  3045,
  3061,
  65970697812,
  74622479843,
  158463575360647939285183909928869231454631706190616526323730,
  158463575360647939284719442363579825732541576081142192765458,
  158463575373341659608225984397007465246487945908897159019026,
  200867255566968107786709679631818212955389613716960814484706,
  200867255569270679198053872219596901387482095858503279103202,
  127323668354275973260058720655046006540801302498683459076546,
  127323668357959270657593018086483077975183507690356874043074,
  96416282754865401170175341665841741859103030927790237823826,
  96416282762684879106730409730553082184736318546740425536338,
  52285768168189963802446030777518249092366455949482107338754,
  44619343427310625786408384659842161624777500111911392378882,
  200867255566968107783372516743599756413835079873759413272610,
  179016664013031633295451027407015647457776008424341830107170,
  127323668357959270657548364252370040042963522097684505034178,
  120048759935762509043840010966229090561009479327469717404994,
  90407824755,
  3077,
  3093,
  45622455683,
  3109,
  3125,
  52285768168189963802446030777518249092366455949482107338754,
  44619343427310625786408384659842161624777500111911392378882,
  145508261573307278465569768298690633681315209178410821408210,
  145508261573307278465550880710395425136267591192672206848082,
  119097246330007010787137701619431439215988422327512661388114,
  44619343427310625786143871168783127084802782057761922351106,
  44619343432445790027960446971624273455366232187362508537858,
  65970697827,
  10889035743360790166024401303191525307624,
  158463575360647939285183909928869231454631706190616526323730,
  158463575360647939284028025932127707052387902368414372299794,
  158463575374235363757167544289037446731900595085441077445650,
  200867255567252138004090720646449344595522077460431880920034,
  200867255567997133118858732779921979688743224852307474717666,
  127323668355247420377407241576782879848170505519095998945730,
  200867255567997133118858732780189789446008659638203579901410,
  200867255571972499978879034444261934964273400857515440743906,
  127323668355247420377199796417671905561914709782840193008962,
  127323668359945874700979846660188143345549224576355696425026,
  118063078788952095019991797742750023650574641666771015648578,
  200867255571972499978879034444274131944371387888740133322978,
  200867255572291913203908444832489361450694932360459642290402,
  90407824755,
  3141,
  3157,
  65970697796,
  3173,
  3189]

noncomputable def skel_6 : List ℕ := [
  10806280236678072538122243586070243480600,
  103177896387,
  145508261560389937337812852476902431982350929165642798989378,
  145508261572071847501986853996166821790712487594866753142850,
  121212451598675411831076253901114653949758255986458291601474,
  53531145094722782956249468843878445551253805717740417187890,
  53531145100250859846329230971358470704115871207147089952818,
  65970697827,
  10889035743360790166024401303189587418600,
  199340685914785885406554352262039832673347581899751798341650,
  188565257987571689114726739191090519545917191089811206701074,
  36819895683,
  145508261560389937332472674509955437035816663909231512698578,
  145508261565905034753285462155965855167536949281953935186130,
  120498855482533692407721300745719695047998092649457733254866,
  36536347794992823282727294058168759246787487282810115166578,
  52285768168189963802528786263784515313275008865578958559618,
  52285768168189963802446030777274875111852201036756950188034,
  52285768547862459857291558516023515034183077863296512452274,
  117976308339472606178492470816443821871315541739852305671234,
  120498855482533692407721300745725479314134881716211784835282,
  120498855483236892267271257357500517313132727272512623832274,
  117211915197461808677317839204871761222901139962118698393810,
  17887687172,
  106679740257517701391440554792730551298126124088414307352658,
  192892847487004797322802191738596219982039313532501660532770,
  17887687203,
  3205,
  3221,
  52285768174276828330714369400774732997790716551020123101570,
  52285768174276828330334629512516392952774572417211799961602,
  50094111356195771437175222011602911609867900417367554916354,
  36536347794992823282409288896118401199185925562771580125298,
  36536347794992823281885451675557666490014338256715565801330,
  17887687203,
  3237,
  3253,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  52285768168189963805363203436414955666354817919908312146690,
  52285768168189963804510460506010090761310047663847828042242,
  52285768178718497589928074968405679041695430229388035580418,
  200867255566968107782333605997008266421964612025043312967714,
  156925924496359651346349750794421183689951854801446026346530,
  52285768551865706995218541931442441947712761743529385918546,
  52285768552128946908012287905730555791928892058464545669202,
  200867255567252138004090720646479046481194805322020059395170,
  156889785325980706103345605610671019147251015520317207000162,
  2759592199388233395606702584317288981768,
  8505012304560634800679099930504727239912,
  37415975115387649792,
  18649641347,
  2441615158328037850729165376858320150920,
  120302579326410894488674941401730463380682272562860854766402,
  145508261560389937332472674509954810443903108734580313845970,
  145508261566154475992875331375424270547528801896341909232338,
  120677493915937068216519785403181686086514985417702191477074,
  36536347794992823281864837111073140618009693233268604167922,
  45039849952167140793899645258973457838566162199362921929090,
  40553146369648518919335671433308205360547336873305571957122,
  52285768547862459857291558516023515034183077863282768556850,
  119413233926486781368290363075228123638765994543155773427650,
  120677493915937068216519785403186452378096219045085426943570,
  36536347794992823281320385326027880036833460903765628210546,
  120677493916369820623406431095506204841360121738965261746258,
  87699803619,
  199340685914785885406554352262049309140611570757072238673938,
  187028775189630847185674172216618548927958479667031758077970,
  117865718170841636762577713064538150700914919171252991793474,
  64396569044,
  3269,
  3285,
  10889035743398386559719981220278326840808,
  200867255566968107783631894850526517138345794590209847560866,
  200867255568161077088349553632417319138455570425575408110242,
  197812445891435601373722233728135335485098649317034694803490,
  120677493918027617993369811976014636014108955393067873363666,
  120677493919644192174496851204365198471718323255975555891282,
  119982279315,
  3301,
  3317,
  65970697812,
  45622455683,
  3333,
  3349,
  52285768168189963802446030777518249092366455949482107338754,
  44619343427310625786408384659842161624777500111911392378882,
  145508261573307278465569768298704116691673348646628352793426,
  145508261573307278465550880710408908146623941907203171024978,
  118570744129986770775260741451151010345664744752372422482770,
  36536347794992823282493987315773613608931928527947694080114,
  44619343427310625786116192372869311759728466065806933884930,
  44619343432693940829674987264755800339067665066537689022466,
  52285768547862459857291558516023515034183077863289640504626,
  117581113808240731112440456430199619194338120254300327247954,
  118151587142814723059956059697530821308823688318390323983298,
  36536347794992823282409288896118401199185925562771580125298,
  71468255843,
  3365,
  3381,
  6654303558323146742074696306395879424456,
  68375879395,
  18649641347,
  2441615158328037850729165376858320150920,
  122750234729161888826093551584577644720162626785497180957506,
  122750234730120469328000490761188338155144581788159205862210,
  116639191195937997877764566517087542808704903549247110933314,
  145508261560389937332472674509988025742187187859222846471634,
  145508261567082448896221859135326914800708907224631685048274,
  116091635515742555548886327805859554652678160301034693577170,
  36536347794992823281582682243812174702376002020924626917874,
  45039849952167140793899645258989882148913352616633078347906,
  39458472944429927240066942345288009361855700823776208582786,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652905591812914,
  36536347794992823281278480640700954664811525233799487439090,
  116639191197815655419934825063060235289312100971050816241730,
  116091635516094109156703261898235919309924826089395524206674,
  119551266355,
  2579074930110770280610048022943599893304,
  45280804009053721396201113209228118672751192197589479981106,
  17887687203,
  3397,
  3413,
  50368093005596546188155193587271820613248596716253198522802,
  116639191197815655419916337910377831639146166142304666381378,
  116639191198258659157055290182642835479627258067207474643010,
  113545009930160903571711684336951170628686630081276790828098,
  116091635516094109156703261898237566768860443985897264397522,
  114618602373620377244236036388342621718098322858209431818322,
  192892847487004797322802191738596219982039313532501660532770,
  17887687203,
  3429,
  3445,
  65970697812,
  173986206244253245882505832886988405177271782717356807714274,
  9431811139633740855432756196505923891560,
  45622455683,
  3461,
  3477,
  52285768168189963802446030777518249092366455949482107338754,
  44619343427310625786408384659842161624777500111911392378882,
  122750234729161888826078257329379867123297465011124974705218,
  122750234730270137556230555308075851606389305886356031724098,
  113761398971820128509531288526774985981442172085037961108034,
  145508261573307278465569768298655461663395349108036418658130,
  145508261573307278465550880710360253118347188216993004126290,
  123515578200152306531621184265065917081931829227981335945042,
  44619343427310625786232470078346808143418213894113443446786,
  44619343431532569198319775026167021406658843965551741501442,
  113761398971820128509489617991725729966128996338346638927426,
  112114243693476102688069940033808833129446774949738304464450,
  122882777267988824580686246188714335507000505142340829053010,
  199340685914785885406554352262017165786479173532220494184466,
  192892847489305650234580284097593008905888685325969803706386,
  71468255859,
  3493,
  3509,
  122750234731452850565455754904634892969048347346234704396354,
  21054823043,
  2544371352054344604535732430277259174280,
  122750234731452850565308691787129409141172362225484716862914,
  122750234732324270433965178590156589800421678205545622798402,
  118022069191870062729711853011742552608462554982520869645762,
  145508261560389937332472674509981571518623376765776979341010,
  145508261567097667064124993923368639185903255571638481570770,
  115835877312494000375815369234931564907694845760824370048722,
  36536347794992823281755299584966696144639726500868691738098,
  46935367159824840512173316258981509457846417253673471678850,
  43176716814709550209340881216357564083109198065053598325122,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652905591812914,
  36536347794992823281496966712021363170694017694369210246130,
  114907612850625995388953484469621495953406793351735485367490,
  114871655325325102545347512076721211615697194369959925453394,
  71468255843,
  113291754035,
  3525,
  3541,
  90448582755,
  3557,
  3573,
  68375879380,
  24147199491,
  3589,
  3605,
  52285768168189963802446030777562616863563338637849277759490,
  52285768169339280313116568148136452484844082205342121852930,
  42271818419502618696765405883754942352045077933328231825410,
  122750234731452850565254255158674651502407747470966090911938,
  122750234732693047186003816235963194123312819081533078896706,
  113147267100306637761185618409551163458470014623924879380674,
  145508261574125719342403422404256338011560691331200752358610,
  145508261574125719342355830450146910296550834113632108806226,
  120672467480709150730095104982509733348068424323299280753874,
  42271818419502618696396814049534767816838254160706480898050,
  42271818424356471451034671317280588245297924320813478051842,
  120672467480709150730053255901408736387096334898081212399698,
  118590625604022570547311897535447738851154834849013956608082,
  36536347794992823281919552500965490845323955982276800558066,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652905591812914,
  113147267100306637761174459930354461671906729201271337338178,
  118590625604022570547311897535518267415833789943708032913362,
  110565760968908414756256384086333588998344703647909899358162,
  42271818424356471450688138885275465312316330854405304745986,
  42271818426437108720521990459637729614748100085818102644738,
  200867255566968107783507461699415732072685913960928610615330,
  185545267123553131919320178364417840908331065854629433573410,
  109646026062682716929662992679036997129199726715816474837074,
  109646026062682716929630138643771123647541632733223902511186,
  107283809524818366752705011849430175789425112069152765378642,
  200867255566968107788833704444095591032242414639544547080290,
  181437979093840510522137947429731841021351200125231595714658,
  36536347794992823281264061480206731421099567865888676591986,
  199340685914785885406554352262017165786479173532220494184466,
  192892847489305650234580284097593008905888685325969803706386,
  182849484747800550016211610216652413533485187076980350124066,
  113147267100306637761061457834027955032972449611754644167618,
  113147267100967460411767191799777673166781589495633630199874,
  108223324132734377935725146208215232450506385294494929509314,
  182849484747800550016211610216666721621752928860754120015906,
  108223324132734377935713950744044618405113849721988601065666,
  108223324132876161021173624403884196997751373639652487462978,
  106419288228857630432235893052359082291824406785438153158850,
  36536347794992823281243606335461690251224455067836825056498,
  192892847489305650234580284097661583182912157503840084557842,
  182055853723774797966792777383727746001166911434794406510610,
  106419288228857630432230814316711918309898410381095351193538,
  115696935731,
  3621,
  3637,
  110034588275,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652926207655986,
  27404365428,
  65970697843,
  100619057812,
  200867255566968107789467329111227956085902084514419061031010,
  200867255571568624688435880022407657281155939827113456042082,
  200867255566968107783631894850775563120186058853727159291042,
  200867255571987749461256641710690235552406617333963011755170,
  200867255571568624688280108094572581508201131769030660009058,
  200867255572497113427027780772742528446518062219286966381666,
  200867255571987749461256641710703516591870862196638551334434,
  200867255572337816105908863621549746702446955871639975976482,
  145508261569084118225516425557321582179338273695726424817746,
  200867255572337816105908863621555207961079663817992806912162,
  200867255572489724426586957638383016942763422952142428754082,
  145508261571422520836534641633271453247051451367330634793042,
  73653535171,
  36819895683,
  52285768542334382966779502860250165669957170128020570531506,
  63785418436,
  3653,
  3669,
  40051524782008981571231816444048275771848747956191902040178,
  63785418436,
  3685,
  3701,
  36819895683,
  63785418436,
  3717,
  3733,
  40051524782008981571231816444048275771848747956191902040178,
  63785418436,
  3749,
  3765,
  73653535171,
  199340685912129600307595118689130245817776053214120664629266,
  157523426024653522884810153168570427283630055674838504416274,
  52285768542334382967211796388746578158810546290970972913714,
  52285768542334382966974869307225614310347034398518991755698,
  52285768552128598206500554103737824369267569866088926913586,
  51493841753631252064454054713731655538775652976394998749618,
  157523426024653522884810153168598822469524521886800255385618,
  155925909421760065823048812074929874703927177736030764662802,
  51493841753631252064454054713745531395993318510826946035762,
  51493841753631252064196542264268666131839103752225120950706,
  51493841753808411710309961555552178630167262527895954784306,
  51288150434282931984902015394856920779993241624285961361842,
  145508261560389937335473691587606909010513025551794926541378,
  145508261564013005211402484052752258034153021194105549249090,
  135523030204429764850921790739038836245526346547268821998146,
  200867255566968107789467329110340600666690971251463894650210,
  52285768168189963805363203436699885411466177923543818724994,
  39280177788780568957609767625135012133732655649679829526146,
  155925909421760065823048812074938487910795373861664450412562,
  155475623807221820282228326641643053162308061929512708246546,
  51288150434282931984844655432282374420501576453051400165810,
  200867255566968107789467329110467365726241557543333472397026,
  63785418452,
  51288150434282931984774230849656575090455546807135206527410,
  51013487461808008342961482569156623943084511463478799520178,
  155475623807221820282228326641664965315852359693126133088274,
  154397086295440409662954433884539825709771667301397895839762,
  51013487461808008342940956395413150785059574002152943460146,
  32985348979,
  3781,
  3797]

noncomputable def skel_7 : List ℕ := [
  51288150434282931984720210477094113194931701458586836819890,
  51288150434360154587054709846459439176647558573512026226738,
  50779276609865111755938208920769220543402797926617343221682,
  40051524782008981571231816444048275771848747956191902040178,
  155475623807221820282228326641664965315852359693126133088274,
  154397086295440409662954433884539825709771667301397895839762,
  50779276609865111755938208920791226334672565091600925982770,
  50779276609865111755912230135603160281376546699219536863154,
  50779276610086899723006777655325711376412388643272086519858,
  39280177788780568957609767625182844596603590690741041790082,
  35595152891972403322784842295014278339843578081723272166530,
  50779276610086899722928522156046399758047201223588817035186,
  50779276610177989599392069541435031828391463562070806495282,
  50319435908391110390942388638033913932387901689677957717938,
  154397086295440409662954433884569246067123205838326045081618,
  153090809881801452643798634841354338498945382254427460599826,
  50319435908391110390942388638044234022094371629049799770162,
  50319435908391110390908538057006099521094444564646303784882,
  50319435908433734388858805379810169272087578328691462111282,
  50081427677631384159767965810022230384097359263451058274354,
  35595152891972403322784842295031673507348882220744029335170,
  34052167276954408175640796499626059930728260677139962621570,
  153090809881801452643798634841363397912778043551296058818578,
  152719396342760166331400883510260092474084804795111785365522,
  50081427677631384159767965810026005068435629869698092367922,
  50081427677631384159751753664240409413406525140797469908914,
  200867255566968107789467329110594130785792143835203050143842,
  34052167276954408175640796499633836756908815788965815272834,
  33320822129879126280881849045616362174293208314573618824578,
  152502129930267025854880764165689721662671625035580272803858,
  127341829136698767728711622874700771532207615738524770028866,
  40051524782008981571231816444083258550377082896605944112882,
  61198731460,
  3813,
  3829,
  73653535203,
  199340685912485032415718592542704273455885976194797583047058,
  36819895683,
  3845,
  3861,
  36819895683,
  3877,
  3893,
  106019996436,
  200867255566968107789467329110213835604779201718159494296418,
  73653535171,
  36819895683,
  63785418436,
  3909,
  3925,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782463168447528444207807303912593802919970,
  158562653492175037098363866189038532319796127598328022040610,
  52285768551865706995090750622058493440347805643395618046034,
  52285768552511230986141148853292131484884247308030049255506,
  158562653492175037098279478201803508600895204503152201039906,
  157474638715184177407294978484382658324214987094008321277986,
  200867255566968107786969601590749586414363753401029411139298,
  154948398373865621291167421969537691793811704452511239766034,
  154948398373865621290718583522028619957658507496200646319762,
  154948398386548383672665483502270334004662554237853273579154,
  157092307641991898263626012171284175634061153379211710300194,
  52285768552578650799383604276222189555601937648038520553554,
  200867255566968107786898605591798023405806869889202729359842,
  157092307641991898263582939198881670322170712503942543048738,
  52285768542334382967211796388788344616798160558801303896114,
  52285768542334382966825402389564105757304431941263565666226,
  52285768552663259661389433022897717744605522991147055099954,
  51797657498564899358667887690450829008285571922685625106482,
  145508261560389937335473691587653302195280580491016759665986,
  145508261567279159852566247910512578726603076546056258053442,
  142526104002154372621897360755846342470340373433179844109634,
  200867255566968107786898605592178318586819812006287516893282,
  200867255570805820422475541236821195545457947630625863237730,
  154948398386548383672499822196031071335352708481555725936914,
  154948398386649750272447025269476852273749737618700078619538,
  157092307641991898263582939199084690956488303671397089727394,
  157092307642598774061412995645171211165083401446416042349474,
  156290546645116103345221593918144746362482582638645398560674,
  51797657498564899358667887690459641761395631211824310911026,
  51797657498564899358200108677001476642034116549596091039410,
  51797657499243844979539514942103928381789549149183360941746,
  49855066563201105335066736016645845353252388735197688889394,
  142526104002154372621897360755928907442826008452077271648834,
  142526104002677802820578953641790530121784484418511648328258,
  127806257601142931369091911999161602139843957807187162303042,
  200867255570805820422348213015413317613027285990645601080290,
  200867255571429084610974468550821343852523845484125254259682,
  8472527510579097291432827383461141461928,
  2702648573861603477562549035576633869112,
  154948398386649750272447025269597824453262197414741130870802,
  154948398386649750271814429103788100647395544519534957723794,
  17,
  36819895683,
  63785418436,
  3941,
  3957,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782331208494498657172610395195594168598562,
  156897435830779592311121179269240231772794202068102842155042,
  52285768551865706995099525918126766155640600206193257873490,
  52285768552486389219126907045704309786067854382833627824210,
  200867255566968107786700463984113448942633986746534588901986,
  200867255567273052096598038654161907452369658055737161083490,
  52285768168189963803438994727284469597059326384903544635394,
  52285768179429078951511136471834820875853279947531971723266,
  154948398373865621291167421969537691793811704452511239766034,
  154948398373865621290372518650270885204783100739396492636946,
  154948398386883319522691295308838037317386947750366723224338,
  200867255567273052096598038654194199062853834691363753046498,
  156897435830779592311121179269387961018044628343873971276578,
  156897435831088525405479283309370121789797346935789039124514,
  155602047020047028680702934436685017443320026372316508834594,
  52285768552486389219126907045720401584864462585205116161362,
  200867255567273052096598038654542202633382600172824449515618,
  200867255571816212219370399222963970457538175649686390571106,
  8435203871116329990325432961980679242920,
  155602047020047028680587875501288228492351064505010584938786,
  155602047020538564370908987076284876116360778685325640853794,
  154217389408880581728355396838909973321514310063713502034722,
  145508261560389937335927619804621707022286187261684769767874,
  145508261570645532039523560175107299706914022594681127696834,
  133030863775742127224609502259343336624482043907697341252034,
  52285768552486389218842286445923919735948090498582747021394,
  52285768553200526592120834113107044568560405496817392812114,
  51873323343999162081647290984695750822069303884184739970386,
  200867255571816212219185354687186014807592335297236868178530,
  200867255573011716622092056589894603533113484086869484544610,
  8360141431607567457871084527621825340712,
  38428801589710678480,
  100772714691,
  199340685913967444486164555190944181098397453089922797797394,
  158190519726609286109565045772686628297796344653278194171922,
  52285768542334382967211796388951851595438725544470787391538,
  52285768554007179966705332741773551491177726021778387501106,
  158190519726609286109565045772738559082943812442914522398738,
  156860572692147960602979339702419234654216471488580216708370,
  52285768554007179966705332741781299078826724591623125073970,
  52285768554048548589503037467670944332525633073744346873906,
  200867255566968107789467329110612525933289661553076442504290,
  36819895683,
  52285768554060034562183854885591918310234935734934813230386,
  63785418436,
  3973,
  3989,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782328023973649197427488690743983504097314,
  156859692515919482447313714550697438033499090686827441422370,
  156859692515919482447313714550922559229619984379745857725474,
  156859692516649683979460223295789171358979812669872746030114,
  153723500629519126661324542787800128848742020526933475852322,
  52285768554061513554574404311059484690800708401981210755122,
  52285768551865706995162445147196806212431452656694554787922,
  52285768552302287159449075350634334653136848335575546069074,
  200867255566968107786700463984512139271144446581429924063842,
  200867255572289751600321583278024903814206928081471146617442,
  8333367667230072280409986146517660459944,
  73786976298733118672,
  6902229891926494061810893932670965094600,
  65970697827,
  10889035743360790166024401303189587418600,
  36819895683,
  4005,
  4021,
  18649641347,
  4037,
  4053,
  55017294195,
  82421659508,
  100619057812,
  200867255566968107789467329111227956085902084514419061031010,
  200867255571568624688435880022407657281155939827113456042082,
  200867255566968107783631894850775563120186058853727159291042,
  200867255571987749461256641710690235552406617333963011755170,
  200867255571568624688280108094572581508201131769030660009058,
  200867255572497113427027780772742528446518062219286966381666,
  200867255571987749461256641710703516591870862196638551334434,
  200867255572337816105908863621549746702446955871639975976482,
  200867255572337816105908863621554411649675760304837771534114,
  200867255572500165356729594694504298385452841371536047862178,
  73653535171,
  36819895683,
  4069,
  4085,
  36819895683,
  4101,
  4117,
  73653535171,
  199340685912129600307595118689130245817776053214120664629266,
  157523426024653522884810153168570427283630055674838504416274,
  52285768542334382967211796388746578158810546290970972913714,
  52285768542334382966974869307225614310347034398518991755698,
  52285768552128598206500554103737824369267569866088926913586,
  51493841753631252064454054713731655538775652976394998749618,
  157523426024653522884810153168589606521049244732124135686162,
  156424950543847460706864998904163850117790707907177259511826,
  51493841753631252064454054713745531395993318510826946035762,
  51493841753631252064196542264268666131839103752225120950706,
  51493841753808411710309961555552178630167262527895954784306,
  51288150434282931984902015394856920779993241624285961361842,
  145508261560389937335473691587606909010513025551794926541378,
  145508261564013005211402484052752258034153021194105549249090,
  135523030204429764850921790739038836245526346547268821998146,
  200867255566968107789467329110340600666690971251463894650210,
  52285768168189963805363203436699885411466177923543818724994,
  39280177788780568957609767625135012133732655649679829526146,
  156424950543847460706864998904187450049837867785143965450258,
  155182403832773352502588115842831950279423009562331216609298,
  51288150434282931984844655432282374420501576453051400165810,
  51288150434344035460458770783248579085790628100298967613490,
  200867255566968107789467329110467365726241557543333472397026,
  63785418452,
  4133,
  4149,
  73653535203,
  4165,
  4181,
  100619057812,
  200867255566968107789467329111227956085902084514419061031010,
  200867255571568624688435880022407657281155939827113456042082,
  73653535171,
  36819895683,
  4197,
  4213,
  36819895683,
  4229,
  4245,
  73653535171,
  199340685912129600307595118689139333509138745421525090828306,
  156992585807165370385538604168594613284778078235590118649874,
  52285768542334382967211796388746578158810546290970972913714,
  52285768542334382966974869307225614310347034398518991755698,
  52285768552128598206500554103737824369267569866088926913586,
  51493841753631252064454054713731655538775652976394998749618,
  156992585807165370385538604168604704830834575085472661372946,
  156424950543847460706864998904163850117790707907177259511826,
  51493841753631252064454054713753803163961538266249008513074,
  51493841753631252064196542264276937899805995465826109069746,
  51493841753913630023535780374191835135277917851677056041010,
  51153899933906339204339713588427711576785655827187902290354,
  145508261560389937335473691587606927597747511597361894505026,
  145508261564014052693084670503838078950467075443668332296770,
  135524976690771475122346557585732262016217299354029642201666,
  200867255566968107789467329110467365726241557543333472397026,
  52285768168189963805363203436699885411466177923543818724994,
  39280177788780568957609767625135012133732655649679829526146,
  156424950543847460706864998904184696482804596789994986668050,
  155321479860901237278395444666331331735329630818073420234770,
  51153899933906339204246801685309042801398056412325653092786,
  155321479860901237278395444666342546175133188574924421201938,
  154764460384260270543452950378311566778891422542746016022546,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  51153899933906339204192152781155373344259443362407173102258,
  51153899933976487374229990935010403675786432662003662192690,
  50930239954576587439273334331364481580286524853550208293554,
  154764460384260270543452950378319217968871808591427906043922,
  154398467075419307505442659343451832092957643241899656478738,
  50930239954576587439273334331370335421056323582915638198322,
  50930239954576587439248970979259971412633055600959190506162,
  63796323908,
  4261,
  4277,
  73653535203,
  4293,
  4309,
  82421659508,
  100619057812,
  200867255566968107789467329111227956085902084514419061031010,
  200867255571568624688435880022407657281155939827113456042082,
  200867255566968107783631894850781602854551272505213753589794,
  200867255572143711987721999849403018144732984367490895544354,
  200867255571568624688280108094572581508201131769030660009058,
  200867255572497113427027780772742528446518062219286966381666,
  200867255572143711987721999849412375117240006008432143460386,
  200867255572396080243675319179038866975486270495866806691874,
  145508261571422520836534641633271453247051451367330634793042,
  52285768168189963802446030777193491949339510448136233418754,
  200867255572396080243675319179044041267719184283258088684322,
  200867255572541715826424181969911443478954061174535197653794,
  200867255572497113427018143058476703660372692660209760797794,
  73653535171,
  63785418436,
  4325,
  4341,
  63785418436,
  4357,
  4373,
  73653535171,
  73653535203,
  4389,
  4405,
  73653535203,
  4421,
  4437,
  100619057812,
  73653535171]

noncomputable def skel_8 : List ℕ := [
  73653535203,
  4453,
  4469,
  73653535203,
  4485,
  4501,
  73653535171,
  52285768542334382967211796388582369840249118642055705264178,
  52285768548867874798820847749358452775049866348401908514866,
  73653535203,
  4517,
  4533,
  73653535203,
  4549,
  4565,
  65970697844,
  100619057812,
  200867255566968107789467329111227956085902084514419061031010,
  200867255571568624688435880022407657281155939827113456042082,
  200867255566968107783631894850775563120186058853727159291042,
  200867255571987749461256641710690235552406617333963011755170,
  200867255571568624688280108094572581508201131769030660009058,
  200867255572497113427027780772742528446518062219286966381666,
  200867255571987749461256641710703516591870862196638551334434,
  200867255572337816105908863621549746702446955871639975976482,
  145508261569084118225516425557321582179338273695726424817746,
  52285768168189963802446030777193491949339510448136233418754,
  200867255572337816105908863621555207961079663817992806912162,
  200867255572489724426586957638383016942763422952142428754082,
  145508261571422520836534641633271453247051451367330634793042,
  73653535171,
  63785418436,
  45484940788,
  79996342996,
  4581,
  4597,
  53531145094722782956249468843814230407833981793060889034802,
  53531145094722782955817175315585121339666535268155251910322,
  51674078709021818442317433370570204259989927098949443151538,
  79996342996,
  4613,
  4629,
  52285768168189963802446030777704616381360520253295465021186,
  52285768169207557869115296445204215327413965747713078617730,
  35802917907958653183477462308501478122350167397406075152002,
  53531145094722782953864948120871327354993997468696048901810,
  31193041491903018057768356741291127427723797593511953835570,
  31111918564598006116084076656714031918764284842963644710914,
  145508261572563666435566511799981145855534727233506604594626,
  108573143929307016670985017949087325760258045127371289274050,
  145508261571422520836319996877929494736295746779167454134354,
  120647793027706986280621802018667919413709969937890357018706,
  200867255572489724426586957638395358856899079481442744345250,
  191158817002487457286123652471014909000562324375638652166818,
  31193041491903018057715356746332210842377566962687384083506,
  31193041494075656398523601918263030900867791752720100856114,
  107265043000408041949920580116986212507815167228649696136002,
  10362740234212457663575052250731977435560,
  1690978167715365587757858911638980371512,
  31111918564598006116084076656732346646721782532278268879234,
  31111918564598006116072557505586867924429815206728804859906,
  31111918565698719285042614495906932853718485558799555712770,
  29005658340568085927643949406422143483257612942523544789378,
  191158817002850184307690190919398023444325453008462773046690,
  191158817003554527211100001123249435118913019607274835935266,
  186538917259527277854760322156383117120762106288699051953570,
  31193041494075656398509155660477516768144830354646211313586,
  31193041494308000458188342023368212453800269939467999962546,
  200867255572497113426989733142543905503518950472979950565218,
  200867255572754983477141787619947981510710568232273119246178,
  10112294967293661689388214985960403370152,
  1654449081536363442048540805533309051960,
  29005658340568085927643949406430477326731921977610898153730,
  29005658340568085927612228153882172592699782591400044920834,
  29005658341069889847969117070311921039045631809893770968962,
  28036586506867673149257492804352682033361082818443792523522,
  186538917259527277854701106586593549092866856369874628061346,
  186538917260140445032489583655333258449536524899602369871906,
  183428130340287257136306007468795399220478611662631872047266,
  30519198790085123077938767878150036017455892737497362227122,
  30519198790384191707706388285442303068483548785568835139762,
  29514806039363695271512124719696781991673267206614569271602,
  120647793027706986280245182335738185934616087940069878399058,
  120647793030501665056286913675132140460058769632522645012562,
  112545945187990662693034599257292092580139349672842523312210,
  200867255572754983476974356947283329882732657581729407663586,
  200867255574105031564989303443681404579455986274235527036386,
  9943658870494685694647679464071207227304,
  1600000841418320255615029795525302230584,
  28036586506867673149257492804356361257422085456247561153666,
  28036586506867673149112561763607208491491310128629001748482,
  28036586508717320258415178392832158936917882159422137958402,
  27572370936237241626522923233623309457734068148544429096962,
  147054917732603055517459755612084230083296705436857126617106,
  183428130340287257136252207931123830696086264602764138688546,
  183428130340965025391491103490612729990644725543522650816546,
  180462087737189946444992817298832212616590031896902286094370,
  33,
  52285768168189963802446030777457852990696704429387280636546,
  47210564036385900781959201614839509851745327881246932818562,
  63785418436,
  145508261571422520836534641633372104427417407510546440886738,
  45484940788,
  79996342996,
  4645,
  4661,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652926207655986,
  79996342996,
  4677,
  4693,
  47210564036385900781959201615036827153913766605701389903490,
  47210564037640712971373964528867370362824266861547599987074,
  35802917908195871306222959554782976296699867042382252238466,
  53531145094722782953871610872143717325008320557118819684786,
  53531145095365808782342201048904146812769552673959711511730,
  31201565437775481657953507384447494717246051314317332599218,
  35802917908195871306222959554837488816135710720168186245762,
  35802917908195871306207862160707324262390611768083566559234,
  30562309205487865746495081889357215422459486848016047829634,
  31201565437775481657932401701696826023693760832127775117746,
  145508261572563666437272735190607803143331851559538794899266,
  110319262277240088376064062505740350717408112268485004044098,
  145508261571422520836418690586141828475127905021012536721490,
  125805215956837365310840511973662859272099948416891541782610,
  200867255572489724426586957638398413167838637421569151930402,
  189939192623397404146982556150132529664730477625925870620706,
  31201565437775481657846581249001134802039808322212985795762,
  31201565439675089971606639571324460189364419651854792619186,
  110319262277240088375780401152364868772114202785730550342978,
  105586591289690395555894177328125405793282304670969077212482,
  125805215956837365310571358506182411744730080445943280304210,
  114293535043129598965513236551252576139001435967656575369298,
  10296624264146285512192430130949496201512,
  1604765676344502895430219125016221417912,
  30562309205487865746495081889369680807701260741265765798530,
  30562309206697150180576471150214559028133972515426570598786,
  29142474349677843977620712708087169503813210267584560468610,
  189939192623854465062971287499158537621202731530657061223586,
  189939192624740469096313897739158802760539909835389369581602,
  184517482496167220337911405106348152811430952639760535469218,
  29045731827295030700644799612611965804158450997866216997042,
  114293535043129598965263151053677147233095793008893205938258,
  114293535044682853577778113916266938237000857361925340659794,
  200867255572497113426985773255598912560514555071506947035618,
  200867255572782663885110217176056309868204549848122434310626,
  10002712769195026893463081342148773845928,
  29142474349677843977620712708099412656971076622435417602690,
  29142474349677843977541852488777768164333976588613584945154,
  29142474350671361035946295975826583407454703392026364215298,
  27642815968897180088120829487051487611359887494023246512130,
  184517482496167220337831864544040421461713109094756802010274,
  184517482497029130506682324807982176776430672929401260212258,
  180564632678222758861323895906650014993711486030614300105890,
  33,
  73653535171,
  73653535203,
  199340685912129600307595118688887915662149651533944181489682,
  199340685912485032415718592542725727955452855632234154662290,
  186117166323743960977648020342704107700895245363111817904146,
  36819895683,
  63785418436,
  4709,
  4725,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782352445221897775059606042862506119004194,
  157151987979508213993733960983626148989757739899001753305122,
  52285768551865706995090750622058493440347805643395618046034,
  52285768552511230986141148853292131484884247308030049255506,
  156978295548503321567533907110203973114490144543061615575074,
  52285768552552081857067418162155832529436978097754172555346,
  63785418436,
  4741,
  4757,
  36819895683,
  63785418436,
  4773,
  4789,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782393932961730478164240577675841597603874,
  157663849908406851898467945483751691807511126797318002573346,
  52285768551865706995090750622058493440347805643395618046034,
  52285768552511230986141148853292131484884247308030049255506,
  157663849908406851898467945484034257900144871282387102682530,
  157663849908406851898427050467198607109820374318602294132770,
  157663849909664152406733311146594487807260278089457450569122,
  152123953545390005104352872202181213769571268462507454365730,
  33,
  73653535203,
  199340685912485032415718592542704273455885976194797583047058,
  36819895683,
  63785418436,
  4805,
  4821,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782406342186139003536543159096980925317154,
  157820776553844912941469496499396447619331979827963976744994,
  52285768551865706995096475960923821837526543614222759100498,
  52285768552495046002538325763011873717966861974162569691218,
  157820776553844912941418721099405269152731572389908773339170,
  157189825578761951348750421901685461187118019668606304911394,
  156967082440261194934459636179238277332289342588039179796514,
  52285768552549471101863768646429161608347796495546837893202,
  63785418436,
  4837,
  4853,
  36819895683,
  63785418436,
  4869,
  4885,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107783631894850557811880596616699181527532962,
  200867255566968107782393932962046686071935563974712307482658,
  200867255568456532996157050190280826336991963470016544768034,
  151268692515209983496607650967509443679052077511440421422498,
  33,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652926207655986,
  113291754004,
  73653535171,
  73653535203,
  36819895683,
  52285768542334382966779502860250165669957170128020570531506,
  63785418436,
  4901,
  4917,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782406342186139003536543159096980925317154,
  157820776553844912941469496499396447619331979827963976744994,
  52285768551865706995090750622058493440347805643395618046034,
  52285768552511230986141148853292131484884247308030049255506,
  157820776553844912941420746855770457872444412512871525646370,
  157214438669376175591561799186171031520513564565288014315554,
  157000410102686417293308338321867496347692932545628218589218,
  52285768552557230759395843749174251204952989532832548257874,
  63785418436,
  4933,
  4949,
  36819895683,
  52285768542334382966779502860250165669957170128020570531506,
  63785418436,
  4965,
  4981,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782463168447528444207807303912593802919970,
  158562653492175037098363866189038532319796127598328022040610,
  52285768551865706995090750622058493440347805643395618046034,
  52285768552511230986141148853292131484884247308030049255506,
  158562653492175037098363866189284533759186296537265955930146,
  158562653492175037098279478202049510040007397326299225653282,
  158562653493204886164889766866927479359798718433491186352162,
  153706207861837560584977532900428402401369400944329494626338,
  145508261564407312962924867517308981130887374228698879439682,
  200867255566968107786983585450666322458022855719330916081762,
  200867255573276511881663137179457003508065049579379254370402,
  8332430224415640227420998219108244758312,
  73786976298964990624,
  73653535203,
  36819895683,
  63785418436,
  4997,
  5013,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782406342186139003536543159096980925317154,
  157820776553844912941469496499396447619331979827963976744994,
  52285768551865706995114304949414586990940355855638901817426,
  52285768552444096073653387579604824748223281171014835241042,
  157820776553844912941412328063615788542562046405105208524834,
  157112449706797199808198388276829235565598095150841073762338,
  156862298244726699362118564695539052919374031285891872325666,
  52285768552525074130190548099083210009283616326179566387282,
  63785418436,
  5029,
  5045,
  36819895683,
  63785418436,
  5061,
  5077,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107783631894850557811880596616699181527532962,
  200867255566968107782463168447844652115502290211464512798754,
  200867255568456532996226285676078792380556048360430704263202,
  151942529981410992682932528108830102884842725323657502590370,
  33,
  10806280236767845017748317479502065393048,
  65970697795,
  141984884089145883682705995306865381908802953428970818764914,
  73653535203,
  36819895683,
  52285768542334382966163286606177074123909196561260552878002,
  48576789049089708900147835600126354901943815355490389424050,
  48576789049089708900147835600137333700554546385005158858802]

noncomputable def skel_9 : List ℕ := [
  48576789051301022308316632505251362078455220583757659504690,
  137835457670081318530548725926259330014863220073672321532018,
  63785418436,
  5093,
  5109,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782337954383368012510890295242785355202594,
  156977755845178688011689782014939185096781408816749948698658,
  52285768551865706995114304949414586990940355855638901817426,
  52285768552444096073653387579604824748223281171014835241042,
  52285768552513954290447501869478891791823927431015123910738,
  63785418436,
  5125,
  5141,
  36819895683,
  52285768542334382966163286606177074123909196561260552878002,
  48576789049089708900147835600126354901943815355490389424050,
  48576789049089708900147835600137333700554546385005158858802,
  48576789051301022308316632505251362078455220583757659504690,
  137835457670081318530548725926259330014863220073672321532018,
  63785418436,
  5157,
  5173,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782337954383368012510890295242785355202594,
  156977755845178688011689782014939185096781408816749948698658,
  156977755845178688011689782015214340207329225592080680615970,
  156977755846287301263202561444662417488116728898743384932386,
  152308567625985813828838193907693026563586432522848015745058,
  33,
  65970697827,
  10889035743360790166024401303189587418600,
  36819895683,
  63785418436,
  5189,
  5205,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782333605997008266421964612025043312967714,
  156925924496359651346349750794421183689951854801446026346530,
  52285768551865706995218541931442441947712761743529385918546,
  52285768552128946908012287905730555791928892058464545669202,
  52285768552128946907923568579501057853338036176357362237522,
  52285768552399067123284776841589815346384675526013089742930,
  52285768552399067123251876461017997520667800210002696732754,
  52285768552493780870810185072667129144952873623499466342482,
  63785418436,
  5221,
  5237,
  25921398915,
  2699693324773568167028922214711891730824,
  145508261560389937336301599285586790621242687287693167453890,
  51937353670269983722010661930309366002077748940912009307842,
  51937353670983390136097956197262879013832298928864723753794,
  145508261560389937332472674509651107376841024305743950718674,
  145508261562778792853246274099411550255023468531400255416018,
  200867255566968107788005578760960140878319637699588016348130,
  156582318680055558860562496789103836204831936653876318660322,
  141984884089145883682705995306865381908802953428970818764914,
  7687742110645824945370271996680078508504,
  49800551839600054413499743010995262339797589329350079003906,
  42739461527857275448024629258541936885948449833326328397058,
  200867255566968107783631894850447646909960282598805822742050,
  200867255567576654699999123219225712628131487209148798705186,
  51937353670983390135865799477633465227026048920436190111426,
  66031603284,
  5253,
  5269,
  142676033578848351911276183875731282262982987025667585998930,
  31168680772,
  5285,
  5301,
  68375879412,
  113291754004,
  73653535171,
  73653535203,
  165576083965771005906888352117157812150132872911253657354258,
  165576083965771005906801913618876678454658626984899744733586,
  165576083978305829195823057272048913614653251364090487085458,
  200867255566968107786632911928171381185889254266047275676514,
  200867255567342994376680525036731920731287710044610897326946,
  36819895683,
  63785418436,
  93222493392199973535862078002222618666012370748896663563970,
  93222493393050346292226878143817755171488143841370336915138,
  165576083978305829195782476794821396254715789574239950083474,
  63785418452,
  34187939828,
  165576083978305829195782476794917384671729095834836972601362,
  165576083978305829195671164669523873497292961292846586501522,
  158582597260443847632291627622835989606157739401263676653586,
  158582597260443847632019329905230350384369107791269164849554,
  158582597260628098827993596002912624594206914624946114763154,
  157912292840177186465099643280734018436004958753762886811666,
  200867255567342994376680525036957026154421570284620283251426,
  200867255569289275101211100341906953168254352046250932439778,
  157912292840177186465099643280753143061619356456914627067922,
  157912292840177186465048501610868137051608654061072121698706,
  157912292840228770919841995724402525183250023553574461505554,
  157448667667642121578139801471348178435344336411537075863570,
  93222493393050346292226878144105527332918461918459500219714,
  93222493397449219243324313638517736037179560207121484926274,
  200867255569289275101211100341927788374319484716980486833506,
  200867255569579988617410433760443684433896573036698062062946,
  52285768168189963802528786264214902078254709826083516133378,
  33011747972741102441906121031247853074423205920102653440002,
  157448667667642121578102971242079990675023969799753619315090,
  53531145094722782953950386635511772212093058364015879387826,
  33066022110472813279993740396942543661717452480938195548850,
  200867255569579988617410433760471711823004582108567046208482,
  200867255570011085934420518973985301755475288381693403085794,
  93222493397449219243324313638740602709115905712539389919298,
  93222493399128897128818890330960746286404211637079576150082,
  49965729866058197572961480140835880351305058722563143762034,
  49965729866058197572247345118715386587636002867269059734898,
  49965729876531445632510653872336941656825654781069139902578,
  157448667667642121578102971242222444070894260126788700078098,
  157448667667642121577433236524094942593557926643484736565394,
  17,
  53531145094722782955817175315561035983759033495587081578162,
  51932679287437925317875742638296414308396347366997039146674,
  45897731284,
  5317,
  5333,
  52285768168189963802446030777193491949339510448136233418754,
  34187939828,
  165576083978305829195782476794910366404000268879647112953874,
  165576083978305829195671164669516855229562916015001476635026,
  158997170977245794672480795906571675755758554251310271561746,
  158997170977245794672238968584749264862182458029924624734610,
  158997170977407626388968979070073824005372594550077107313042,
  158426643016513006598061878307576227930857956056813973536786,
  200867255567342994376680525036948491367169865421824187841378,
  200867255569176915540565310647647560033138742743785811884898,
  158426643016513006598061878307597531003019642009805459030034,
  158426643016513006598019721430789593826405363801420927179154,
  157758190236792500798592569357887688566677127432291013885970,
  93222493393050346292226878144105527332918461918459500219714,
  93222493397449219243324313638517736037179560207121484926274,
  52285768168189963802446030777705261876831901997302739447810,
  52285768170315876811770055422659642484909176716649534849026,
  31042724296827482899201532729091046434555772761915028221954,
  157758190236792500798541009850082437728603528425445428664722,
  157758190236865020165001910517851189162397246069816681929106,
  53531145094722782953863946555202689431788519369802763221426,
  31010550119520607677166314381738641901725329585778199902642,
  200867255569176915540565310647684519518718943191746499471074,
  200867255569691989144769755704845578213622040702435144918754,
  31042724296827482899157978830333224136082489881014659186690,
  157758190236865020165001910517941324477679440562899294093330,
  153714598610863942630080264467679644821113719675204296245266,
  31010550119520607677149236978218149664610104055192933317810,
  93222493397449219243324313638740602709115905712539389919298,
  93222493399128897128818890330960746286404211637079576150082,
  145508261572563666432008662899044085864024549299515985756242,
  114385560728039786705236716362357686206081038043941695389778,
  49965729866058197572961480140837456341949225230827861835890,
  49965729866058197572242468466857884579772648911461505097586,
  49965729876553152794587968829300325271983701576048984457330,
  36821398268913027248,
  53531145094722782955817175315561035983759033495587081578162,
  51932679287437925317875742638296414308396347366997039146674,
  17887687172,
  5349,
  5365,
  52285768168189963802528786264167492722892357215189715719810,
  37151924045186437067663475428432651803355631437515152496258,
  53531145094722782953958738992633784780928651113937320056242,
  53531145095900007976122378120466785887363127781948208301490,
  33253853647327072420968762101347448973665668718833801926066,
  37151924045186437067663475428474123720255522319176983239298,
  33581266491992837426138453527069772566112947532095667952258,
  33253853647327072420955478238589585330379856586340282176946,
  145508261572563666435566511799972907706139528344713629052354,
  120579346113446555250847266671908977540324027729765834110018,
  132632670839644104604810035504613347714726548827309019758674,
  99931459555131518437270513942093757699982407615372263469170,
  33581266491992837426138453527077401279991133920369030212994,
  32846481461127828729093435115401816359818350985164002700674,
  122589307913367647719988313603423754578785884112441332203602,
  55944526036,
  4432381994425228916230483331464522891352,
  192892847487004797322802191738596219982039313532501660532770,
  49009943540,
  17887687203,
  5381,
  5397,
  192892847487004797322691972824939140830782457149094277152802,
  186428454667554554309305081559303242597619118666671678554146,
  33253853647327072420955478238616763576603481418757625086002,
  30453566561921105008739085569999522399254234905265020338226,
  32846481461127828729093435115430398232670495920730250841218,
  29824853904648523412676585201662063656823643573245527100546,
  17452777939,
  5413,
  5429,
  32846481461127828729010679628892176158395543156318571331586,
  32846481462145422795679945296391775104529783875728088393346,
  30860289232071836660973365509323343338119381656079186264066,
  112545945186337129516616002522871284503871183648638048927810,
  122589307922873259389923304035336300272741443154038499573842,
  30860289232071836660973365509326809186773222311898429823874,
  33253853647327072420851823422564583987499651514703440078002,
  30787389062880878238665755365687404629630620818653890307250,
  49009943540,
  17887687203,
  5445,
  5461,
  30787389062880878238665755365714582875854245651072541524018,
  27590391411821181803265433895889858072596913260236434833458,
  30860289232071836660973365509355785341929038232869698207362,
  30860289232071836660963445869596469797444675815381456125954,
  30860289233990900458438931661885358873356483776336946462338,
  27535746872873938663139248515665502490445829394306279961986,
  27590391411821181803196958726639499317496275659944283184818,
  27590391413658885382536901367247964393181552950095710625458,
  25444695057243667621749082461631281073977901403559155466290,
  27535746872873938663139248515697437278918560399496067568642,
  27535746872873938663065462701728506388572368579109679267842,
  22266373573076745993655551552010638046603696715086482789378,
  25444695057243667621749082461648747025034417275691077730354,
  25444695057243667621676039937144561157454251850222819971762,
  22858860818298782218153874335352532020750746578870157180978,
  112545945186337129516616002523049437222080748516608472164930,
  99052723593046942848187126012841952618352080310539585497666,
  122589307922873259389594652930579924716238772102394149863506,
  107344465065533044110241994666437057123951481383077707513938,
  14848071386716429136,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782339044968532400861209029184126267162658,
  156990787856514544996009697982055767293371924035369751805986,
  52285768551865706995075118238810213366492486556252710633554,
  52285768552554990405610618355902713257649683711920596582482,
  165576083978305829195781711103435243998679779929583016386066,
  63785418436,
  34187939828,
  165576083978305829195781711103540041277288058368725331476498,
  165576083978305829195671164669532682358889415702676309121426,
  158078220090650439734096069029612052000536763029041881022482,
  158078220090650439733785514306493451339569237561800104974738,
  158078220090864874073706989319115204354538129176182446987666,
  157273646649783402359823136494773532307279352914679508762642,
  200867255567342994376680525036976908965420354012477200840674,
  200867255569566170910172080915999767879203082114224261740514,
  157273646649783402359823136494791296173826662690518466560018,
  157273646649783402359759187710327365154591096558887150131602,
  157273646649851257516650587105090039728245699848223649169426,
  157017292247455557956463653407744406648160671867843813310482,
  156990787856514544996009697982136892950245265638824442110754,
  156990787856606876919446060405122212583870140804273178452770,
  156591218266374161888031871518756533379645607270553453854754,
  93222493392199973535862078002510390827442688825985826868546,
  93222493397449219243324313638517736037179560207121484926274,
  200867255569566170910172080916008309766532793971531936327394,
  8488826951827733583930023110762570027560,
  157017292247455557956463653407749340463604061548157236936722,
  157017292247455557956442462832973275685985211634720150493586,
  156591218266374161887997924383324811843895310371357527024674,
  156591218266418072926416690497892962139413150020489423791138,
  52285768552554990405573951126219305243701742164041728524370,
  52285768552655190833349385725243227827673083094730266378322,
  52285768552728596480207356121761362013021266015926517497938,
  52285768552728596480172570207263150313414137687776709050450,
  118898431411,
  2551333613669351699255714205393551633080,
  157017292247455557956179663661879965793838501887233291078546,
  157017292247517968812981042870627842990623406066037718766866,
  153683960859850596716125769897744220027213218448102250662802,
  93222493397449219243324313638740602709115905712539389919298,
  93222493399128897128818890330960746286404211637079576150082,
  49965729866058197572961480140918679727923233978682695483506,
  49965729876860051033778004555741862703934033798147935830130,
  153683960859850596716125769897836649100076959117222730530834,
  153683960859850596715732932430611450150536611312867676363154,
  17,
  52285768168189963805363203436319590230453235806500262877570,
  93222493397449219243324313638740602709115905712539389919298,
  93222493399128897128818890330960746286404211637079576150082,
  156591218266418072926416690498045823002949944297103901061538,
  153279966637502814981194024822881987233716442755706833596834,
  8309323641386650652469682804166851631784,
  37818058682684198496,
  118898431411,
  2551333613669351699255714205393551633080,
  45897731268,
  5477,
  5493,
  18313747892,
  5509,
  5525,
  34187939828,
  165576083978305829195781711103540041277288058368725331476498,
  165576083978305829195671164669532682358889415702676309121426,
  158078220090650439734096069029612052000536763029041881022482,
  158078220090650439733785514306493451339569237561800104974738,
  158078220090864874073706989319115204354538129176182446987666,
  157273646649783402359823136494773532307279352914679508762642]

noncomputable def skel_10 : List ℕ := [
  200867255567342994376680525036976908965420354012477200840674,
  200867255569566170910172080915999767879203082114224261740514,
  157273646649783402359823136494791296173826662690518466560018,
  157273646649783402359759187710327365154591096558887150131602,
  157273646649851257516650587105090039728245699848223649169426,
  157026641368201445854606392268953984755065060927690642554898,
  156990787856514544996009697982136892950245265638824442110754,
  156990787856606876919446060405122212583870140804273178452770,
  156591218266374161888031871518756533379645607270553453854754,
  145508261572563666435566511800186368319054786092992106496066,
  200867255569566170910172080916008309766532793971531936327394,
  8488826951827733583930023110762570027560,
  157026641368201445854606392268958736936487575759678479532050,
  157026641368201445854585981806362052611242406917393981479314,
  156591218266374161887997924383324795039354181079725033176482,
  156591218266418026147119145142640496097837987868817364663714,
  52285768552554990405573951126219305243701742164041728524370,
  52285768552655190833349385725243227827673083094730266378322,
  52285768552728558542806832840173947408313032184114844794962,
  52285768552728558542772065220409198202512626134339905650770,
  118898431411,
  2551333613669351699255714205393551633080,
  157026641368201445854410417187703205337158964997017511676050,
  157026641368263035503692317692605944810440871193324148479250,
  154488923411127170202171101231904278170299783464971855218834,
  145508261572563666435566511800420524556581727666061294174274,
  130171030298440036580892424696609250293766132674701736017986,
  49965729866058197572961480140918724318868752523159683465330,
  49965729876860371737658662331089936840765570916620565479538,
  154488923411127170202171101231997001071164861998446432747538,
  154488923411127170201690828365776239342897282755731050305938,
  17,
  52285768168189963805363203436319590230453235806500262877570,
  145508261572563666435566511800420524556581727666061294174274,
  130171030298440036580892424696609250293766132674701736017986,
  156591218266418026147119145142741051602837827124300154696098,
  154528120838058987614489926426898881438703812878478975246754,
  8376986216159638941317618171840783268264,
  154528120838489420569456564946727384212234953679977310182050,
  154528120838882821394970112855788470675148406030186934435874,
  152744021968527894472925775361205679827737136204912065678114,
  52285768552728558542319570452779671277918287412545210810450,
  52285768553699307236774601627682951725673836259121681137746,
  200867255569566170909812414954465305456420309335192023185378,
  200867255571191836172655435648036032907492512171833069516770,
  8280270022622577938188160306396746622632,
  37710351142017658544,
  118898431411,
  2551333613669351699255714205393551633080,
  54707582723,
  5541,
  5557,
  52285768168189963805363203436446355290003822098369840624386,
  50257341580720920224598607021376874994312103474812161307394,
  145508261572563666435287753678459098211890603763766902390850,
  18313747892,
  5573,
  5589,
  36819895683,
  63785418436,
  63785418452,
  34187939828,
  162762759069790684581330354634193956442890099372774461014034,
  88105241108,
  5605,
  5621,
  53531145094722782955817175315561035983759033495587081578162,
  51932679287437925317875742638296414308396347366997039146674,
  89067718804,
  5637,
  5653,
  52285768168189963802446030777193491949339510448136233418754,
  34187939828,
  162762759069790684581330354634193956442890099372774461014034,
  88105241108,
  5669,
  5685,
  53531145094722782955817175315561035983759033495587081578162,
  51932679287437925317875742638296414308396347366997039146674,
  89067718804,
  5701,
  5717,
  52285768168189963802528786264167492722892357215189715719810,
  37151924045186437067663475428432651803355631437515152496258,
  53531145094722782953958738992633784780928651113937320056242,
  53531145095900007976122378120466785887363127781948208301490,
  33253853647327072420968762101347448973665668718833801926066,
  37151924045186437067663475428474123720255522319176983239298,
  33581266491992837426138453527069772566112947532095667952258,
  33253853647327072420955478238589585330379856586340282176946,
  132632670839644104604810035504613347714726548827309019758674,
  33581266491992837426138453527077401279991133920369030212994,
  32846481461127828729093435115401816359818350985164002700674,
  122589307913367647719988313603423754578785884112441332203602,
  34187939828,
  162762759069790684581330354634193956442890099372774461014034,
  55944526036,
  4432381994425228916230483331464522891352,
  192892847487004797322802191738596219982039313532501660532770,
  88105241108,
  5733,
  5749,
  32846481461127828729010679628892176158395543156318571331586,
  32846481462145422795679945296391775104529783875728088393346,
  30860289232071836660973365509323343338119381656079186264066,
  145508261572563666435566511799947660612619861571525897459010,
  110813764466306483616893465815671086566646972884212487656770,
  122589307922873259389818587627851438999586137496994128592978,
  116030033762374760634737405787624794615891943068023748821074,
  30860289232071836660973365509326809186773222311898429823874,
  33253853647327072420800078726218447007691312418615920138930,
  33253853648686406460714636035508435195537688315007033383602,
  30787389064240212278528567978631255837548883036117981029554,
  1643373192318700510199436411422750034104,
  30860289232071836660973365509341480523986589378212473369602,
  30860289232071836660963445869582164979622326952277001109506,
  28792207451760792422433091924468584556962208294404678775810,
  28792207451760792422433091924473860450910001022212738945538,
  28148357847827403212969894285894431657878172902658981532162,
  29912163500550654280122892400787132355843701691641396408882,
  116030033762374760634660246684420222794317283220554480877650,
  112545945183669012083275280153528932629784554241574278529106,
  88105241236,
  6980416370615863338565408615785030721816,
  110813764466306483616893465815703404841988328532080089121090,
  112545945183669012083185824525124798126414921577876800143442,
  109210483791823380829770338156336495790691083671152795582546,
  200867255566968107789467329111227956085852474275445656780898,
  200867255571568624688435880022407657281155939827113456042082,
  28148357849206892030475196270529939307665193592347185346690,
  200867255566968107783631894850786031605450541631215491145890,
  200867255572252702872714665409040356974076790101436850988194,
  199124665406192278955458621394494953029134411098113520085794,
  29912163500550654280047314493952851614974152736696636676146,
  29912163501182487530016105421303012954216977363084962830386,
  29260820906966646866410734292510513057055987434448706330674,
  200867255571568624688296417595924274691244097423141902238946,
  200867255572390800809282396683244462002997215511304158856418,
  1524051837501898293159505912413196324280,
  28148357849206892030475196270558904690862670523448732116226,
  28148357849206892030429624626987687115086437310120071266306,
  28148357850270705262645704328550585303580403663722569377282,
  24183248441281825663131555711144538222761970650854848947458,
  199124665406192278955458621394514659920168552403616914898978,
  199124665406192278955409799687487348398892681948553640149026,
  199124665406800112683492104735126118207314008311572799268898,
  188747708020587358584084191379548281638879416537105278435362,
  27717543646373919062927555115396539076383713102737701488690,
  110813764466306483616893465815794725601372584692644866687042,
  110813764467503740631880828802905597753422972842086284394562,
  102502582448330139225137217138962614048639985544941048692802,
  109210483791823380829542677458726333073848261579572244381778,
  109210483793350352663600740039660001211098567549313318125650,
  200867255572390800809234927305877473956741650196202479230946,
  200867255572707227520209596191676793932716879854764916998242,
  192071965844720242620017982728780697934530042359878190178274,
  10232033754379024202265769326912069510184,
  24183248441281825663131555711191357672042705731869275638914,
  24183248441281825663070092383906282137496559817210191675394,
  24183248443419244680900698751638365446795324983881976827010,
  15071648605227745150983631275177576512601884101904017915906,
  1,
  162762759077706182514171278055542929891925945781924080386066,
  154687740383204069593852352394690893333307930780234622077970,
  110813764466306483616893465815783977977027499004629758456642,
  49965729871679759622474912299187843682999867170060358385778,
  28148357849110237116293327279424657639714263950390470067074,
  29912163500550654280053299082577733887803162342619531568050,
  29912163501073479222572238098245655823907894712117409997746,
  1533996252218635345851710753033212484408,
  28148357849110237116293327279448149625549009919168918817026,
  28148357849110237116252180699886184743721162056748318588930,
  28148357850110133189574692160396315638559893851517354215682,
  24996932485881400798730884387176819414238478008952266162178,
  110813764466306483616893465815794725601372584692644866687042,
  102502582447132882210149854151851741896884745300678983811138,
  24996932485881400798675803346004134554609812338898576080898,
  28297236274706774185848718792927359509850009778059735041586,
  24699449135535702262339218839451305213809637531874744174130,
  102502582447132882210149854151868151142878799155983196537026,
  101122326457494068695885852970548157970482974281403615068354,
  112545945183669012082943202781883031403915161799798741270610,
  102287998647456977918881356293778873436083935978219202674770,
  24996932485881400798675803346030963376528477448317416469378,
  24996932487011423941595032252458244676280366466216800777090,
  23098794771841950618637910134943718699921241958141219271298,
  24699449135535702262220460037513018130509504887543182655538,
  24699449136798217137738024021752672441043730658526440194098,
  22706082126270672331719845396362427221493761849394679104306,
  101122326457494068695885852970669077328248344796599643573826,
  96341266249781580953216899630789372421280469536601507401282,
  1115332148369453204835215492812126931128,
  8472672368,
  55944526036,
  4432381994425228916230483331464522891352,
  192892847487004797322802191738596219982039313532501660532770,
  33253853647327072420930982117825955818237035102677710567602,
  33253853647674295720570391374221640124734618317892326863410,
  145508261572563666435566511799921322014985887699544715878850,
  118667661938364884465744111475329555895046884884304486523330,
  1802695018416174378129675105819165336504,
  32846481461127828729093435115405665017666392502968695371394,
  32671333048640236288910998307910365261870412576019078118194,
  89067718804,
  5765,
  5781,
  32846481461127828729010679628892176158395543156318571331586,
  32846481462145422795679945296391775104529783875728088393346,
  30860289232071836660973365509323343338119381656079186264066,
  145508261572563666435566511799947660612619861571525897459010,
  110813764466306483616893465815671086566646972884212487656770,
  122589307922873259389923304035336300272741443154038499573842,
  30860289232071836660973365509326809186773222311898429823874,
  33253853647327072420800078726218447007691312418615920138930,
  33253853648686406460714636035508435195537688315007033383602,
  30787389064240212278528567978631255837548883036117981029554,
  1643373192318700510199436411422750034104,
  30860289232071836660973365509341480523986589378212473369602,
  30860289232071836660963445869582164979622326952277001109506,
  28792207451760792422433091924468584556962208294404678775810,
  28792207451760792422433091924473860450910001022212738945538,
  28148357847827403212969894285894431657878172902658981532162,
  29912163500550654280122892400787132355843701691641396408882,
  122589307922873259389741428524646867178011477649524860649554,
  112545945183669012083275280153528932629784554241574278529106,
  89067718676,
  7056671689648496441695738557631567359640,
  200867255566968107789467329111227956085852474275445656780898,
  200867255571568624688435880022407657281155939827113456042082,
  200867255566968107783631894850791893972532593146589353483554,
  200867255572422038920872410346698275223404005599517110312226,
  199011406839733219923800775638109105380254444425489994879906,
  29260820906334813616517521271994632458803003335661558947890,
  199011406839733219923774036120584035164031802860606815469602,
  193702244403391968494007719909514517913188545535230676566050,
  112545945183669012083000956040662202173220910617667842342994,
  112545945185721200527388214114835475305736790991145648783442,
  200867255571568624688285978351254527996454423891219051846754,
  200867255572245462714979551608949611317696121450541491920482,
  192247259426305151386341835902801543184070570002028005039202,
  28148357847827403212969894285896863664810934562770053777282,
  28148357847827403212927483726850808814763229921093764513794,
  28148357849209032335741986094866300690328786514367819546626,
  26560430006561933045613075884201581855017860984138537125762,
  193702244403391968494007719909526750688930344569374852971298,
  193702244403745959808478025414765151146050725848403343768354,
  192275455698552206972143007148944740223677271403353616678946,
  110813764466306483616893465815755400538687504654346572488514,
  110813764467774672211073205479892296838489350837479469178690,
  192247259426305151386341835902810573491709334853158799671394,
  192247259426305151386295531029849774304395605522749919424994,
  192247259426831337817704004809915296163534341622614175871458,
  10423273339200533317351443167566318268200,
  26560430006561933045613075884264285597872785381356504640386,
  26560430006561933045593393134241770690888306276545203273730,
  26560430009441960170889052507048001628514944913238362188674,
  26319728500038310356606100495591375850859149034210997996802,
  192275455698552206972131216872708117351596861472769470440610,
  192275455699170429450096885852081223586285812385895529391266,
  29260820906334813616157664331282800164699649457826467299634,
  29260820909854209639716641551575358641973128242862562623794,
  26844182821357000886184734550891350390014554162093705804082,
  110813764467774672211073205480106542726247526288348891678274,
  110813764468420734338269947160263840290232442983448682314562,
  112545945185721200527133455681923027478191234520460331843666,
  106843193109398615780216412855126244937390857067835342979154,
  54,
  110813764466306483616893465815703670080805160353215830137282,
  28148357849206530732269294294906972435042002010175432304770,
  29912163500550654280047337260957631713974198789530647709746,
  29912163501182080018742539413873980146615150568125516924978,
  1524089836596268643333639547589972892472,
  28148357849206530732269294294935934352022485342912949766146,
  28148357849206530732223739546611916618087715277644610142210,
  28148357850270100659825211841805930786030365293881818689666,
  24183774862478974552894976846047149448625353954308570728450,
  28114495161033177496803097937423197290823690768715529367730,
  26985223666014116845987849746489077722511870197063440445618,
  110813764466306483616893465815794725601372584692644866687042,
  102502582447132882210149854151851741896884745300678983811138,
  24183774862478974552894976846056227145100945167300735274498,
  24183774862478974552833538364722916083984574927053938229250,
  22752083930033220908694164571089214896560866572807973109762,
  26985223666014116845885232781363495235607258506274916884914,
  23559959756538072626241223753443443788418246433817115845042,
  102502582447132882210149854151868584448337926851852049588034,
  101165034855868597694967194800132500997171468984456964480834,
  112545945183669012082878871268349879477654303752480157073490,
  100793467914947339697262017555632514138501940634270505631826,
  22752083930033220908694164571117952524983898365230144066178,
  22752083931394044350917440151224981364952018813812071764610,
  22272525257500977729950969104793745788581123951429725754370,
  23559959756538072626118135184397426768426338520499704527538,
  23559959757923271915303121848481360554577157161132276546226,
  21364304645506896828470656126008884636578793953052636217394,
  101165034855868597694967194800359462277255455385505010633538,
  93993165619635384752803631453696950679621907200093844491074,
  100793467914947339697121449524860431694205055484066864824402,
  97876502395849675286849762922208783163303992986636407275602,
  54]

noncomputable def skel_11 : List ℕ := [
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782343097099876271212010655332393738567714,
  157039323928361858927921700735291870904427342356975804481570,
  52285768551865706995090750622058493440347805643395618046034,
  52285768552511230986141148853292131484884247308030049255506,
  157039323928361858927921700735565828632980230945644623167522,
  157039323928361858927913255059077229662526268148667373322274,
  157039323929476990530445450312501133870124596932592231514146,
  152220310886029665165729863094670476762366867402687250432034,
  33,
  73653535203,
  165576083965771005906888352117157812150132872911253657354258,
  165576083965771005906801913618876678454658626984899744733586,
  165576083978305829195823057272048913614653251364090487085458,
  200867255566968107786632911928171381185889254266047275676514,
  200867255567342994376680525036731920731287710044610897326946,
  36819895683,
  63785418436,
  165576083978305829195781680111913369618927372138183050962450,
  93222493392199973538527693461897497252263221355479794327106,
  93222493393082479534472570903313543885484342924833363205698,
  63785418452,
  34187939828,
  118898431411,
  5797,
  5813,
  118898431411,
  5829,
  5845,
  52285768168189963802528786264038045434737364690752936660226,
  52285768168189963802446030777528405233314556861917184393218,
  44117733055496881767145335826450083148219823512650125200642,
  142676033591022081011369004088434291192963492120157520658514,
  200867255567342994376680525036765769646011675568835252084194,
  34187939828,
  118898431411,
  5861,
  5877,
  118898431411,
  5893,
  5909,
  52285768168189963802528786264167492722892357215189715719810,
  37151924045186437067663475428432651803355631437515152496258,
  53531145094722782953949300654454363890823663378433147851698,
  53531145096546161440541480913063271545979146187492819653554,
  33109191830739540990510501660788029946015381245302105986866,
  145508261572563666438228484112895653376235354170082520719682,
  140086125480569207764185063506918399270262202920042909393218,
  1794852885606356307421094907656924565944,
  37151924045186437067663475428491994064082249009073281293058,
  31815316993266783405126856524677712011103741349021963246338,
  140086125480569207763877982389833339201338404891890985940034,
  120518571403504206142962722897806306403786068241258810127426,
  132632670839644104604810035504613347714726548827309019758674,
  122589307913367647719988313603423754578785884112441332203602,
  99931459549239274733713043326724786598848598937980614213746,
  165576083978305829195781853820610420093658718034416692238994,
  33109191830739540990484584493565596078177127424310596162354,
  40352069492,
  58974615468280577042648535024231838609448111908113495359602,
  55944526036,
  4432381994425228916230483331464522891352,
  192892847487004797322802191738596219982039313532501660532770,
  120518571403504206142857326258868157860924159810482979232578,
  119347860795052605635527137774553646008859883015941317745474,
  81763016288080514359016606065336864061350898013123444656338,
  81763016288713775118014960747848823626440615814800747831122,
  119347860795052605635452505230830991472221362413724085000002,
  116925924447435718695367079540632462827737245977566624618306,
  58974615470456387098231412620862938920830845732726748741746,
  165576083978305829195781853820629326602348923294423399268370,
  163976626688310206273300711763574190200585702581196201918482,
  58974615472882867983320086232834498300469251355266301034610,
  163976626688310206273259163196795085744854980574466843187602,
  32565949474045181830110285862902965274481355735563818673586,
  17887687203,
  5925,
  5941,
  31815316993266783405044101038168071809680933520175976677378,
  31815316994284377471713366705667670755815174239585493739138,
  29718733266266394134711118102794987939653477882395128496130,
  120518571403504206142417129446348070675535569513386214424642,
  112046286164741497326149743611319227893488263203119511371842,
  122589307922873259389923304035336300272741443154038499573842,
  33109191830739540990414073305050789155498387523631410142514,
  30968539502311184430955345721564605566214385780953531112754,
  112046286164741497325759001742936687838175070007790004912450,
  105682737800092029716328245616080676777947010192649895067970,
  122589307922873259389741428524646867178011477649524860649554,
  112545945183669012083275280153528932629784554241574278529106,
  58974615472966661726719276072885119062521292661367406329970,
  29718733266266394134711118102804609239660477658304974581378,
  29718733266266394134701198463045293695176566001552278421506,
  29718733267774853170646044117522484584613636391688809235714,
  28583873364639058303782732095931375125277710163023522430978,
  165576083978305829195781853820628989479689339971159191453714,
  164003514576992903319884188963062660931803258097535442485266,
  30968539502311184430854026039639682243921409411122557423282,
  30968539503272924103366423467475138817926255583580253392562,
  30239849659140397387618161850579657825102166405604867364146,
  1584229635221902645761294806730144839224,
  28583873364639058303782732095945542741825448972956482160770,
  28583873364639058303730960484841861716130682715961282265090,
  28583873365212020853086353008107618007652125632947852743682,
  26786042646385204318522614133497856787442711313056969017474,
  164003514576992903319844090568287807966856098878922652490130,
  28650337127805959847425878402903797023278195150500823940914,
  105682737800092029716196522886113614052685712740234938049602,
  103493305831799488205873108527435716038284995045124595541058,
  26786042646385204318522614133515006731901292997140656135938,
  26786042646385204318490926772873149699810432026785878114306,
  24364323863748057005937516556013558532081753651436745891586,
  28650337127805959847307977273079214756221385589428525801266,
  24728644185504863322720981806484831781548408531765684150066,
  103493305831799488205805422678578697793293138611934838772290,
  102445075701619657394643563300789690321066070281052041368130,
  112545945183669012083115905086051382543040013303844490444882,
  106957050117973263575494175652534187902287138136006869385298,
  24364323863748057005937516556020840652707999762832458647170,
  24364323864118677054000906877101245176068570247936474220162,
  163572238117958752802272289836508102163098994675460297719826,
  24728644185504863322600215695032890499729758675869015998514,
  24728644186909910144343465716072421105207385104442917388338,
  23792385940700994483362457199459413438959158573640183753906,
  102445075701619657393952006474498295164030323259138291588802,
  95788225986110555420206553967653924801574990036838186278594,
  106957050117973263575267116003850219798782285521664476184658,
  101017962049329749519731018917821613679571009448268179439698,
  1116562519893688613477743089373431346360,
  14757395281301471232,
  33109191830739540990484584493591869663014812160229216616498,
  29877164160147459160518462985409966637605460314365599154226,
  31815316993266783405126856524701843214106242061541998901250,
  29153119878372013256489715671874321376138922177125021169666,
  119802155179969905758038195752359104785497013991819582570178,
  119802155179969905757989544691384993587554040356606800249154,
  112545945174163400413522165232305820030529445914082765963346,
  118575987014988801740886366463882162746536815199097381296066,
  29153119878372013256489715671876793065117239390864826253442,
  52508552276,
  4160156106973201026551187472858946207832,
  200867255566968107783427421216255636683853781139975221280802,
  181368446972551169847028565987398064673545755752936691990562,
  118575987014988801740304051740260130074455302388139148569154,
  108324195715688524209678065199938482680729131177562687007298,
  76741335012014495494885736803207987651575676480663884417746,
  76741335012514899477251559366594001528432192166136647131474,
  120102112868,
  5957,
  5973,
  29153119878372013256406960185367152863694431562017397538818,
  29153119879389607323076225852866751809828672281426914600578,
  26408717062223191649696045020891068129032705662906227752962,
  118575987014988801739997542465431435360774092910749003743810,
  104080737637551608206534969555386295184345082353414433319106,
  112545945182499810799650537267561748002885245617347057680466,
  26408717062223191649696045020893732566121387684151612327170,
  26408717062223191649686125381134417021757125258214981500930,
  26408717063752376353587569501733526022735814344774588946050,
  26044646108937040497450873483229787189812056962884191307010,
  29877164160147459160409591249681171634084354932620275130418,
  29877164161141971302456233234027431262009099166632596643890,
  28391785188197115813913890645023991990617824259874250323122,
  104080737637551608206279759970695828531120450176145254207554,
  101359982805470202039305089027153872601200651659220444991554,
  26044646108937040497450873483244481454114698361325082165250,
  26044646108937040497398073898774858550807835185791872532482,
  26044646109157006511032358652938795506827072441749899981826,
  23904073286417720752692381349907511683219354915605234630658,
  28391785188197115813913890645034470553498726338836528365618,
  28391785188197115813815744054821195318491410377823095272882,
  28391785188433413551704229288266194676559737782675421986226,
  23459345213369072587156874311899042754959775730122865685938,
  101359982805470202039267362254533974625813048647100704468418,
  100919452819589258163250896528162229022054317479900996152770,
  112545945182499810799460723749096095339300332755172699668562,
  104392705985006700063181669225638790375049199663986864291922,
  200867255567342994376680525036756293863486311410490066349794,
  23904073286417720752692381349962086299532795362444797731714,
  23904073286417720752680927781988060984692345167157496119298,
  23904073289153817256887980775474257434142249690577083491202,
  19867509591922179384152712457282399898478750089669698140546,
  1,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782339044968532400861209029184126267162658,
  156990787856514544996009697982055767293371924035369751805986,
  52285768551865706995075118238810213366492486556252710633554,
  52285768552554990405610618355902713257649683711920596582482,
  52285768168189963803438994727284469597059326384903544635394,
  52285768179429078951511136471834820875853279947531971723266,
  165576083978305829195781711103435243998679779929583016386066,
  156990787856514544996009697982203532133459546072048611265954,
  156990787856823628925290892865052761534494147831364006707234,
  155657804453328637129391220201642900402803605993826468662690,
  145508261560389937336325973235397895872498754024184148174658,
  49511591508895009832115346694432165878733221356261670168386,
  52285768552554990405610618355951159776635279751107867000914,
  8438226487631136762765715148737552332328,
  155657804453328637129273540109568324119898819401227064393506,
  155657804453579869920135881910259900559211177100853347614754,
  154334493618681126999165581601957315640451104314874790493986,
  49511591508895009831788378076399642039578897444893618248386,
  49511591510180431666902271803337245924102409702178637912770,
  52285768552554990405610618355958512654726018481969459718354,
  52285768552554990405351803086183166429741666546242514059346,
  52285768553237461417346724722587283715398016891399964721234,
  51470867603754007005670570762261619972718336134212916963538,
  200867255567342994376680525036970620076347416049234664520162,
  200867255567342994375664329128801728492506860253892050545890,
  200867255569446717925735100974329664444505503995551397655394,
  8366489663541214931996269243399487062312,
  39412085287172294704,
  36819895683,
  63785418436,
  63785418452,
  34187939828,
  89067718804,
  5989,
  6005,
  89067718804,
  6021,
  6037,
  52285768168189963802528786263962959111110681108578430802306,
  52285768168189963802446030777453318909687873279746748973058,
  47379879538903288422805372401661175598155787750144251713922,
  34187939828,
  89067718804,
  6053,
  6069,
  89067718804,
  6085,
  6101,
  52285768168189963802528786264167492722892357215189715719810,
  37151924045186437067663475428432651803355631437515152496258,
  53531145094722782953949300654454363890823663378433147851698,
  53531145096546161440541480913063271545979146187492819653554,
  33109191830739540990510501660788029946015381245302105986866,
  1794852885606356307421094907656924565944,
  37151924045186437067663475428477969561211956805238305787650,
  33214248027443384999585217699517172021593909211305795849986,
  33109191830739540990481526311845557479310604657761652070194,
  32593564512406509944805016269208664858080439342672078722866,
  132632670839644104604810035504613347714726548827309019758674,
  33214248027443384999585217699530446364742481364824422045314,
  31892678086526978255582188238082678435678525070877405697666,
  122589307913367647719988313603423754578785884112441332203602,
  34187939828,
  32593564512406509944792352236888288809960172732468202766770,
  55944526036,
  4432381994425228916230483331464522891352,
  192892847487004797322802191738596219982039313532501660532770,
  145508261572563666437719563235535756224101925231397079339842,
  115925044912511103776821900143021184457111336307982774817602,
  81763016288080514359016606065353330337013103166056943457618,
  81763016288724522291398790907134453862515001839273077416274,
  162762759069790684581330354634193956442890099372774461014034,
  88105241108,
  6117,
  6133,
  31892678086526978255499432751573038234255717242031459794946,
  31892678088018486677954675736096865782145833553115341584002,
  29804581639076863754967912954302647611647707530524882894850,
  145508261572563666437343320572176940223825184924089962689730,
  111755784536570412631316009311597874518159155153855563920578,
  122589307922873259389923304035336300272741443154038499573842,
  29804581639076863754946559065564454230778603993847929241602,
  162762759069790684581330354634193956442890099372774461014034,
  32593564512406509944720503575578193086887111995880568768946,
  30535823896768747623939318461679681260584569055708259535282,
  122589307922873259389741428524646867178011477649524860649554,
  112545945183669012083275280153528932629784554241574278529106,
  30535823896768747623905576543650998323408938288732161004722,
  29651547779579788782852516098953067648669213580921052419250,
  111755784536570412630961358206252987489018877217092154672578,
  105642963255180318067710177691180633379379135744792608097730,
  29804581639076863754946559065576114150423608582405360283266,
  29804581640233803200422126980053255889145133324935773766786,
  29195812191184966384818435439035506817512270891555440183298,
  29651547779579788782791114379487163206325501618542993739314,
  29651547780537455041257199732309300323477659612453031906866,
  1566909481681848283410088033986036842168,
  29195812191184966384818435439042702674678593580004099117058,
  29195812191184966384771899955084709967749821354623042060290,
  29195812191727137920648851740409887312569594812779482730498,
  27526845977396162044555729197746593784111328590997202403330,
  28314482461429463526743100905317764027312320917972241988786,
  105642963255180318067583979575212256512540756579966762197058,
  103558985200932562642548481320981846210416670790904851308610,
  27526845977396162044555729197749434209750879480887224202114,
  27526845977396162044524536656913472665518364574071566368770,
  27160063036758568767638375189575188174484075360061537386498,
  28314482461429463526634085438293312746113231375846717353522,
  24659021895406432471583132042832968341459121437074617888306,
  103558985200932562642474520733489360653623264967973521966018,
  102492086386670069415207801384603253821695262988169924953026,
  27160063036758568767638375189593859256938736875674343564290,
  27160063037068827275426930961728748411153380068938505005058,
  24562131960763767087098016806205805261512727419567410242562]

noncomputable def skel_12 : List ℕ := [
  24659021895406432471555220901775938384784851195465561858226,
  24659021895884149365734405485326538766368679614521177596082,
  102492086386670069414785755411990727336260258557192194524354,
  97902729735228468594580757714750361954204198268706692826306,
  112545945183669012083104289096541251185741308135562993991762,
  106606464637529802637574925920172928105022801579417876299858,
  1320799650791981045975525040225558304696,
  24562131960763767087098016806231672659200457922778560906882,
  24562131960763767087077366372305762729097148072966003621890,
  24562131961836982435426346889049477681689116313088351454850,
  21597889179790256847900993516696232417574967457304656538754,
  24364453130804621642312002573534559471622540490431057100850,
  24364453131975673931450660136170304131736976620667331936306,
  22320446609676316163455758763158665730490270191091313356722,
  97902729735228468594303075554878807710403515389689632383426,
  95726375049746502030347280855494481761857395834024632246722,
  106606464637529802637401529998160951286072955971108977246290,
  101993234391918440813969345146066601406081608496276343619666,
  1100907268241571817840334776936534505528,
  8435419920,
  55944526036,
  4432381994425228916230483331464522891352,
  192892847487004797322802191738596219982039313532501660532770,
  32593564512406509944787230461967945879190772894630583489586,
  32593564512528279461671654829821819187304092621850808880562,
  145508261572563666437721040362862370967955408755597426065474,
  115877547465571368875059665606304044763536644265241801424962,
  81763016288080514359016606065353330337013103166056943457618,
  81763016288724522291398790907134453862515001839273077416274,
  89067718804,
  6149,
  6165,
  31892678086526978255499432751573038234255717242031459794946,
  31892678087544572322168698419072637180389957961440976856706,
  29804581638602949399181935637278419009901064164704023216130,
  145508261572563666437344406969023745420073786315918154146242,
  111713333175411844292793784197319669471305622466667457290690,
  122589307922873259389923304035336300272741443154038499573842,
  32593564512406509944732903277395409544729968207822559371826,
  30851261128043369646571080862702620519809879114611239412274,
  111713333175411844292422466021882981681994075513797680259394,
  105445878753873119325513622394108682141453148093812528603458,
  122589307922873259389741428524646867178011477649524860649554,
  112545945183669012083275280153528932629784554241574278529106,
  29804581638602949399181935637288175331810236617768443055874,
  29804581638602949399172015997528859787326630492757123137538,
  29804581640084690966353161886719161156850119329877174379906,
  28658382167893094498044751041471100630440007240054059565058,
  28658382167893094498044751041485524362293035762992352539266,
  28658382167893094497994291651577175590425248314055238615042,
  28658382168542380389556509983182124764870031619735252841090,
  26833669173199154159076499811233313321312178039657655697410,
  30851261128043369646514523931430306739199748594155003695794,
  30851261128778809850200110942249506890003960690984568345266,
  29714875838846113071990234716354273453490143213308239235506,
  1610846646980699087107506061744326355768,
  26833669173199154159076499811238126579304249129845326923010,
  26833669173199154159040433833305009215351584714168498913282,
  26833669173470965223871577561781177678409073875708770043138,
  26185390822048018024560629006756344048877201281223596441602,
  29714875838846113071842249063595478813207760563693311460786,
  29714875839626507352902206120296052610908172735970174333234,
  25024556316675468029663028748915914051683782326438466651570,
  105445878753873119325396812721592101181730353283045576938818,
  103319381431254718618764811540224613307129908121717691127106,
  1356583916201269765384618355009840863416,
  26185390822048018024560629006784387458613503488429268728834,
  26185390822048018024542895284771530657095029448673033453570,
  26185390822415339391674907640592167473368733620185482645122,
  21900571827029487284953116547441572058805805231530830265346,
  25024556316675468029577123738864059772612692304073136095026,
  25024556316985802542835154971814148106181528166203672528562,
  22055536833139703224095284749730524913031444788906880745266,
  103319381431254718618047763142647446215675708864583351651778,
  96015066754289916135025070832349781474826900092031817993666,
  112545945183669012083059142339027615706979110416315928543314,
  105299588096242518253694095649563635767084117078627699392594,
  1195633047491206437095176502073035003960,
  15097149321950213216,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107783631894850557811880596616699181527532962,
  200867255566968107782343097100192479119705641631264448446498,
  200867255568456532996106214328426619384763876443472397336610,
  150646585940051467398693870635810137296069859670279474642978,
  33,
  10806280236767845017748317479502065393048,
  65970697795,
  99931459559168019175092721141458187555050732764665625968754,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652898719865266,
  73653535203,
  36819895683,
  52285768542334382966163286606177074123909196561260552878002,
  48576789049089708900147835600126354901943815355490389424050,
  145508261560389937334864994499014063200000618014310133242306,
  140749952139445321305270900823893499510240481152547392428482,
  63785418452,
  62157534532,
  4924627242531869878585782358834410992840,
  48576789049089708900080485982914541192521584292473579267890,
  45897731284,
  3636392907066314844138059764099526426712,
  200867255566968107783150511866896005577803449858501778604066,
  171717017161840229940477052568039311777715595854620640935970,
  17887687172,
  6181,
  6197,
  52285768168189963802446030777193491949339510448136233418754,
  17887687172,
  6213,
  6229,
  52285768168189963802528786264239307476022305398813609483266,
  30483361925707843829814878665187579872292308698924293348354,
  48576789049089708898899458288635561887486621541817789890098,
  48576789050631436987964502498909564910374438868856532886194,
  30636207218291261983996335063626062285872614176053474278962,
  30483361925707843829814878665192843462114230309871748566146,
  30636207218291261983996335063631375949307536895348433748018,
  30636207218291261983973513052956431845926466360769626947122,
  30045382858018438505116267165860364971532133891448376573490,
  140749952151065110217438103271410785912809377645232128596674,
  116242241931507289199634093937314834982469283079068430606658,
  45897731284,
  3636392907066314844138059764099526426712,
  200867255566968107783162045347563869280106778545718298673186,
  172036343063135357240414918347479960473417965636128818069538,
  112391381636496522072697377743384775587943085994096233283650,
  67079609308104991632615903278423667688951842285802519265362,
  67079609308528337175750064874629161147101416187456332496978,
  99931459559168019175026555043411566127898935545770493645298,
  99931459559545782212755634875316377194458964952837738238450,
  55765848163,
  6245,
  6261,
  30483361925707843829732123178683203260691422481024800522242,
  27574070108647083565086640115466821536762044636767191040002,
  30045382858018438505028238800478834634394201223907909376178,
  27588344093924059346770056934191254333962403656448489363634,
  17887687203,
  6277,
  6293,
  52285768168189963802446030777193491949339510448136233418754,
  62157534532,
  4924627242531869878585782358834410992840,
  48576789049089708900054853296763951851608174419717752863282,
  17887687172,
  26142884084094981902536266585545536173776428557548677758978,
  145508261572563666432478209636052462046605043776672032096338,
  132632670851817833704815570631258366528509312437203851280466,
  17887687203,
  6309,
  6325,
  2834417172231219204476440696619776695944,
  52285768174276828330334629512435009785539515345721437978626,
  51585022241450068478382422349541064124170896828784862822402,
  90843338401403381414545622553816855162393951532634464329026,
  52285768552149737260384670237594300520232220750591571961538,
  2834417192715750643724726106023212690632,
  52285768552149737260384670237787915055260314768170135372994,
  52285768552700811149210132329758897482747314937503991184834,
  200867255566968107786632911928341865713355734229174991452258,
  156431747625865712868455798819778188584259801306796213944418,
  99931459559168019174115845097912717568828562356778799254898,
  99931459559944812059050811322496426641196011893103405307890,
  199340685916441895362645340446844234909391297125857746118290,
  48576789049089708899865160336940983293576221716546534650162,
  46160621634271799288956254996549981655269404435302391886130,
  52285768552700811149210132329821369520195312402726026750786,
  52285768553150228397732381552605361075291150051030553340738,
  99931459559944812058671942817260683481027352580047170712690,
  99931459560393764040475030508567335417875947201403246359666,
  51585022241450068478382422349616978864215471335638200891650,
  50221628940782647935516421827602079547997795038264873072898,
  46160621634271799288766242933576718845506671770026686755634,
  44117733055496881773678757268796800445315683875800227197746,
  156431747625865712868455798819808109592742571250541439529058,
  156431747625865712868455798819814391112270993190384639825506,
  156038125996536541652501998561833507328311138834084289205858,
  155879911733079952788100249287371217858261308068806799725666,
  17887687203,
  6341,
  6357,
  52285768168189963802446030777729667274599497570032832797698,
  28234855172641391726265941611221271205314214430839098104834,
  48576789049089708898828644902358865356744400039068064060594,
  48576789050579047833358900363820082059719367032917363803954,
  28743290314294312253779688050869918550371241913352038683826,
  127471057317566749746046894559669828160965556162266863352002,
  28234855172641391726181456775480390049810424551893939257346,
  28234855175591483611501174641705487176280097152887924195330,
  28743290314294312253779688050874875880559649979263824691250,
  28743290314294312253741314411365488642448500981997724938674,
  27637680647703769907644017334167832313527551530691020894642,
  127471057317566749746046894559787577691559392930867217170498,
  102329324023100271380346075191194491845248671548332792930498,
  145508261572563666431757769664647396331903563137979865104466,
  108955584252669689570500183688700674134369390259398454018130,
  28234855175591483611501174641719931490438136918388457137794,
  27534037407036245671008731931309088158215355922247834585090,
  27637680647703769907489680254976552472519379985043380663346,
  27637680648871278599505062708419082442445243889828671558322,
  22427897517785384892842994114899393621567850688538835579954,
  102329324023100271380346075191234223782600115024389442123458,
  100220644954299789885381666275203895655206861960706788701890,
  27534037407036245671008731931331219158031555609276352040962,
  27534037408060596689248580514122210133554609777028206952450,
  23103348857256021824066716045187867943363399001667909980162,
  22427897517785384892842994114910344680827196289855380258866,
  22427897517785384892816638665093529212743799357266814045874,
  22427897518258438187212323497959779260555809938988822695602,
  21374030341187382787553282470882549099425565904078871986226,
  100220644954299789885381666275246684788870250140047904870082,
  98972874625917625258425103022968441111798386783872273616578,
  108955584252669689570355850360421336181195270487996169715794,
  106417499446930841113554941429197179092573057780783320662098,
  23103348857256021824066716045224666070403246276720388082306,
  23103348857256021823982468604946990855875841303671748952066,
  1,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782337954383368012510890295242785355202594,
  156977755845178688011689782014939185096781408816749948698658,
  52285768551865706995114304949414586990940355855638901817426,
  52285768552444096073653387579604824748223281171014835241042,
  52285768552513954290447501869478891791823927431015123910738,
  63785418436,
  5053601493032336964155534649901022895560,
  119551266355,
  2579074930110770280610048022943599893304,
  45280804009053721396201113209228118672751192197589479981106,
  54707582723,
  93222493392484003796876029686423063323893712092673045569346,
  93222493393376340065839162544632194877678096462817645174594,
  17887687172,
  6373,
  6389,
  2454677303925319176011432840936469788424,
  55765848163,
  6405,
  6421,
  50368093005596546188155193587271820613248596716253198522802,
  54707582723,
  50368093005596546187278945656331018238469380581085801866418,
  30723537575130368893676252778697732973388130348141692576946,
  93222493392484003796876029686435482278825045838342468691138,
  93222493393196515219337661048614947876353146064438406964418,
  52285768552513954290409553927323470796797945920752227188818,
  17887687172,
  6437,
  6453,
  2454677303925319176011432840936469788424,
  55765848163,
  6469,
  6485,
  7821887727088554949784060836485143125448,
  119551266355,
  2579074930110770280610048022943599893304,
  45280804009053721396201113209228118672751192197589479981106,
  54707582723,
  51233889755778935902389152004897706841973305399846845703810,
  144288361074892275642990188005068868458240935617830470950722,
  55765848163,
  6501,
  6517,
  2454677303925319176011432840936469788424,
  55765848163,
  6533,
  6549,
  52285768168189963805363203436461511144379514831717658252290,
  49897123378061850601498762828696905372530405040204108518402,
  50368093005596546188155193587271820613248596716253198522802,
  52285768552513954290398836103757817946422029225469180641362,
  52285768552581219697114477481650694876277000368655553265746,
  55765848163,
  10889035743433807934888481309055832743400,
  199340685916441895362645340446844234909391297125857746118290,
  144288361074892275642990188005063563061350410443753367640514,
  81255760452,
  6565,
  6581,
  200867255568018009056117260620871900354778383412910261639650,
  81255760452,
  6597,
  6613,
  36819895683,
  52285768542334382966163286606177074123909196561260552878002,
  48576789049089708900147835600126354901943815355490389424050,
  145508261560389937334864994499014063200000618014310133242306,
  140749952139445321305270900823893499510240481152547392428482,
  63785418452,
  62157534532,
  4924627242531869878585782358834410992840,
  48576789049089708900080485982914541192521584292473579267890,
  91541222371,
  45897731284,
  6629,
  6645,
  10889035743433807935118962403272412378088,
  200867255566968107783631894850595785274922051156278472658210]

noncomputable def skel_13 : List ℕ := [
  200867255568869876743419918622316686874973597756128834145570,
  194768174367128893240333374810424280996255426514716923317538,
  90843338401403381414545622553808579900192116057446920952898,
  90843338406196020757864518589156927624300240857851360869314,
  200867255568599078103159898771845846918687607909050556783202,
  186710865050147926288478227062733266196486355427833900866146,
  52285768168189963802528786264238969283746634689171612310786,
  30520666743308702028154804374912846142363091510194298232066,
  48576789049089708898893781668118101461620037609075039369010,
  30490861650589840110426998587766556165127993894000087889714,
  93222493392199973532659390714945123165148224023670846128210,
  93222493396709820610607157188645522310775538472543296946258,
  30520666743308702028072048888403205940940283681347653861378,
  28276573210738412910941015241444279533972735239434767695874,
  194768174367128893240278589598336870198053588680926440718370,
  190636926877102314369334678461225735106521964261216769540130,
  190636926877102314369334678461238490787597070957691311803682,
  30490861650589840110344797287675721340122014787938787136050,
  28259163148481793676804719128671497714634960781665261457970,
  120711131027,
  6661,
  6677,
  52285768168189963802528786264239307476022305398813609483266,
  30483361925707843829814878665187579872292308698924293348354,
  48576789049089708898899458288635561887486621541817789890098,
  48576789050631436987964502498909564910374438868856532886194,
  30636207218291261983996335063626062285872614176053474278962,
  30483361925707843829814878665192843462114230309871748566146,
  30636207218291261983996335063631375949307536895348433748018,
  30636207218291261983973513052956431845926466360769626947122,
  30045382858018438505116267165860364971532133891448376573490,
  140749952151065110217438103271410785912809377645232128596674,
  116242241931507289199634093937314834982469283079068430606658,
  91541222371,
  45897731284,
  6693,
  6709,
  10889035743433807935118962403272412378088,
  200867255566968107783631894850609680642467260000819926452130,
  200867255569037477514841902895869437376617874145049165612962,
  194048334722326909719835231627177675258267506478045733060642,
  93222493392199973532646767004055039176433057251915982700626,
  93222493396843456780849297055808131354322422976721075568722,
  30483361925707843829814878665196676177253025659754198934914,
  30483361925707843829732123178687035975830217830907043119106,
  27078732829237130543270775174995840449562822140301456441346,
  30045382858018438505037777496020974393084561072504335380146,
  27869626429462703522206131965800811858694839554890207211186,
  116242241931507289199634093937371787423481829066536038432834,
  102348018897292274766231229372323793480741478423157155037250,
  27078732830971094148433303934238637319100622693414994293122,
  27869626429462703522145271867800963330546564907213792760242,
  27869626430313131333474780881871980502326823600329934000562,
  27078732830971094148433303934254307184070058755453358516994,
  27078732830971094148404404715331025732505696117943250714626,
  27078732831494109605492676490658363835190379399465545377794,
  24913022928881570630381889928790994294389732090590810942210,
  27869626430313131333474780881879533325305995931322658324530,
  27869626430727153379314095076526808597539401888908122048562,
  26002386871197108311370214304646234661828890460486283296818,
  24913022928881570630381889928808093603273701204903835954562,
  24913022928881570630361650578760030485346063993564764831746,
  24913022929684021263101956705230172897959591100868316776962,
  22232202776325725817119897218790247095134419681293579808130,
  26002386871197108311370214304651140515861452005764757454898,
  26002386871197108311289464383367928598913504929018775775538,
  23211341340016521242761030784756577610038373324141282371890,
  102348018897292274766231229372434684118809299981599510275650,
  96531384555594560702016446592684404340590840589672810980930,
  22232202776325725817119897218817788982579181145570454215298,
  22232202776325725817078066838098446588339353868528208838658,
  22232202777724761281306023879797633618496498763518036351618,
  19876401132999062495352816772701316040078947124285288432130,
  23211341340016521242633000579011112491579713795009198270770,
  23211341341491936672053639073209812710084290087792626739506,
  20958477676664404667279942136824637078782236817739614920882,
  96531384555594560702016446592766567862351024292936901211458,
  93818204651423401308925155310824144442131310002639955572034,
  0,
  52285768168189963802446030777193491949339510448136233418754,
  62157534532,
  4924627242531869878585782358834410992840,
  48576789049089708900054853296763951851608174419717752863282,
  91541222371,
  17887687172,
  6725,
  6741,
  10889035743433807935118962403272412378088,
  200867255566968107783631894850604991984230891456929521756578,
  200867255568979892852905715068301587779171754783652858063266,
  90843338401403381414545622553794858032533344494125965426114,
  90843338405288539103313146928571968848370298507138031743042,
  52285768168189963802446030777726594163925142367844904654722,
  52285768170882106757438782957644276765383024535498244751362,
  28717425524728603248603425461198719400594891917678490223746,
  48576789049089708898870328316738219690867845656496297247666,
  29878973146590703372322386810605292863759998963504056402866,
  28717425524728603248603425461208379282216407507706681345922,
  28717425524728603248530570467863388778099988525819558363138,
  28717425525084539693233446247649161700272361856660811022338,
  27404455480714659533301167710418328202666564103410972360706,
  29878973146590703372233909494087185696897232223556367574834,
  27386660607874858222097617906071287421766264906016189081394,
  145508261572563666431886532400039311736035936966898817695826,
  111554549277077089330212761285672546818748651063560781168722,
  27404455480714659533283738559209284636457011267620493590530,
  200867255568979892852905715068331902255066614207428551382690,
  200867255569371711283745312552512652794726863258940507947042,
  188255497275527263301965898329544574445544740791188138628770,
  27386660607874858222057057437440844064201676340129045986738,
  26130816991216130081969230412664590286650290241575856684466,
  90843338407889653508891647682314658602914220611873897464258,
  111554549277077089330015519071018231883411904496958529601618,
  107706728531327551324437519481396905182210908569300887404626,
  200867255568599078103119428123866333332544146793427145871202,
  185815561587420952121391818835997053713502733347681198165858,
  10205350956423280998533150896190373433512,
  27404455480714659533283738559210911767968799108336048612738,
  188255497275527263301882207600864233732444466787885647674402,
  188255497275790937817870467127022867583295215238272187644962,
  26130816991216130081950257526695793584501429932595257193010,
  25514637986090313758790186907424703516150483426630204043826,
  27404455480714659533283738559223568116266407284298928372610,
  27404455481088985555771380790596936636989623427297540308994,
  25474331785381385840140939960753771236213678484966839696258,
  107706728531327551324391179884950864543235066137869903986770,
  106907982576646654964978362322845857447595344115803281686610,
  25474331785381385840116910862753675407318997153673885253634,
  25514637986090313758677856706481137046105678609174310465458,
  21390854116009282540051074838332674792159361420270029811634,
  106907982576646654964794803676395465319016414095366500122706,
  104067290512982696845673944950526504576318891582356811939922,
  25474331785381385840116910862757423490566869755275208342786,
  25474331785381385840106709774141242873917873388779705729026,
  25474331785653206792182306757405405728666450434864581705730,
  24584626084653445758963109512888626106816422559022246837506,
  21390854116009282540027332097532568119373560588309935161394,
  20385907444176224592979845989605968909688169323701183971378,
  24584626084653445758963109512891055058378069802472621487106,
  24584626084653445758947616439373137666140447936219680079874,
  24584626084739865763543076987339660845513633971286447226882,
  24355417356531662223919944928228369448328824225662579782658,
  20385907444176224592947357169548623581840506077777679540658,
  18908061120822251169928776445949876003629647649078497960370,
  104067290512982696845557698378547749797923987678526785454162,
  102502582447132882205926487722290251504288785965319481983058,
  24355417356531662223919944928232072836739119707441118935298,
  24022599059192905606608329741155309706186841559872072939778,
  18908061120822251169906298242400123399713933444420722867378,
  17802158312079299540625279542913460169610033484788278869170,
  102245115900451239321854917748934314641755247044199507296338,
  92459219700347415389846333536900946655740236839163839643762,
  102245115900451239321815867964877175269732328883047333101650,
  102013299759785932662208873766988488729918282356505893142610,
  89078310611762399276686304499232035138648223133430620094578,
  120711131027,
  6757,
  6773,
  52285768168189963802446030777729667274599497570032832797698,
  28234855172641391726265941611221271205314214430839098104834,
  48576789049089708898828644902358865356744400039068064060594,
  48576789050579047833358900363820082059719367032917363803954,
  28743290314294312253779688050869918550371241913352038683826,
  127471057317566749746046894559669828160965556162266863352002,
  28234855172641391726191064705027711873475625530252672892930,
  28234855175421062710500186457369139386888111393140549615618,
  28743290314294312253779688050874875880559649979263824691250,
  28743290314294312253741314411365488642448500981997724938674,
  27637680647703769907644017334167832313527551530691020894642,
  127471057317566749746046894559787577691559392930867217170498,
  102329324023100271380346075191194491845248671548332792930498,
  145508261572563666431757769664647396331903563137979865104466,
  108955584252669689570500183688700674134369390259398454018130,
  28234855175421062710500186457383116611779398578610251070466,
  27635438401490095781795130848936458813065864186467142318338,
  27637680647703769907495874360892640467105160507955449128242,
  27637680648878221405143875140112783038509343557043728230450,
  22666956533195879550829164528887320127644098238652091426098,
  102329324023100271380346075191234328666359616601057300892738,
  100195082659294165066392223163487945015518316785835138665538,
  27635438401490095781795130848958668813350955799790461744770,
  27635438401490095781787307548349962696630595664060086222850,
  27635438402670357843131528599541928375272138054935020306434,
  22871340593416968335381267447161344560057085216370160137858,
  22666956533195879550829164528898355474061613338831154577458,
  22666956533195879550798652898976402922107355391766584137138,
  22666956533674191073441607677970613158429188098773917930930,
  21457759746618245052324651081406515618022541850965706801202,
  100195082659294165066392223163530866259745226791033407575490,
  98942102931091871971779568005775931340017573514406671979970,
  108955584252669689570374381820027519008389924284722317361234,
  106723847400758679573941729996333284907636434506778863992914,
  22871340593416968335381267447198915332366660725554567211522,
  22871340593416968335304278848070676608687717768872071266306,
  1,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782337954383368012510890295242785355202594,
  156977755845178688011689782014939185096781408816749948698658,
  156977755845178688011689782015277691202321737755242142021410,
  156977755846902156110862537470603886207779273316111846913826,
  149667786164114009517207604624138774360164751052039880966178,
  33,
  65970697827,
  10889035743360790166024401303189587418600,
  36819895683,
  63785418436,
  63785418452,
  34187939828,
  199340685916441895363078842320086995739640821204520882143250,
  178755073276374488852967373997582952944966589697351995097106,
  93222493392199973538696495185441904315926137301674059890754,
  93222493400906658747043605928560316273388899172687795978306,
  52285768168189963802528786264214053365105675527706374252034,
  33094166563187248135291838231942638988634534355343620908546,
  178755073276374488852794197480536863628193748130934955861138,
  53531145094722782953951396841486901290980143570112059705778,
  53531145099048173555823099024483803457564027253027711650226,
  33161467665630547943970510056627621513194615998654368676402,
  93222493400906658747043605928570297618308897624288409944130,
  93222493400906658746874804205581258344670826786742366248514,
  93222493402403383801460784720715272318078477597947073658946,
  93222493392199973532861060925013149441298273559707334694994,
  93222493399962074091164315785668224469285223015417174513746,
  200867255567252138004090720646448014798118444873413195953506,
  166612578320768339623677020236527187506580432771548052944226,
  1797686764294222471013068377754909328696,
  9032085968939414603248566075486909905256,
  20983671106839183856,
  87699803587,
  6789,
  6805,
  52285768168189963802528786263813475561019227248598329390210,
  52285768168189963802446030777303835359596419419774751080450,
  34187939828,
  199340685916441895363078842320034908245130926657976341102610,
  182849484751757412884638625784492816816313515043775068504082,
  93222493392199973538696495185449267635173725935100034547778,
  93222493401267644263395229498129214159335977681318567739458,
  52285768168189963802446030777655170292865143153841737721474,
  52285768171545960480133512521104640306712561544793617229442,
  35802917910297055794495678384401903101619248404078629643906,
  182849484751757412884638625784542225815250264552131656679442,
  182849484751757412884577173014251348981750160082457698762770,
  178932145540989833429252942905367277181862809505763300474898,
  53531145094722782953867541216797949419163590753121854851122,
  53531145097624716859048604827030256718583487182466083695794,
  31100364799746577141691774767355766499331634400441307531314,
  93222493401267644263204073061041294114945254059973848620354,
  93222493402435480018296986308329858834273789678452886995010,
  145508261572563666432565494722711218059444686929885305687122,
  106368781915040236177692725024139275459286778596853446189266,
  200867255567252138004090720646407560964448781785820613417442,
  200867255567490973801985970680518733033233428870262662844898,
  180923403308920385426292516156311011773942691715047222778338,
  1685954154048847449805702203088401940024,
  23797168804603919616,
  87699803587,
  6821,
  6837,
  52285768168189963802528786264167492722892357215189715719810,
  37151924045186437067663475428432651803355631437515152496258,
  53531145094722782953952581749997151423253866115154464390706,
  53531145096004831017344624334342378210887902299417694420402,
  33115559581140048212681035191253802794316271005712169221682,
  37151924045186437067663475428474121432268961368833877079554,
  33581482747467110005181454289907097641092239030779080865282,
  33115559581140048212665273446797070630106435661476288183858,
  145508261572563666437921402995668869972476553899806991266882,
  120579346113446555253202157867604939806671985266083587109954,
  132632670839644104604810035504613347714726548827309019758674,
  33581482747467110005181454289917023014157421552262038292866,
  32620063663214324676271798195367288994929310680899312028034,
  122589307913367647719988313603423754578785884112441332203602,
  99931459549239274733713043326724786598848598937980614213746,
  40352069492,
  199340685916441895363078842319967855217067851868635331035154,
  189843060515991153745271163145223135417065743499489158627346,
  120579346113446555253202157868263357250662561364298172465218,
  120579346114387796533711952792460396754881280440024105484354,
  24686186697343549312,
  33115559581140048212665273446824825803120906195579820834866,
  30230021444962709225324344762529273871537618807716057186354,
  32620063663214324676271798195394258944650925857507520220802,
  29746848347626331127270442391393194948436697744968033701506,
  112545945174163400413522165232305820030529445914082765963346,
  52508552276,
  4160156106973201026551187472858946207832,
  200867255566968107783427814096670864218535781228656948412450,
  181386488216442906458540198978567488475032954962827328618530,
  120579346113446555252522672999673975700117505168153270290754,
  107441904621715401299567213262133282351956363510053110024514,
  119968611428,
  6853,
  6869,
  29746848347626331127187686904883554747013889916121015910402,
  29746848348643925193856952572383153693148130635530532972162,
  27409163150838213518355544664847784630589268108692089208834,
  120579346113446555252423735811275554924824246963176255237442,
  107441904621715401299468276073734861576661757297224949696834]

noncomputable def skel_14 : List ℕ := [
  112545945182499810799650537267561748002885245617347057680466,
  27409163150838213518355544664857571976081300175358136569730,
  27409163150838213518345625025098256431601443648879420506114,
  27409163152441133894000292015909920352564978561845359169410,
  26107613305249383606765303763220889213938713106666764632066,
  30230021444962709225216541788092133689137902144724655992754,
  30230021446314150935581824584916061075001298333192874422194,
  27570781755980605010206620634939151936855375149841978457778,
  107441904621715401299112958376857145733550265653077771026498,
  102502582447132882211371005594242211497055247865622042771522,
  112545945182499810799539631013466815501998915730765877608530,
  107336661160069072145547740651132238622745208658508780666962,
  26107613305249383606765303763239277679287657564058112240514,
  26107613305249383606708775653271010687580924953347240230914,
  26107613305325074208826736121058685817929963072562323431554,
  23398459008031831449322238451137410774462815436106972277634,
  27570781755980605010206620634951108642946713773583510798386,
  27570781755980605010167390205612834347321845972581237620402,
  27570781756070478973343902081478772841110442779626544523698,
  25982316267893051489296666444867273001332535187712751173682,
  102502582447132882211221864361331147122712673097390557239746,
  100713408494804304080823229552722530990207463417071710771650,
  23398459008031831449322238451171354167329072387684087335938,
  23398459008031831449318294921989706569279622003804738682882,
  23398459009838378448471884192782540141186075357882329041922,
  21354865168833350532872190157849746171343870401050916077058,
  25982316267893051489033976778503413224963559786106359948978,
  25982316270619905161922955180419786261996966563018551109298,
  22077996911494560097805270998830100109005098137398589104306,
  49,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782333605997008266421964612025043312967714,
  156925924496359651346349750794421183689951854801446026346530,
  52285768551865706995218541931442441947712761743529385918546,
  52285768552128946908012287905730555791928892058464545669202,
  52285768552128946907923568579501057853338036176357362237522,
  52285768552399067123284776841589815346384675526013089742930,
  52285768552399067123251876461017997520667800210002696732754,
  52285768552493780870810185072667129144952873623499466342482,
  63785418436,
  34187939828,
  199340685916441895363078842320034908245130926657976341102610,
  182849484751757412884638625784492816816313515043775068504082,
  93222493392199973538696495185441904315926137301674059890754,
  93222493400906658747043605928560316273388899172687795978306,
  52285768552570677194077727034028640196578066589530474938450,
  52285768168189963805363203436471067887439087542644513720322,
  52285768168189963804610677139286036510533025694025921114242,
  52285768178646082584085937182688356012556772824726674372354,
  51333713929204789735187196475367521465422422042110710094210,
  182849484751757412884638625784548702564492017423126288662546,
  182849484751757412884577173014257825730993248215216508895250,
  178477779507416264796662619549061204614268484338926410006546,
  200867255567252138004090720646529347306137737183603251234914,
  200867255567252138003772057066757230716184561827386639323362,
  200867255568012767160496242211695535400931930449689684008290,
  156484301261530590938524211543963920638258181098806212890850,
  2691733209737707952796835494074017125896,
  8483030969381381442751130524726865917416,
  36926142203865240976,
  87699803587,
  99931459558592885221342050596404394193013259376199797099890,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652905591812914,
  119551266355,
  6885,
  6901,
  5053601493069933357851114566989762317768,
  52285768168189963804584962430864263057452747114908946764162,
  52285768178649046884482051377819597200840345851789319272578,
  200867255567252138003772057066553403357922231290576376500450,
  157022679178798654962195822576146163846284660830612997345506,
  2834417172468237647172420660071820887432,
  8512216494778318328366362457785526359272,
  52285768178649046883876304751640180697204566131388434479618,
  52285768178649046883150666530489361483482671495566878300802,
  1,
  34187939828,
  145508261572563666438400928983096804275601990378422131490882,
  138473091050819016529416274309299095409757769632285361963074,
  52285768552570677194077727034028640196578066589530474938450,
  6816877375133186027667651714020200618824,
  52285768168189963805363203436332644820901009839105224894978,
  52285768168189963804610677139147613444015875249286713487490,
  52285768178676122297654359454243308084920555395156918078338,
  200867255567252138004090720646350199866251855415864747826786,
  200867255567252138003772057066578083276298209041520709406946,
  156903448893096099615762004934641641810574568009604538972770,
  2819185813024108735231318872142975022472,
  8505753008039079434119846279455706998120,
  52004799189088521867171387888900842444760639013038691566722,
  52004799189088521866475710863498947081945042385762254317058,
  1,
  87699803587,
  99931459558592885221342050596404394193013259376199797099890,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652898719865266,
  119551266355,
  6917,
  6933,
  7660412446520161138247701681893486415304,
  52285768168189963804558426781979323946000328539516172437762,
  52285768178662614927882388148510733024916836033153730808066,
  200867255567252138003772057066553403357922231290576376500450,
  157022679178798654962195822576146163846284660830612997345506,
  2834417172468973172280122058185367553416,
  8512216494778318328366362457785526359272,
  52285768178662614927297860096962432136287488567066004966146,
  52285768178662614926571603008788581500971852478636737867138,
  52285768180346389005975262931326542627262566494015729610114,
  45186163442095618195021778025803184744554446822060482775810,
  1,
  25921398915,
  2699693324773568167028922214711891730824,
  145508261560389937336301599285586790621242687287693167453890,
  51937353670269983722010661930309366002077748940912009307842,
  51937353670983390136097956197262879013832298928864723753794,
  145508261560389937332472674509651107376841024305743950718674,
  145508261562778792853246274099411550255023468531400255416018,
  200867255566968107788064374860111493001641566944900154813666,
  156669670551740495368836571608659438776249382060257347650274,
  99931459559168019175092721141458187555050732764665625968754,
  7687742110645824945370271996680078508504,
  49800551839600054413499743010996004549415335468618710625794,
  42697961428884413047592718161801587226755895546952234151426,
  200867255566968107783631894850445563116164868297723891675554,
  200867255567564092585694047801095705788284410682991354311074,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652898719865266,
  51937353670983390135865799477633465227026048920436190111426,
  66031603284,
  156669670551740495368793847047489104992756122165359500077410,
  119551266355,
  2579074930110770280610048022943599893304,
  45280804009053721396201113209228118672751192197589479981106,
  120426987556,
  9541208940245513632291270731927908715688,
  156669670551740495368076905710611030776946987533400181973218,
  156669670551782007639034111909147396313456175691881260654818,
  99931459559168019174660296882957978150004794686281775212274,
  120711131027,
  6949,
  6965,
  200867255573352964799688060939175343345896355531994213384226,
  96505296204304668152871069128988575620306718840897071480914,
  96505296210427759109254703636810236791864220242850730737746,
  156669670551740495368256365129962452875254819070478810938594,
  120711131027,
  6981,
  6997,
  46413871760421755618087215730610552517584798128150818062386,
  120426987556,
  9541208940245513632291270731927908715688,
  156669670551740495368082716915057416233472669568128842552162,
  156669670551779967033741971629816084605136010898999461892962,
  99931459559168019174660296882957978150004794686281775212274,
  120711131027,
  7013,
  7029,
  200867255573352964799688060939175343345896355531994213384226,
  96505296204304668152871069128988575620306718840897071480914,
  96505296210427759109254703636810236791864220242850730737746,
  156669670551740495368306509523908452134736921167892923833314,
  120711131027,
  7045,
  7061,
  119551266355,
  2579074930110770280610048022943599893304,
  45280804009053721396201113209228118672751192197589479981106,
  120426987556,
  9541208940245513632291270731927908715688,
  156669670551740495368076905710611030776946987533400181973218,
  156669670551782007639034111909147396313456175691881260654818,
  99931459559168019174660296882957978150004794686281775212274,
  120711131027,
  7077,
  7093,
  120711131027,
  7109,
  7125,
  46413871760421755618087215730610552517584798128150818062386,
  120426987556,
  9541208940245513632291270731927908715688,
  156669670551740495368082716915057416233472669568128842552162,
  156669670551779967033741971629816084605136010898999461892962,
  99931459559168019174660296882957978150004794686281775212274,
  120711131027,
  7141,
  7157,
  120711131027,
  7173,
  7189,
  142676033578848351911276183875731282262982987025667585998930,
  31168680772,
  2469437300688421095677157643208943531592,
  200867255566968107788064374860111493001641566944900154813666,
  156775064228533797223629811030032861254205385551572612752866,
  99931459559168019175092721141458187555050732764665625968754,
  200867255566968107783631894850443878430811570483272395155362,
  200867255567554039697229093770990630734992671345530746857378,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652905591812914,
  142676033580527324927709143729915684683017982997580109316178,
  65283502932,
  49258334467,
  45553077891871443893400454744918687540182947372572063900610,
  45553077892479781958062161718505417977555094660857576629186,
  156775064228533797223032545493254869619011843962512292592098,
  150427111325708038804344697320288679442011513615836533111266,
  8154670045002574232649981292172733380200,
  199340685916441895362645340446844234909391297125857746118290,
  200867255567554039697229093771169622494984366609247442627362,
  200867255569205293279385566753710205926984493638797027765026,
  193327571689098662429347823594512298759659846770828974751778,
  10480308661333393589955634505813519762984,
  95411946314258960835232758106542033527366098794564095574098,
  95411946317676827794431269520528815112953024020748804554834,
  52285768168189963802446030777652389343189412531279641968642,
  36035974710500289430578842274078092199847973712207772909570,
  45553077892479781957973786503637255593202524692919465092034,
  45553077892581401706223907272359791620368460388272131613634,
  45553077892581401706223907272375955239557305066107373561794,
  45553077892581401706136717635337559908114833504714595917378,
  95411946317676827794431269520965743018951124720595589559250,
  95411946320727470298915867662406282157521008856961355087954,
  150427111325708038804256934755897648406806736971180937654754,
  150427111325708038804068204338387240346097658204722672307042,
  150172015358066172841824407433088926618083098597117313050338,
  193327571689098662429318199289611615536184133625637499481122,
  193327571689098662429046311286821174879492148507470446198818,
  193327571690476178850173546355952109671020720376631209405474,
  175944335775782684811623683183743821951658682059229054894114,
  9537961554231132351517386218727755953960,
  175944335775782684811582468384375528606652157042413480328482,
  175944335776073297408198549858645684552441671678041974783266,
  45553077892581401705995863003976573063903610437245726031298,
  95411946320727470298717614846269850872260635838914941157458,
  95411946322426488723266332050810107917780644811302844235858,
  150172015358066172841148903606656172063566507533350681763298,
  150172015358116395164683425751093870260603305673854095252962,
  36035974711463620731667498893380029239238689821116988391426,
  199340685916441895361434704693849940932388160417246769737618,
  175944335776073297408198549858647965108358961225761390373794,
  175944335776073297408033432293386561934946598441734903955490,
  175944335776967588563805159783290690375851844366674926545826,
  170806750172013107937057845865256380879165877757271406018594,
  45553077892581401705647764820656072231068692493067513867842,
  45553077892625071094585356232300024791889312116594654424642,
  95411946322426488722973775491760776468553462783554611052626,
  95411946324148716038301861920013860286498434020451228319826,
  150172015358116395164683425751124503283589824672311469557730,
  150172015358116395164643800402988836286592859596211482873186,
  150172015358206018244436828809344432503438804005998539656546,
  149685766795026220049805348870330442751259110127697956849634,
  99931459559168019173553825987742988544430850608335960583794,
  99931459561334241215385624392826928196287375591650996956786,
  10280700929622638261037382828816970505624,
  9259452480584270990236805273605309898408,
  73786976302162895312,
  2657585470549643016424812615147761076488,
  95411946314258960833712375590356905154895466729060545069138,
  52285768553544680011073366414762920951293240259640505139282,
  156775064228533797223391242422114240263279312092586630564578,
  154792397000105296042756689775308576230867209257505402243810,
  35856328316260165504,
  52285768168189963802446030777652389343189412531279641968642,
  52285768169767334623754485112803955030870517208292819730434,
  36035974712077660251887296609229657887403268958691065331714,
  36035974712077660251863402632642341585936951964052056178690,
  142676033591531852744070927388011475778474643011358699138514,
  142676033591531852743774430595672057324616297352881787371602,
  111952332328218102798984126817007620196776521253447268302930,
  156775064228533797223629811030049650010805676195755257118818,
  156775064228533797222732622048676931783082639637401962802274,
  150175928347473923305332505479295106469033971554911914290274,
  36035974712077660251701839154015786295085670044221921296386,
  36035974714831467772542393152648324465983652964787912966146,
  199340685916441895362100888661798974328215064796354770160914,
  200867255567554039697229093771200239457505204769809707740450,
  200867255569630183976691442947321210839072331874107685514530,
  45553077891871443893027281945947841842145081081473566503106,
  45553077892419262874845046782182996490935331366058914214082,
  150175928347473923305108017802408158226569666557556096162530,
  10632225349409050357812775128168814304664,
  45553077892419262874735485758905026187106774154820483618370,
  45553077892545684405469380953330445828012025675675292472898,
  119551266355,
  2579074930110770280610048022943599893304,
  45280804009053721396201113209228118672751192197589479981106,
  99931459559168019173871915189957539322725847758410995494642,
  99931459559471570601873583979542241639622682285843952749426,
  196129939954555866418662103383735895485111397341306293332370,
  99931459559471570601835980169030565802487611623930128118770,
  99931459559858474854401595194177486994603922057167311470706,
  10536657190940253746873217112135059070360,
  15491191476,
  7205,
  7221,
  52285768542334382966901381857705824109205246795274232754482]

noncomputable def skel_15 : List ℕ := [
  41450778507240324465661955741307119613210213166992435147058,
  45553077892545684405469380953350892159003630681102322956738,
  45553077892545684405369562230583867871157388448883899893442,
  45553077892578995315943150997179193707400111664823167878850,
  99931459559168019173820722073740573649976050344799740166002,
  99931459559663402831592154328232219268186540149132854361970,
  196129939954555866418656926410237816216319872137125354478866,
  41450778507240324465548745871976633166567451333301004665778,
  39757995942835718563033936376386882971669534423528262861746,
  111952332328218102798984126817024986376108577702849314727250,
  111033081377798584178259457705109160845991111343503224864850,
  99931459560966675977676042160193389262119937305413802786930,
  10534215422071684527748103094177936661912,
  200867255569630183976645610999305139997610303769175033643042,
  191502680040220179566555136449724470148559329051879162249250,
  111033081377798584178259457705116865608931676477935662391378,
  110466643189549766396900871369219313487180746310230049030226,
  99931459560966675977643925410799018122287226653417868069234,
  110466643189549766396900871369222833484922398758739599920338,
  150136137340207768761195877440339923440852724698652898647010,
  14168620340,
  7237,
  7253,
  65970697812,
  65364736708,
  34187939828,
  7269,
  7285,
  34187939828,
  7301,
  7317,
  52285768168189963802446030777652389343189412531279641968642,
  52285768170044563985658298396861296853735157872458702258178,
  36035974712354889613791109893286999710264410496370783289346,
  36035974712354889613758025044199836672603833924547772416002,
  142676033591765693044236093479928675026127094927157094252626,
  132632670852561445737769945108810740477900171519206512132178,
  145508261561464765744464771322872683316459949052802115829826,
  132632670840718933016802132318078587798364217713333935013954,
  65970697844,
  32985348980,
  7333,
  7349,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652912463760690,
  36666238916,
  7365,
  7381,
  53531145094722782956249468843814230407833981793060889034802,
  52285768542334382967211796388479274738124616652926207655986,
  115696935700,
  65970697795,
  73653535203,
  36819895683,
  52285768542334382966149890135481091006549190673627724080818,
  48477664162039377740610192409336222605058665499062756402866,
  63785418436,
  5053601493032336964155534649901022895560,
  63785418452,
  102907416564,
  90270309652,
  7397,
  7413,
  90270309652,
  7429,
  7445,
  52285768168189963802446030777193491949339510448136233418754,
  102907416564,
  90270309652,
  7461,
  7477,
  90270309652,
  7493,
  7509,
  7821887727088554949784060836485143125448,
  52285768168189963802528786264237898548537408274424736476162,
  30638321506862188463948351752932351884683867871313824541698,
  48477664162039377739373826381377531317129874095496389719858,
  48477664163056971806043092048877130263264114814846995372466,
  30600837288029938694956267155126944773894905066254174254898,
  30600837288029938694956267155138099371990087994327726817330,
  30600837288029938694946347515378783827507766406211291313970,
  30600837289300543514233822210204016806459052542707967721522,
  29337607500591033161036307366131745492474077658280229336882,
  144288361074892275642990188005126062835472981583080655716162,
  113012758256447203615038025638866288176460463067789105856322,
  112545945174163400413522165232305820030529445914082765963346,
  30638321506862188463948351752954724931755330283442125011202,
  28024307084410838733540763216656364218537913925122297297154,
  29337607500591033161036307366141742744804301275417421021234,
  29337607500591033161003782483960122124161818914496667399602,
  29337607501325744452636835490915506649611748906060709101618,
  28365746420478714472323877856526725272103164878049579316658,
  28024307084410838733540763216675768573531752749135072911618,
  25441612291287097293253579277458157953517638307787410563330,
  28365746420478714472323877856530034361926412012716109594674,
  102502582434959153107056016861187885482273007715724199723090,
  28365746420478714472275235729957353572420738572112428191410,
  28365746420764662859321815931221432658195559775459602333746,
  27650459552159587006994689828377124889459661330221083840178,
  25441612291287097293253579277462987727864977581646931294594,
  24742091120216446935241273493717815635127359050676290713986,
  27650459552159587006994689828379237690515617580879548776498,
  27650459552159587006976757369175879507980073571267485814450,
  27650459552281874188620331222295450378739355814758396723250,
  27379980075629751312498435934296495613601475947611765264050,
  24742091120216446935241273493724885464015847540743049576450,
  23669746446860918198873520228785632556569739467850355048450,
  27379980075629751312490233423616634823306975319982931103410,
  102907416564,
  90270309652,
  7151950762933212205364352068164646418456,
  200867255566968107786632911928551676366902196383090831523938,
  200867255572218058276044478470834516087297993004729474482274,
  150399357655512195841477382465123987499562615098553539756146,
  150399357655512195840007016715822427408774121612949752476274,
  113,
  27379980075629751312490233423635769212551556131231167938610,
  27379980076655780984479987026379640630499964941267430801458,
  113012758256447203615038025638997333272618813213304490767170,
  150399357655512195841477382464903759886267850299351215636594,
  110197821360798998515003145792256594072749089172046867333234,
  23669746446860918198873520228819783428851352642928980324482,
  17339220255718431493637865881209328975972116490946459791490,
  169091260961205556438888010534105750117212134381470609309714,
  169091260965082485065564991177183387606368571403288727624082,
  27379980076655780984479987026381120199865948328736422101042,
  27379980076655780984412843671133770825968573143555891344306,
  27379980077220138974169183610156883518520045479311290925106,
  25031318791661836442102045808197199259319350777127827223474,
  110619863746934098907609702393364591078166425582470000384450,
  110197821360798998515003145792279554013162074540516822745202,
  108909906458674576252100470342498344827185245400260885348466,
  17339220255718431493637865881227165972807924396843079523202,
  12618809232495665784618508833204905467444976195059075210114,
  25031318791661836442102045808212303262249788507284861616178,
  25031318791661836442032389259590965409868975566419341726130,
  25031318792336682341415132058085610412492797128109652443186,
  22151798956213688631230239309118482870022027763478756446642,
  49,
  169091260952553323900904840076550987193400785617398016245778,
  112545945186697238470644039248696778742717835105997305151506,
  27379980075709410445462244127080666875340576854766837039154,
  112545945186697238470644039248757798987745526783591369932818,
  107719204377344440815541498300782543232557398954009658654738,
  27379980075709410445462244127082132324705200883846086656050,
  200867255566968107786632911928044616126250123602403989756386,
  107415074725777782495564160782980153004245808514178037579794,
  49072578388,
  3887930209379968335044391510228093370456,
  200867255566968107783299700479515904082456362990155417518114,
  176306042134254248336399370060848899700290956478804748402722,
  113012758256447203615038025639066904084628402863295410198978,
  97992916686249565080104234592362032283467408786794574502338,
  71719653549287692063183555765645300483142419038147794960466,
  23669746446860918198873520228817977851036106136151656993154,
  23669746450706627132512989941781288357281277741145153573250,
  23669746450706627132512989941782737408232983796881104568322,
  27379980075709410445316091476802551618527347016788119217842,
  27379980076510437009962128152640638346955032548563108068658,
  22379844280965976514021446145180361134300516317055643641522,
  71719653549287692062235410982389184108759455361929079423058,
  52285768552277132005985740652716126496948020188647012696146,
  23669746450706627132512989941799718237664264194665612195458,
  23669746451351225860418363981573599166572378236447558314114,
  20808701866646190546675301109608591318330813396449838904962,
  107415074725777782495564160783189657015337199275751038255122,
  97909370986100818749024732524012145247381452233324439273490,
  176306042134254248335443602042672407629369194195268076044322,
  157049352308300725835152762648156921692282128764907219320866,
  22379844280965976514021446145202418925754807060833708802098,
  22379844280965976513951691520989442615857412413579038570290,
  49,
  23669746446860918198873520228809820484757992118028313604482,
  23669746446860918198790764742300180283215624581697893302274,
  23669746451105249163469531312347712625564316995989630660994,
  15078959011679663960660506874684891156321330906381162643458,
  1,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782337954383368012510890295242785355202594,
  156977755845178688011689782014939185096781408816749948698658,
  52285768551865706995114304949414586990940355855638901817426,
  52285768552444096073653387579604824748223281171014835241042,
  52285768552513954290447501869478891791823927431015123910738,
  63785418436,
  5053601493032336964155534649901022895560,
  102907416564,
  90270309652,
  7151950762933212205364352068164646418456,
  200867255566968107786632911928551676366902196383090831523938,
  200867255572218058276044478470834516087297993004729474482274,
  150399357655512195841477382465123987499562615098553539756146,
  150399357655512195840007016715822427408774121612949752476274,
  113,
  119551266355,
  7525,
  7541,
  90270309652,
  7151950762933212205364352068164646418456,
  200867255566968107786632911928044616126250123602403989756386,
  119551266355,
  7557,
  7573,
  52285768542334382967211796388519696705517959003988025147442,
  52285768546529472144246488707465785249323094077844183685554,
  54707582723,
  7589,
  7605,
  7821887727088554949784060836485143125448,
  102907416564,
  90270309652,
  7151950762933212205364352068164646418456,
  200867255566968107786632911928551676366902196383090831523938,
  200867255572218058276044478470834516087297993004729474482274,
  150399357655512195841477382465123987499562615098553539756146,
  150399357655512195840007016715822427408774121612949752476274,
  113,
  119551266355,
  7621,
  7637,
  90270309652,
  7151950762933212205364352068164646418456,
  200867255566968107786632911928044616126338667974177697929698,
  119551266355,
  7653,
  7669,
  52285768542334382967211796388573948812441636185579766939698,
  52285768548616984402798360732307899863451179871103416985010,
  52285768168189963805363203436319590230453235806500262877570,
  17887687172,
  7685,
  7701,
  36819895683,
  52285768542334382966149890135481091006549190673627724080818,
  48477664162039377740610192409336222605058665499062756402866,
  63785418436,
  5053601493032336964155534649901022895560,
  63785418452,
  102907416564,
  90270309652,
  7717,
  7733,
  90270309652,
  7749,
  7765,
  52285768168189963802446030777193491949339510448136233418754,
  102907416564,
  90270309652,
  7781,
  7797,
  90270309652,
  7813,
  7829,
  7821887727088554949784060836485143125448,
  52285768168189963802528786264237898548537408274424736476162,
  30638321506862188463948351752932351884683867871313824541698,
  48477664162039377739373826381377531317129874095496389719858,
  48477664163056971806043092048877130263264114814846995372466,
  30600837288029938694956267155126944773894905066254174254898,
  30600837288029938694956267155143448273729722311673357795378,
  30600837288029938694946347515384132729241384298734069217074,
  30600837289777213797853679660276630226941942100440020680754,
  28702498284910234164299439185657463902350401325110606165810,
  144288361074892275642990188005126062835472981583080655716162,
  113012758256447203615038025638866288176460463067789105856322,
  112545945174163400413522165232305820030529445914082765963346,
  30638321506862188463948351752962950040380188003514025090946,
  26970485365886710874286089997000395973405141288876577234818,
  28702498284910234164299439185663398892389917273500539682866,
  28702498284910234164256280418668270133809922933971598113202,
  28702498285177822722363739864468983443213295266469488099378,
  26970485365886710874286089997011575219774122392817452769538,
  25441612291287097293253579277458157953517638307787410563330,
  102502582434959153107056016861187885482273007715724199723090,
  28702498285177822722325160814856335222685852156412506590898,
  28702498285401643280387354096413891993014001167795885178930,
  27905976245148214412032662026186175287335392114211110440626,
  25441612291287097293253579277462987727864977581646931294594,
  24742091120216446935241273493717815635127359050676290713986,
  27905976245148214412032662026188505015017393298566417481778,
  27905976245148214412018728416438988390345841259422722739890,
  27905976245243030995630579471059286354267986169182367514674,
  27611349861922953138788569593513150484540591465381301505714,
  102907416564,
  90270309652,
  7151950762933212205364352068164646418456,
  49072578388,
  7845,
  7861,
  27611349861922953138788569593521569987149789123304872738866,
  27611349861922953138782344942296618893019094285490727866034,
  27611349862405431242061415813887937150583388980069588271154,
  26508597910888407855705364111346866285777441473688558554802,
  113012758256447203615038025638955175368234294840775709177410,
  150399357655512195841477382464903877676255012213330062344306,
  110190912409954850686961533185761751508882563674739033768050,
  24742091120216446935241273493737658204480159004851517611266,
  21560959998612138727809905051636047838894777707600372129026,
  26508597910888407855705364111367619421974212360171344101426]

noncomputable def skel_16 : List ℕ := [
  26508597911640137098625045038947025129122503536960446922802,
  113012758256447203615038025639032760671399342995180272702146,
  110619863746934098907609702393400018476943855665692714572226,
  110190912409954850686961533185801767352545395916978786402418,
  108019983753911704326415978214874777184989371762710140682354,
  21560959998612138727809905051672251556943059697541018837122,
  13542137234650735086712692326844979576917759341370468753538,
  26508597911640137098545307108490987412131615301065966546738,
  26508597912242594299896046879586850916811152780932056875058,
  24192560336384870774652391804239931497555416533125692845874,
  92459219695754905800589868490069950934016569517365633482834,
  13542137234650735086712692326860561365138374502368358782082,
  7561436262491982882333845510880735003528208879831939110018,
  24192560336384870774652391804251419095704062369561208422450,
  24192560336384870774570096769004600994365419715137491839794,
  49,
  169091260952553323900904840076550987193400785617398016245778,
  112545945186697238470644039248696778742717835105997305151506,
  27611349861922953138788569593515462120837594581828489969714,
  27611349862002007451159356085587026663012243470181285756978,
  27314637997689550086383632969190955289526651045670920310450,
  24742091120216446935241273493724885464015847540743049576450,
  23669746446860918198873520228785632556569739467850355048450,
  112545945186697238470644039248757827378612816008069186060306,
  107717234881121999888063373706360960483887928158287481012242,
  27314637997689550086372070575948201581768071436130301169330,
  27314637997769728974798093126923850715298054832042822074418,
  107380352440030153495916817712501379913513600784986940637202,
  49072578388,
  3887930209379968335044391510228093370456,
  200867255566968107783300087214361021710682211017463122886690,
  176319453715103339804177274693041485586084186664943946301474,
  113012758256447203615038025639066658767134361553667584046018,
  97997697877781968691852516163811970999434662366630221067202,
  71719653549287692063183555765645300483142419038147794960466,
  23669746446860918198873520228817840621427324174308975359618,
  23669746450702537210688493798201092135590851870815339984514,
  176319453715103339804177274693092626694976907684051651919906,
  200867255566968107789076412742617696904287844172896382484578,
  23669746450702537210688493798202604638619778015926799040514,
  27314637997769728974651416947087580552078511476441544082226,
  27314637998542810179307402731082170273417497928488307543090,
  22520746507975343027850021776139936105233414267369163801394,
  71719653549287692062235410982389184108759455361929079423058,
  52285768552277132005985740652716126496948020188647012696146,
  23669746450702537210688493798219347689815096202770316363522,
  23669746451340224885389471638825518711656210606543057093250,
  20852073623064883419591488230545772512911204574898805114626,
  107380352440030153495916817712712039501850451428261761122322,
  97875407839379658716294774484325076556485906148940364906514,
  176319453715103339804177274693151328494194019025716928904610,
  176319453715103339803217175518522048636214779046432167952418,
  176319453716770919882890693074728895673118333510091216321954,
  156272728953575517150468463904890538156116699440413080027170,
  22520746507975343027850021776162617095586757591194191003698,
  22520746507975343027781993742773175643263186824172235985330,
  49,
  23669746446860918198873520228809689387142071977059026930434,
  23669746446860918198790764742300049185599693637477115887618,
  23669746451100404152350578670949589599905864993417845476098,
  15113401250324709150895322786492663848975174411258993573890,
  1,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782337954383368012510890295242785355202594,
  156977755845178688011689782014939185096781408816749948698658,
  52285768551865706995144112698593654415428589850222812725330,
  52285768552357029391033120358626387780820372079314636636242,
  156977755845178688011689782015214340207329225592080680615970,
  156977755846287301263202561444662417488116728898743384932386,
  152685370341240633408598199543136926009478250360091531280418,
  33,
  65970697827,
  10889035743360790166024401303189587418600,
  36819895683,
  63785418436,
  63785418452,
  102907416564,
  169091260952553323900332070711078495451231992011584405851922,
  169091260965082485064992221811739193351006750772801844629266,
  87699803587,
  7877,
  7893,
  90270309652,
  7909,
  7925,
  52285768168189963802528786263784515313275008865578958559618,
  52285768168189963802446030777274875111852201036756950188034,
  102907416564,
  169091260952553323900332070711078495451231992011584405851922,
  169091260965082485064992221811739193351006750772801844629266,
  87699803587,
  7941,
  7957,
  90270309652,
  7973,
  7989,
  52285768168189963802528786264230940174581465232289494701826,
  31386594631110006176200461861256809051316734950595592689410,
  52285768542334382964916958436669742839540769350359031047346,
  52285768543351977031586224104169341785675010069709593352626,
  30688417013666141640263539831958698142300986683104762356914,
  30688417013666141640263539831974537911165025531882857562162,
  30688417013666141640253620192215222366677115345515049739442,
  30688417015358869947972062784625866640409392702466182610994,
  28878256928415372732623677477213566915881521908108862776498,
  145508261572563666437699076105289046760704175745278599695042,
  114891841170493444798727783110889864669297186411055994309314,
  122589307913367647719988313603423754578785884112441332203602,
  31386594631110006176200461861285516905100726641122036034434,
  28101972357083807990158654826578320810143318883485294668674,
  28878256928415372732569283127441628089032564608168423850418,
  28101972357083807990158654826584810184633198968240935407106,
  27278522020550413150416603061390030685408232384284991557122,
  112545945174163400413522165232305820030529445914082765963346,
  27278522020550413150416603061392379488965932364117039181954,
  102907416564,
  169091260952553323900332070711078495451231992011584405851922,
  169091260965082485064992221811739193351006750772801844629266,
  28878256928415372732569283127462920592675295590102343876658,
  28878256929706940949241664062123170319676008044429462994994,
  150399357655512195841477382464900849144711025982947136110706,
  110369574414207192128972413412791280684083058824662210314354,
  27278522020550413150416603061436108883578111009542124932098,
  20127237836114783298853141739941268882861925960791949904898,
  169091260965082485064992221811875049492580723971701996519442,
  169091260965333632485814350487524912240187410215143200522258,
  28878256929706940949241664062126448241757790568703131123762,
  28878256929706940949146169569369332093559796743556461630002,
  28878256930536196903390537641335107146318867966792495530034,
  25624802009059010226032281725378570769466570564347106824754,
  20127237836114783298853141739958858453667047153062407228546,
  16390971242092171975460300361499905259685142050402816412802,
  25624802009059010226032281725393149366622473291973798133810,
  25624802009059010225962263957197975279819262471210256105906,
  25624802009525441941279703830196122151918996037059137765426,
  23642790282119303318574800554482149364899895626753718157746,
  112545945186337129518748566828187423558463477105261429758402,
  92459219695754905800589868490069950934016569517365633482834,
  200867255567252138004090720646450280086877600971409474383330,
  200867255568004734057811565554363943025137892099453128994274,
  110369574414207192128972413412927621269604360233516395397234,
  104136631635108110933335117994944553478223776545156951441522,
  16390971242092171975460300361529978677823801914800955650690,
  5136907842339178247421587147784560195798738110664309666434,
  23642790282119303318574800554498580135583438699894537191474,
  23642790282119303318514503252800413733738632549637198119474,
  49,
  169091260952553323900904840076550987193400785617398016245778,
  112545945186697238470644039248696778742717835105997305151506,
  28878256928415372732557479403948205331873445662258229063986,
  200867255567252138004090720646361267690937866507076301855202,
  52508552276,
  4160156106973201026551187472858946207832,
  200867255566968107783429876016572376249177194113885416718370,
  181481493586366112649981801910569390290847403875662905212962,
  114891841170493444798131014026651741616032185673154891460290,
  105676633072676859239014478132727091062274425679324505026242,
  119968611428,
  8005,
  8021,
  27278522020550413150333847574882739287543124535268794695682,
  27278522021568007217003113242382338233677365254678311757442,
  24256856863574576651115983784210627533182924037117582508034,
  28878256928415372732557479403954933984075351221539740581938,
  28878256928914168752793430570828221153677154235313918312498,
  114891841170493444798034849808729512889815948688479197942466,
  105676633072676859238918313914804862336056840686797666234050,
  112545945182499810799650537267561748002885245617347057680466,
  24256856863574576651115983784228298737176251355577373410178,
  24256856863574576651106064144468983192811988929639113293826,
  24256856865307537811638233172673494037828720102451878761602,
  21371424050784191438485201918721726972354054084692047020930,
  28878256928914168752672918810933914465388691775267143444274,
  28878256929137720743557584475651059694225711638380208636082,
  25043222568912863341430365283894201209792335616972285568818,
  105676633072676859238212196326376596041167290210356481549506,
  97448590059028489772167966169086468135996126511525252097218,
  112545945182499810799354571286164066716933404824696497635410,
  101033605026325490329255329358709368111990518105605767430226,
  21371424050784191438485201918772498877084085383293038654722,
  21371424050784191438421825757437702953514295778383379824642,
  1,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782333605997008266421964612025043312967714,
  156925924496359651346349750794421183689951854801446026346530,
  52285768551865706995144112698593654415428589850222812725330,
  52285768552357029391033120358626387780820372079314636636242,
  52285768552357029390991139928640797571636777313748320780370,
  52285768552478972261324568499385497661308854874111230345298,
  52285768552521999371377985042730924664118985402800238755922,
  63785418436,
  102907416564,
  169091260952553323900332070711078495451231992011584405851922,
  169091260965082485064992221811739193351006750772801844629266,
  87699803587,
  119551266355,
  8037,
  8053,
  5053601493069933357851114566989762317768,
  52285768168189963804584962430864263057452747114908946764162,
  52285768178649046884482051377819597200840345851789319272578,
  200867255567252138003772057066553403357922231290576376500450,
  157022679178798654962195822576146163846284660830612997345506,
  2834417172468237647172420660071820887432,
  8512216494778318328366362457785526359272,
  52285768178649046883876304751661276606233752103751670307458,
  52285768178649046883150666530510457392511857467928970517122,
  1,
  90270309652,
  7151950762933212205364352068164646418456,
  200867255567252138004090720646372639064507787400177237084130,
  87699803587,
  8069,
  8085,
  87699803587,
  8101,
  8117,
  102907416564,
  169091260952553323900332070711078495451231992011584405851922,
  169091260965082485064992221811739193351006750772801844629266,
  87699803587,
  119551266355,
  8133,
  8149,
  7660412446520161138247701681893486415304,
  52285768168189963804556959522044981378684449502816098214274,
  52285768178670137117327271351754449754634950443095149404546,
  200867255567252138003772057066553403357922231290576376500450,
  157022679178798654962195822576146163846284660830612997345506,
  2834417172469380950986940672538877035912,
  8512216494778318328366362457785526359272,
  52285768178670137116741251316048929340608540789916419758722,
  52285768178670137116014633677620759391373651815711065493122,
  1,
  90270309652,
  7151950762933212205364352068164646418456,
  200867255567252138004090720646372639064507787400177237084130,
  87699803587,
  8165,
  8181,
  52285768544191069533228272631475492214423177588611288662066,
  87699803587,
  8197,
  8213,
  25921398915,
  2699693324773568167028922214711891730824,
  145508261560389937336301599285586790621242687287693167453890,
  51937353670269983722010661930309366002077748940912009307842,
  145508261560389937332472674509651107376841024305743950718674,
  145508261562778792853246274099411550255023468531400255416018,
  7687742110645824945370271996680078508504,
  102907416564,
  66031603284,
  90270309652,
  7151950762933212205364352068164646418456,
  200867255566968107789467329110594130785792143835203050143842,
  88366375267,
  8229,
  8245,
  51937353670886865280558983324205840755363399795100294788034,
  49800551839600054413499743010988478150329366934078553849090,
  43113226190428542533270506530243588150532318771544692358402,
  51937353670886865280361285424654960577676803708146978023106,
  87699803619,
  8261,
  8277,
  49800551839600054413499743010927887914534687884249379171202,
  46040339815679203998339478930098052551874513466846304070530,
  90270309652,
  7151950762933212205364352068164646418456,
  200867255566968107789467329110594130785792143835203050143842,
  141813811230312442021698700781639288599049979295097107958098,
  7562953430033884491289570292451517260888,
  88366375267,
  8293,
  8309,
  51937353670903987243915013766564358006122788450666184649154,
  46040339815679203998339478930160739060318037800794887683074,
  42998799357851330622898220538694038436979694158649417661442,
  51937353670903987243711282610746751593422492844919831815874,
  87699803619,
  8325,
  8341,
  66031603284,
  90270309652,
  7151950762933212205364352068164646418456,
  87699803619,
  8357,
  8373,
  52285768542334382967211796388576332877910777819949621575730,
  52285768548689404243472584363997241594908857506278852287794,
  51937353670985450123879527497695455052495811070693288347714,
  49800551839600054413499743010995292114318263822463152971266,
  42737799017130752602042667511712097910748076995558195617282,
  51937353670985450123646623320566122692505236545485956081346,
  52285768548689404243167881085625680034868413886574589116466,
  87699803619,
  8389]

noncomputable def skel_17 : List ℕ := [
  8405,
  49800551839600054413499743010897535026747571794247478253954,
  47255854592469239822241266636757279063770699471342267898242,
  90270309652,
  7151950762933212205364352068164646418456,
  87699803619,
  8421,
  8437,
  47255854592469239822241266636786834421777905845616678352898,
  46074293608789885113290760466202578296891476891916597540866,
  52285768542334382967211796388576332877910777819949621575730,
  52285768548689404243472584363997241594908857506278852287794,
  51937353670927902223328002872956378988565470343145024288450,
  46074293608789885113290760466266062335114910941592671616002,
  42998799357851330622898220538694038436979694158649417661442,
  51937353670927902223115788366074334822715847074677696915138,
  52285768548689404243167881085625680034868413886574589116466,
  87699803619,
  8453,
  8469,
  142676033578848351911276183875731282262982987025667585998930,
  31168680772,
  2469437300688421095677157643208943531592,
  62816473812,
  102907416564,
  90270309652,
  8485,
  8501,
  90270309652,
  8517,
  8533,
  52285768168189963802446030777652389343189412531279641968642,
  36035974710500289430578842274078092199847973712207772909570,
  142676033590692366235854447460885212979611221062834553526226,
  142676033590692366235664971178044040232304298869181678354514,
  114979258517122018950556183062805775248343213150300331311186,
  36035974710500289430494130640433023011388477873333662121986,
  36035974713454278414593434698932226827938245526767148204034,
  102907416564,
  90270309652,
  8549,
  8565,
  90270309652,
  8581,
  8597,
  65970697812,
  102907416564,
  65364736708,
  8613,
  8629,
  65364736708,
  8645,
  8661,
  52285768168189963802446030777652389343189412531279641968642,
  52285768169856107008519246914470923642026990100388685807618,
  36035974712166432636652058410896626498558621385766064881666,
  36035974712166432636625386180265416396755137732566774185986,
  142676033591765693044073420604202823997850672116320612384850,
  125296295927391314254748569772010125973718861335718313066578,
  71468255860,
  36666238916,
  8677,
  8693,
  65364736708,
  8709,
  8725,
  10806280236812212788945200167870248662936,
  68375879363,
  156880330310752949352635096921428546009116779698251775344754,
  65970697827,
  10889035743360790166024401303189587418600,
  36819895683,
  52285768542334382966341935134792542228716021207820729183282,
  49762677012976610973692740856789212267796383095874683006002,
  145508261560389937335055552615159880321860339399456187849154,
  141601527286111145278839168738529485753308031484577531402690,
  152719396331788381235727698712816131307667109800864718520434,
  63785418452,
  62448870212,
  86435365236,
  45897731284,
  8741,
  8757,
  49762677012976610973692740856857962011676447657843136397362,
  49762677018386722801751576381735911861989419735837866721330,
  91269125974452263139802386796952271154293600522788423682754,
  91269125974776393843564145729564401931536438263073681388354,
  51804337659623310899167978510506381608513658917815949281986,
  152719396337933705817202653493858481236824689046961288602866,
  2808318771736811300663779145902020959432,
  51804337659623310899167978510707030238297289293408405130690,
  51804337661100926872043539200496270823127199063769968643522,
  200867255567252138004090720646734157613173620507880616940386,
  153425302663127607529488884710141463772372880332539521454946,
  152719396337933705815400424757980530518326448758029594866546,
  128971968530189794624246862012410690105191514821934995157874,
  37241248223382945712,
  52285768168189963802528786264237952962005207139911714238082,
  30632359141398507115108801309029899626484150079903556726402,
  49762677012976610972303325398695338568807954861855836355890,
  31573527846036645037251987028926573808230067667881610329394,
  31573527846036645037251987028957258661991741618096061808690,
  31573527849705586765626160030548199710853167975481756090418,
  141601527297830070585765292299570097362696002850892178753602,
  116857299438835819676080331006661834212546599114765082607170,
  115470094841061284430869493642829125895217678679360749437042,
  30632359141398507115108801309083522218317480214483934642178,
  23669746446860918198873520228785632556569739467850355048450,
  31573527849705586765494369587756675194357626218319962848562,
  31573527850391258152205995197982219472283325268351208390706,
  28077366379568160845527691962532314518370687427093006794034,
  23669746446860918198873520228806725736071098341558657212034,
  20040945728497108174961910875483370798222004287923460497026,
  28077366379568160845527691962545294972124747912609798291506,
  28077366379568160845437325065760078002864439762853313078066,
  28077366380222101625554449972024712848708291041969477517362,
  25268712116098323103600777788333820318822190305269644485426,
  115470094841061284430869493642926808350488216550776592400498,
  108576353528768805432451602564024608987469232308389641453682,
  20040945728497108174961910875511486342106332328894476091522,
  13473324967223851929256537828093635251277675340913541415042,
  25268712116098323103600777788349907756933289031030215278642,
  25268712116098323103539485786578754268042573481831297277490,
  25268712116655959509313331104970613460509056999707430092850,
  23102401899322883591167086543150836040999111794251553308722,
  49,
  52285768168189963802446030777193491949339510448136233418754,
  62448870212,
  86435365236,
  17887687172,
  8773,
  8789,
  49762677012976610973692740856864661916350741977328015900722,
  49762677018629016913842174331765531480740058401778738135090,
  91269125974452263139802386796965519970690149524439845860546,
  91269125974776393843564145729577650747932987264724385346370,
  51650036011430053341586610684796702370458408251777434023106,
  152719396337933705817191637975225870789056437818792401082994,
  51650036011430053341586610684995254779536774655388620296130,
  51650036012850824235833544191715364262058256488341797998530,
  200867255567252138004090720646744423091071702826401893711202,
  153010090281802159983371684761766606478991995360550523501922,
  152719396337933705815400424757980530518326448758029594866546,
  128971968530189794624246862012410690105191514821934995157874,
  37251706365634682560,
  52285768168189963802446030777727835702397933336701778907522,
  28459757872729520677297558480893359714651572929738031878530,
  49762677012976610972231204851684505895210250806655212868530,
  29735943160241170473107546199426145490305127451798444725170,
  127846030092566610246536108263786497397963063681178717210946,
  28459757872729520677219280417433364034201030313064964030466,
  28459757875570757398487814406489826522347936109588530593794,
  29735943160241170473107546199463273066297299701045682765874,
  29735943160241170473076207168923949147856102303148350678578,
  29735943164465683479817784214619621199710505629490299797554,
  23855840834224320720171454023260297793823779405927709976114,
  127846030092566610246536108263914829784900462115559980766274,
  102118096862848085351755706379625964618275043770811881460802,
  145508261572563666431777630048013220020196276436019324125266,
  109334090260392720077777041009961838133435241881046423175250,
  152719396331788381235727698712857247481496308174294702096498,
  111889523021976660679014098533775719414061101825902029832306,
  8704659328,
  145508261560389937331401533198680091209652457716893582622802,
  52285768551865706995298560164799202130372886081902013841490,
  200867255566968107782333605997008266421964612025043312967714,
  156925924496359651346349750794421183689951854801446026346530,
  52285768551865706995121812463046969053095835549139457802322,
  52285768552422390915161279914901994059707011318820412325970,
  52285768552502008103567614475807265762209300732166656753746,
  52285768552502008103532766182758318031889800200301806878802,
  63785418436,
  87858878452,
  119551266355,
  2579074930110770280610048022943599893304,
  47575535183184203291725386225034285653640329611988141342770,
  45280804009564196996173365131170551941678797278039104290866,
  45897731268,
  8805,
  8821,
  50368093005596546188155193587271820613248596716253198522802,
  45897731268,
  8837,
  8853,
  52285768542334382967211796388519696705517959003988025147442,
  52285768546529472144246488707465785249323094077844183685554,
  52285768552578489859431558897106037800377004459070291181650,
  156880330317382670380517215544421622474065958913329200826482,
  155529717415929223933723642457978116568835399927888165406834,
  45897731268,
  3636392907073535387513452881063797201608,
  200867255567252138004090720646490637808390714114792833601506,
  169331068830825009374789683192756221116892118379736317340642,
  155529717415929223932735660081311035784541347571710940775794,
  149515932162289910810111299502295001704413252029537314212466,
  199340685917260336283035137518327392050669589341814940657298,
  52285768546529472144246488707528458384054253715939351593010,
  52285768548867874798820847749358452775049866348401908514866,
  10772933744641162644712654492878040610712,
  54707582723,
  8869,
  8885,
  54707582723,
  8901,
  8917,
  87858878452,
  119551266355,
  2579074930110770280610048022943599893304,
  45280804009053721396201113209228118672751192197589479981106,
  54707582723,
  8933,
  8949,
  52285768168189963805363203436469219746531491925779104939010,
  49701778274159311409440470811159206588617207497744079666178,
  50368093005596546188155193587271820613248596716253198522802,
  81673105476,
  8965,
  8981,
  52285768542334382967211796388551116824535139475469375635506,
  52285768547857990256568828795416073675049579267780629984306,
  52285768552578489859431558897106037800377004459070291181650,
  54707582723,
  48108590522195497494233406979373249421475838691195689631746,
  52285768547857990255385653964691632596656824823761002974642,
  47512518230750979701200434056414646330777537835353799544242,
  145508261572563666435148372827990623218212187082402775118658,
  138451674275977648066683701430431161911379513244265997349698,
  148534654614701544724804567774129557524883333299453296640114,
  119968611428,
  8997,
  9013,
  2454677303925319176011432840936469788424,
  145508261572563666435148372828032357172158305189601406234050,
  141499086556319766866866921711159346721165857926174441614786,
  52285768547857990256295972966745370769969648852228985647282,
  52285768548052385852191564408670137626153647889970265912882,
  119968611428,
  9029,
  9045,
  25921398915,
  2699693324773568167028922214711891730824,
  52285768542334382966397023781868828457721095858094346837042,
  50078974215198664696938709942485748882573205458312497699890,
  145508261560389937335055552615226538189134596538416169836866,
  52285768551865706998952579581345649109855024903420763334338,
  2834417192707573875614700457250490494152,
  52285768551998902511708957350412194124240059119974891307074,
  52285768552744283054786074557096117204904555467614091395138,
  200867255566968107788214119291884169976663053413640262400482,
  156783729974498095389012188971246295525646034853399379354722,
  152719396331788381235727698712816131307667109800864718520434,
  8499263032436576785670715191066005927528,
  200867255566968107783631894850342255153607269283694170970530,
  50078974215198664696585725878809800389720197276336416971314,
  47642141307533053302180100582437934450278614995904117692978,
  63785418452,
  86435365236,
  200867255566968107783631894850433756418406041269762728766498,
  200867255567495567753104547999425128595643554645881034746914,
  195591616096966338485403673569431207182661003913310026858530,
  45897731284,
  3636392907066314844138059764099526426712,
  195591616096966338484837034724684849615395486884102987055138,
  169501811133328280882042356344310602431734502806567354630178,
  156783729974498095387958973720622071733023479640241863692130,
  156166979463772017188521768732433996289356669830673253755618,
  169501811133328280882042356344464729409469870002210793445538,
  169501811134611316232527006533565325708954560625950355740834,
  163991216077595636341984156243108299239391901490892838535202,
  67079609308104991632675514264338017917989188324002633348562,
  67079609311813757483017821882645559578811343259409936020946,
  156166979463772017188351718333038913002786816483811308716898,
  156166979463965808834768944881173678815474241192112373744482,
  126325427669441522051100898547002476369974297424679853790706,
  8889981636993448600168409505315068026920,
  40088672648587902976,
  17887687251,
  9061,
  9077,
  47642141307533053302180100582527623995921863115359083561010,
  47642141313660457405620931369561376133303483665746589909042,
  52285768552744283054786074557164519738936074546146160948162,
  52285768553070083352620001606663879709571144712653242119106,
  47642141313660457405107954486917374332753075076346335137074,
  47642141314958434864661621715844526090065183769151391399986,
  42101659601740516887691607177211531188496059156180730842418,
  51211262260332876717600108363709646110604772498699596700098,
  156783729974498095388889298348376805344012800300905639381090,
  156167290939000965151482020929500278394585648603571394667618,
  152719396337933705815915683482693376744349215815217463248754,
  137624710543983539626412834306677427062475263683848285276018,
  2282335540272613290287769545972398267704,
  42101659601740516887691607177334345844688218980811376951346,
  42101659601740516887523961500986690706945481580486293160114,
  42101659603837101411538053730781442537088303423471679963186,
  33576221912311313582874715695541398210892798892091000717490,
  49,
  86435365236,
  119551266340,
  9471827157402488654775686207527531885736]

noncomputable def skel_18 : List ℕ := [
  174724371483015545933940754880722516146035806746805200853410,
  174724371483383410751068552522841857925390961377604951185826,
  156783729974498095388044320923854480950651724405930621138658,
  156783729974567426096390975439554979363228051344737167734498,
  145508261572563666432565494722211103343286800566664633620946,
  126325427669441522051096629099780907693350415306624813520114,
  47642141308535399887662015424566358198757778567412362248242,
  81673105492,
  9093,
  9109,
  145508261572563666432565494722211103343286800566664633620946,
  81673105492,
  9125,
  9141,
  47642141307533053302180100582527623995921863115359083561010,
  47642141313660457405620931369561376133303483665746589909042,
  52285768552744283054786074557164519738936074546146160948162,
  52285768553070083352620001606663879709571144712653242119106,
  49800551839600054413499743010897535026747571794247478253954,
  47255854592469239822241266636757279063770699471342267898242,
  47642141313660457405107954486917374332753075076346335137074,
  47642141314958434864661621715844526090065183769151391399986,
  42101659601740516887691607177211531188496059156180730842418,
  51211262260332876717600108363709646110604772498699596700098,
  155912007899149520833730485860415220639826011867086536061410,
  152719396337933705815915683482693376744349215815217463248754,
  137624710543983539626412834306677427062475263683848285276018,
  2282335540272613290287769545972398267704,
  8452006884041751929532435799599051503208,
  42101659601740516887691607177334264650680078322212467114034,
  42101659601740516887509097293719658142447123530769151607474,
  42101659603891021520927085992781887384224759332612752801842,
  33253974878517540370056743589820211375433184440801860043442,
  49,
  142676033578848351911276183875731282262982987025667585998930,
  31168680772,
  2469437300695641638806152912985821600712,
  200867255566968107788025795871346073592191847373552864792034,
  157118484095061568829610369919308027628111202601476328824418,
  200867255566968107783631894850342255153607269283694170970530,
  62816473812,
  196020717653964471071604960539025299127297764374397268787234,
  157118484095061568829515191538045789193160356322119620992226,
  49258334467,
  52285768542334382966314915101401448708068107707156044844466,
  49599191615870732784268614719811804098648548450348889673138,
  45553077892004639404898678492648983304733090982129031975746,
  45553077892699314630371924910207675982149997396919623619394,
  157118484095061568829515191538090750213985239523833705019874,
  157118484095061568828808602221379922188569148927425317321186,
  149412557747624293984931066762491435082761762658113522907618,
  8099670985329507333059991763566329845992,
  199340685917260336282269014623910818325371675207110127812498,
  196020717653964471071604960539408435534438323625994270172834,
  196020717657802183794294182115811559139700358752865278650018,
  186212264298248621256843347677457058489825349306913170391074,
  49599191615870732784021012630891860708496531780166559178802,
  47833935593825585727120491604120314355088293568564468359218,
  149412557747624293984843304238738829482576415230417379207522,
  148818838631980455031841254022797776782460974805874367474018,
  152719396331788381235727698712816131307667109800864718520434,
  10539901463812773621013137453492524431256,
  10094587074780304547295957714686803424936,
  8067485407578146201324174209087547893736,
  73786976303428141056,
  2657585470549643016424812615147761076488,
  91806379214356971242836100766779787426322394587044610310226,
  52285768551865706995298560164799202130372886081902013841490,
  157118484095061568829367422663674531899964657925605154836194,
  154228015483728582702530535410745242962907315912704248729314,
  49023799029238237429520600238618729790510746533306150864130,
  49023799040267346416502036139165115887028458795235981670402,
  196020717653964471071604960539491039921882443829675075530402,
  196020717653964471070311538349030050571016506480771802857506,
  33,
  52285768168189963802446030777652389343189412531279641968642,
  36035974710500289430578842274078092199847973712207772909570,
  156880129032382660329286205596665067173842816768702694761826,
  52285768542334382966314915101401448708068107707156044844466,
  49599191615870732784268614719811804098648548450348889673138,
  142676033590692366235854447460833385869296749553394761348690,
  142676033590692366235785533349815589686398843533337548554322,
  125075028413406385100933902000418647460617768142895675605074,
  156880129032382660329286205596702445802484312756845727381858,
  156880129032382660328442031284611992402207511243436540707042,
  149861968238366131978336171906443027312343480618567308558562,
  36035974711463620731667498893380029239238689821116988391426,
  199340685917260336282444079757809561271306348973049302012178,
  200867255566968107783631894850686871736641274791040403751330,
  200867255570156618591002536312362813513017921573015405838754,
  125075028413406385100824722347288454619126666294670684848210,
  118293046658126949819011725498229758040607487400665105301586,
  152719396331788381235727698712816131307667109800864718520434,
  10614626464899606403793635663181223442328,
  45553077892004639404898678492623969571716071948482850073922,
  45553077892631908580870646705371574344992260381104055790914,
  149861968238366131978336171906471413934229530053469885636834,
  149353323577327822632797245318562965214438299437656999928034,
  8096459894523466804249159961816328614888,
  200867255570156618591002536312423310784306018851008898657570,
  200867255571321604206324334227962091262811299601588925492514,
  49599191615870732784044469308586917478122673260094512248754,
  48022582764336381476247569613696705064733432275891501742002,
  118293046658126949819011725498304635961551573005138600773330,
  36035974711463620731561259155239476103773313946528415481858,
  36035974713802023342579475231189347171456976827724641337346,
  200867255571321604206301759774237564529775529393005571080226,
  200867255571492312098738358072253811445387686387212088711970,
  194281448211220476859241112048403041456991768215350237200418,
  45553077892631908580870646705381667215675252298004957375682,
  45553077892695705045692056492612705611916183336786211253442,
  118293046658126949819011725498335424865435217037249786790610,
  152719396331788381234532293305146953821095155511304791468786,
  132116097510883017831788144947896714184277652173802715687666,
  48022582765293684040919889867489092527258375739949298221106,
  118293046658956138696795926114911282017759060509464144642130,
  115548882358856935426771996124300297634303375539523064692818,
  132116097510883017831344494507516546003422370216893437431922,
  120338649656554616965417273299739237986030430326617356619890,
  48022582765293684040919889867499256908750770289396582187058,
  48022582766464757846793172574915923284968383545200403808306,
  115548882358856935426656778235571820861319200851872456900690,
  110638334134974082366390632834907575511073055806343157383250,
  120338649656554616965234844363221359651853089381184233221490,
  113546952680215148943421710302717228868398257169450093981042,
  36035974713802023342450797235704755824030846569472738721794,
  36035974715352886679160790313643973678582616649662998773762,
  194281448211220476859074456802681151837822151978036324466722,
  182816400283771983834674764050660736980710952818462959861794,
  48022582766464757846737484755036330779973490283709992266162,
  45553077892695705045692056492642738507427207608268261674306,
  45553077892783297973661445226450235154295245494364315045186,
  110638334134974082366390632834911192173298784606046751909074,
  110273102771242731970631329781909233935163036757712024109138,
  149353323577327822632733758161799091475168453968256258288098,
  149353323577327822632561899088668807352433587319974980125666,
  148877801547573037768161059928486576826416596085801303157218,
  113546952680215148943316438836669949261824843089771489302386,
  107031469879112428287731764410858778703347316556752490764146,
  8070681793637224082674676944142824736616,
  73786976303244177440,
  65970697812,
  65364736708,
  49258334467,
  9157,
  9173,
  49258334467,
  9189,
  9205,
  52285768168189963802446030777652389343189412531279641968642,
  52285768169856107008519246914470923642026990100388685807618,
  36035974712166432636652058410896626498558621385766064881666,
  36035974712166432636625386180265416396755137732566774185986,
  52285768542334382966235051075204905088780937798517594574130,
  49083210356917179489767121755400319959574645031501338299698,
  145508261561464765741603131536390750809079875961231291029954,
  141601527287185973685386747659760356240527568046352634583490,
  142676033591765693044236093479928675026127094927157094252626,
  132632670852561445737769945108810740477900171519206512132178,
  122586896366588801547420394476656208317649947884299894128706,
  152719396331788381235727698712816131307667109800864718520434,
  36666238916,
  2904998730811137085568917446421221138632,
  53587768121724112059533913047732385467420968404056527185858,
  200867255566968107788016667052878409228286459905322200809442,
  157661087974304637062403081596932234301634872379828787397858,
  200867255566968107783631894850342255153607269283694170970530,
  157262969877346040491883912536565536939605310460286350802274,
  71468255860,
  9221,
  9237,
  36035974712166432636625386180274407459056417460544801760898,
  35271955158821776000682529350224690774069079491455482226306,
  49083210356917179488317922414383781895439691326166861031730,
  49083210359975016422273052771074372408686879368899463217202,
  27040141519108838933235487415471005265637063777785446345010,
  35271955158821776000682529350320135958653768683246811139714,
  35271955160790900659070562769429563714202606010912840089602,
  24560094557463639169484041578140004274508505547214158614146,
  27040141519108838933235487415499640704416458659408516218930,
  27040141519108838933160412684824012155768095871518353767602,
  27040141520165587489655855528024239115953764793804637863986,
  24602886577595167325076346389990599360772927753437451386930,
  112543533629255276338480047559474195288202829941151574786114,
  132632670852561445737556205445856140121296777676539226488914,
  123502274934112560931388704019498753614577652116408533778514,
  152719396331788381235727698712921829479360793648839067172978,
  108163862112731675068151397507921659799797551482095148204146,
  24560094557463639169484041578209806185038261304739342675458,
  24560094557463639169381389017455369289452055586456597430274,
  1,
  68375879395,
  25921398915,
  2699693324773568167028922214711891730824,
  145508261560389937336301599285631158390078386734625515267778,
  51407851580296945200156573532942709785971047398534310946498,
  51407851581170286504503857171730175028818034671307052190530,
  200867255566968107786214772956327223997605047473375667237474,
  154863163610905644279278479636811770345386965024073488478818,
  200867255555640890499603345538205789845722591584718572743922,
  140242329093479301373937845132873770429816310853429949623538,
  8395148921253321291462076412797888703464,
  199340685917260336282191252768057645183465595311331243203602,
  51407851581170286504212075025503125405538427617345161029314,
  145508261560389937332472674509683412361059922434292152874322,
  145508261562467010446683771079434253369955495293100120946002,
  154863163611038839748478714439788802733701352731223290753634,
  10502120810971763544960122711451898099608,
  7628292928029538281962191274463546593368,
  49800551839600054413499743011049274446585526000876639322498,
  39377354879984770275204534193260027029577200957822490476930,
  200867255566968107783631894850342255153607269283694170970530,
  140242329093479301373899026507438883875880225488655356508914,
  138925950406378693997061456534516924184102087067100990913266,
  51407851581258423099957963875009943632449352653424958317122,
  137884939006963363868209747592183402698872262799128157749330,
  51407851581258423099923636758758171335166723104742182381250,
  64229358420,
  193729934831175129336172646319016805269828746526803019613074,
  119551266355,
  2579074930110770280610048022943599893304,
  47575535183822982047807659362729705639710503440198785826866,
  45280804010202975752255638268865971927740908584845604552754,
  119551266340,
  9471827157402488654775686207527531885736,
  174724371483015545933940754880722548805922402273271500545442,
  174724371483383590899275859403031955803501728141616541375906,
  93871312385103088829674620228980975083614871739324562407506,
  50225830484,
  9253,
  9269,
  200867255573054972311581917331658091919955636111410200576034,
  93871312384385675293536787348098932665491927623680904921170,
  93871312390182567108485356242131962298890486513333908275282,
  39377354879984770275204534193267623782479031284337044710530,
  17179869236,
  9285,
  9301,
  52285768542334382966945861465920366673568349052606545258290,
  42068885478558055321407306887306156919562735407510653364018,
  119551266340,
  9471827157402488654775686207527531885736,
  174724371483015545933940754880722548805922402273271500545442,
  174724371483383590899275859403031955803501728141616541375906,
  93871312385103088829674620228980975083614871739324562407506,
  14392349492,
  9317,
  9333,
  200867255573054972311581917331658091919955636111410200576034,
  93871312384385675293536787348098932665491927623680904921170,
  93871312390182567108485356242131962298890486513333908275282,
  14392349492,
  9349,
  9365,
  136684746950963192921588230317857490952291106834514463162450,
  138925950406378693997023935374824383227524569343780356713202,
  138132157188446384601420326459880485071781857345915371481842,
  39377354879984770275204534193268951676516265607048868908290,
  119551266355,
  2579074930110770280610048022943599893304,
  47575535184334334694274672246835377118064754197276028567602,
  45280804010714328398722651152971643406088705164137581248562,
  119551266340,
  9471827157402488654775686207527531885736,
  174724371483015545933940754880722548805922402273271500545442,
  174724371483383590899275859403031955803501728141616541375906,
  78876428884,
  9381,
  9397,
  20615843107,
  9413,
  9429,
  52285768542334382966951550955626720616419816979880236918962,
  42146142746741934184525018900647711281964990749508283771058,
  51407851581306878786299462805393875999808313323243704857538,
  39377354879984770275204534193274447519405364471452414106370,
  38349323497489743250383437242678128076167903821140848401154,
  51407851581306878786280109958904769288804862558045217384130,
  134067355126840115559656129867834988188040479522552018894930,
  119551266340,
  9471827157402488654775686207527531885736,
  174724371483015545933940754880722548805922402273271500545442,
  174724371483383590899275859403031955803501728141616541375906,
  14418780468,
  9445,
  9461,
  20615843107,
  9477,
  9493,
  142676033578848351911276183875731282262982987025667585998930,
  31168680772,
  2469437300688421095677157643211348713160,
  200867255566968107786214772956310668705341448317317670976994,
  155495571878501221261864578092735421078861477912775212875234,
  200867255555640890499525601196213309457028183383764392405234,
  136760407933393727650150053670226396786037587578704260688114,
  8429431842134567231468760336779841434728,
  199340685917260336282269969753002668688009444519094075290386,
  10540347423293933912116635771331995121560,
  136760407933393727650022138830826757238169505886485329700978]

noncomputable def skel_19 : List ℕ := [
  134090860377240204754189854402390008111573920926679089506418,
  194435091365487118077550293257872763810377327709710502950162,
  155495571878634416731064812895704612062634052815558888623330,
  62816473812,
  49258334467,
  45553077891871443893724920777422069198987651004625238502466,
  45553077891871443892823615410031856251971588988662660344898,
  45553077892934359955606883912814540860805852716489098275906,
  155495571878634416731064812895896879336901824746195672398818,
  149371715768817923707597814043899413497792586378803322584034,
  134090860377240204753661213211985010089644306566385604925554,
  109883914380198727439066735406553456948390818555574221707378,
  36078814774569567456,
  2657585470549643016424812615147761076488,
  91806379214356971242836100766779787426322394587044610310226,
  52285768551865706995298560164799202130372886081902013841490,
  155495571878634416731064812895733124856703456881081983990754,
  153983829941626941061678318488314874773490171774947689266146,
  134090860377240204754048539776120415249292984071488145666930,
  128971968524044470043052938858785455862186429468884904129394,
  49023799029238237429823667426278407986494158214253291597186,
  49023799039494449628858435079272355264579719571008141511170,
  194435091365487118077391077447875421596565379892238462851986,
  200867255566968107783631894850744888017955118938326663010722,
  200867255566968107782463168448031728252875287196945946247202,
  33,
  52285768168189963802446030777652389343189412531279641968642,
  36035974710500289430578842274078092199847973712207772909570,
  35954459528303854272,
  65970697812,
  102907416564,
  65364736708,
  9509,
  9525,
  65364736708,
  9541,
  9557,
  52285768168189963802446030777652389343189412531279641968642,
  52285768169856107008519246914470923642026990100388685807618,
  36035974712166432636652058410896626498558621385766064881666,
  36035974712166432636625386180265416396755137732566774185986,
  142676033579923180323659197057334455187897922657589212584386,
  142676033591765693044050127068069414200433119065049235718226,
  124456958483459477567901183135076377594139473851375826239570,
  142676033579923180323268280689240890115426840568216864948290,
  132632670840718933016802132318122955567199917160266282827842,
  71468255860,
  36666238916,
  9573,
  9589,
  104453604724,
  9605,
  9621,
  28326580611,
  2753382161068648772358347898215316201864,
  145508261560389937336495022616652044968812217452174181556546,
  51943458771829573356346239149952629424379627439286146195778,
  51943458772485176108210513144082911884434894035624970650050,
  145508261560389937332472674509742170882990458281014624067154,
  145508261563700377115767138426403472612527211969392925548114,
  200867255566968107788031314654196366169593372445033124087010,
  156530157522931035554376416331847716090910626507364792383714,
  156880330310752949352635096921428546009116779698251775344754,
  7496366248359566978440076533477040732504,
  50790936062350694849471912347052626396208385736679311597442,
  43261425730217563710589455074863693260321930239531415822210,
  200867255566968107783631894850489509541295866666303720231714,
  200867255567859687700172425200357131783072820296609352356642,
  51943458772485176107996538590542691637580921125403148985282,
  51943458772542252861749601289987779436433027614839110283714,
  65970697812,
  200867255567859687700112249471422129669305645162106303021090,
  190150582531941023013396667186715402053002480805844780843042,
  96416282758175840953440643310658217908695255160578178547794,
  96416282759032944876139390566511739042885588951854848409682,
  190150582531941023013396667186729968537325539690257509991074,
  87858878452,
  43261425730217563710589455074873589090262395928513914766082,
  119551266355,
  2579074930110770280610048022943599893304,
  45280804009053721396201113209228118672751192197589479981106,
  121217555603,
  9637,
  9653,
  47084706530586822619032126205941254760291553386179001198386,
  121217555603,
  9669,
  9685,
  52285768542334382967211796388524823068095399554800102146098,
  52285768546778616897171189180930491799369607397488851943474,
  120785856307,
  2627861640081233105023623999017800420664,
  48475491135697149491969971849825481147324740637637702844466,
  48475491137096484666017677112653255886895634258419878199346,
  46275669739500590022207123164272373653397151545736894087218,
  147250308863263667907889272561522542766260427794993456873586,
  46275669739500590022207123164286722679653329793025017118770,
  147250308863263667907487178222836646798006224711059818604018,
  144690352697214175587162574493720369195708592530190619377778,
  46275669739500590022207123164326059322104045519366642466866,
  46275669740665558302184020659575757122453325265946904887346,
  144690352697214175587082872848495112411710668923401281028082,
  144690352697214175587032653936976229335992636336578594809330,
  144289855228821951911973755895183955218272256901413106352242,
  121217555603,
  9701,
  9717,
  49830280237157223149906424548856481652697949434611062380978,
  51943458772542252861721354109968436178486502467217477937090,
  156530157522931035554332132996510908063762925263397471754722,
  155680050701340695834691170090170350164591208442755549971826,
  49830280237157223149822954218961565549976884796925463756850,
  45432542959492198992073823632114175234930707298238121115698,
  155680050701340695834435571306321999039453969843333914818546,
  149114160545078248956140924951817742615404811995443229226994,
  43261425730217563710589455074870597296367938142094003257858,
  121217555603,
  9733,
  9749,
  43261425730521380569726357937919927840385863972295593164802,
  71468255860,
  51943458772542252861723825998215266820341915402547115407682,
  106019996467,
  1597800159264917941995012118757213412152,
  29474210618892302768379327495137549610192267275109629165618,
  29474210624096316205382070008915855179727544094226823249970,
  25005202014809501406162732131364753164871469280323046473778,
  104450972810306813370649168004231056730196552492075060297842,
  25005202014809501406162732131389975411760244778154122543154,
  25005202014874565267632163098449475539115038164636745596978,
  104450972810306813370649168004363271488018570945715576504434,
  102356261488034499794582381888721392803398131988058049871986,
  51943458772542252861723825998239960091487687910427413746114,
  51663352559985227807788073222690083095899153254098923667010,
  156530157522931035554376416331920395301556724724486990238178,
  155598412580850407299962394324142474105075481391517483176418,
  200867255567859687700172425200438877075536883261108067611170,
  200867255568595685858049405135637848852417409079638592434722,
  51663352559985227807788073222712381059987217082116260220098,
  51663352560134900740096872339850991025780388103418904038594,
  51357189620722335273390836473191411257329193656147664682562,
  138283549675890048267840018550294168173851937813334579793234,
  7445228594912453656897413197859476203608,
  43261425730521380569726357937989643711611911133779828045442,
  43261425731094231615355757808139692324567386141497155911682,
  38958894551833291224576566000282356379721722342278614120066,
  51357189620722335273336825937597607132865503922016850525762,
  155598412580850407299962394324160224401622843428943669160290,
  155256897296488352932037366105675719831379838330472485022050,
  200867255568595685858049405135662379293727104557704306019618,
  200867255568869876743419918622316686874973597756128834145570,
  51357189620722335273336825937606137941805800852786068718274,
  51357189620766230936437125096490755108205378304903099056834,
  51162420138052564344478585109438822026222839389699390796354,
  134507998104928191852361435653603459879956392969416199897170,
  155256897296488352932037366105683926218181822607134623018082,
  154932912174741467108196693842182356361437175028885799840866,
  8398929998468027900582475670412636901864,
  200867255568869876743419918622345493855952431363377963557026,
  200867255569227854098313746647069827206154299780693993021602,
  51162420138052564344478585109444202818379673227946523128898,
  51162420138052564344445761538357554021255140817604352373314,
  51162420138087186294922623296664911547467734277118944375874,
  121217555603,
  9765,
  9781,
  18649641396,
  9797,
  9813,
  137351742812908049577731158088777800802090234243936159793234,
  89405066740,
  119551266355,
  9829,
  9845,
  43261425730521380569726357937929655577543797963715432247554,
  52285768542334382967211796388563917970039413128914320490546,
  52285768548299111148759652001722858532020818115119038047282,
  120861325476,
  9861,
  9877,
  142676033578848351911276183875731282262982987025667585998930,
  33573862468,
  2659995426975443019381882945729768791752,
  200867255566968107788032666568067292769860925037730811387490,
  156971833513167856436637679191070896448508565402777883739618,
  156880330310752949352635096921428546009116779698251775344754,
  200867255566968107783631894850469020213157855575563748717346,
  200867255567713761423725408125526180459747292363098734932770,
  156672233441011718840162225298337889818373619198302946023778,
  142676033580527324927709143729915684683017982997580109316178,
  65970697812,
  199733652041537494792893924065194145887654467767781960974370,
  50460925315,
  49068254878653761887812000770923326338068866939700632672194,
  49068254879198033788015053227555400431607894732976576459458,
  156672233441011718839968478655566716230180164340344711096034,
  154125331360818813749920376856858345820909321457092811748066,
  87858878452,
  9893,
  9909,
  2620284760367084149853255215568144080264,
  96416282756544374186608301519811320389907469634647041094098,
  96416282756544374184879006604863284767592467341830495666258,
  81,
  52285768168189963802446030777696757114386295219646812389378,
  52285768170795633048119045479455858892855382314325727248386,
  31935809083628614005494393714773111804406980130656026099714,
  31935809083628614005428705591991210032522537978570913873922,
  142676033591765693044373277664809730500956335846249476663634,
  142676033591765693043761215958107802944718188917549898399826,
  108832350248281350291281612380670946145151209222502984187986,
  156672233441011718839883653998194130692643911577303896337890,
  154165749995348103676696885951968556749670133821867657047522,
  31935809083628614005311022183692518164470114378558577049602,
  31935809085330515890080223618276901784375606933329404755970,
  49068254878653761887012705529104559421807882923067541493954,
  49068254879520735239702234527982033134004305903566870747330,
  154165749995348103676048315948544875394071836803449018294626,
  153215595838339498184709920179060315955911837457198661411170,
  108832350248281350291281612380721051700342003573341469442386,
  106452122023934376883025863226947964429426004084970867392594,
  31935809085330515889995105515002170614482702181503432916994,
  31935809086194657178712850022381039260394348073890495856642,
  199733652041537494792893924065194145887654467767781960974370,
  106217988806881232711285125561496010832781642830043368390738,
  199733652041537494792893924065296595005373317439248504901410,
  199733652042420050834847069302974340124024703213616469036834,
  195936012294456649241735070255339208190333680337354932355106,
  71468255860,
  199340685917260336283035137518327392050669589341814940657298,
  153215595838339498184672295345831085933821269607882742882018,
  10772933744641162644712654492878040610712,
  106019996467,
  9925,
  9941,
  89405066740,
  9957,
  9973,
  68375879380,
  71468255860,
  36666238916,
  9989,
  10005,
  66567327556,
  10021,
  10037,
  52285768168189963802446030777696757114386295219646812389378,
  52285768171771113681945889870956983950844221031682467168258,
  31935809084604094639321238106274236862383506551439546646530,
  31935809084604094639195823682330535492444872514285959380994,
  142676033580741621244048994128798928560083997128697841293762,
  142676033592584133920430379995280254933351393163921420451922,
  116262111434219228174760117120813474987881841240824921194578,
  142676033580741621243113625975660102906407167918864777766594,
  121711390943692155251783702984545015697441326885904612484802,
  156880330310752949352635096921428546009116779698251775344754,
  34261057220,
  2714440604568482933189685129601450581704,
  50072591135760234987194698491152666269903989411363808503490,
  116262111434219228174760117121167695882192915914010344556114,
  108411751310571744451449351586475122477096019001432332042322,
  200867255566968107787236859018415536182059932044938540947170,
  154853410414187067134119001882907955025003105948216851084514,
  31935809084604094639011213362518579619449027664283948810242,
  31935809086558895337111201512511656360460704881668159176706,
  200867255566968107783631894850528750871999406485396966817314,
  200867255568180894262276169770929193343007013476071103479330,
  50072591135760234986888540487375897199529816376324531811394,
  154378999219212758545113784288234418167926959552311610580450,
  52285768542334382966779502860250165669957170128020570531506,
  50072591135760234986547101130681528029897088151074714302658,
  52285768542334382966214678297325264348339416650253216589234,
  48943617822418648874200903626169183600043821068537629844914,
  152719396331788381235727698712816131307667109800864718520434,
  69063074292,
  10053,
  10069,
  36666238916,
  10085,
  10101]

/-- Packed root-to-frontier skeleton certificate. -/
noncomputable def skelIns : List ℕ := skel_0 ++ (skel_1 ++ (skel_2 ++ (skel_3 ++ (skel_4 ++ (skel_5 ++ (skel_6 ++ (skel_7 ++ (skel_8 ++ (skel_9 ++ (skel_10 ++ (skel_11 ++ (skel_12 ++ (skel_13 ++ (skel_14 ++ (skel_15 ++ (skel_16 ++ (skel_17 ++ (skel_18 ++ (skel_19)))))))))))))))))))

/-- Acceptance box 0 (inside frontier box [628]): labeled facility `k` near the image of the
Melissen–Schuur facility `[0, 3, 2, 1, 6, 4, 7, 5][k]` under symmetry code 0; accepted with `dsym 0`. -/
def accBox0 : Box8 := ⟨⟨221301412, 226670120, 164490805, 169859514⟩, ⟨847071704, 852440412, 903882310, 909251019⟩, ⟨221301412, 226670120, 903882310, 909251019⟩, ⟨847071704, 852440412, 164490805, 169859514⟩, ⟨534186558, 539555266, 262295801, 267664509⟩, ⟨189937413, 195306121, 534186558, 539555266⟩, ⟨534186558, 539555266, 806077315, 811446023⟩, ⟨878435703, 883804411, 534186558, 539555266⟩⟩

def accSym0 : Fin 8 := 0

def accPerm0 : Equiv.Perm (Fin 8) := mkPerm ![0, 3, 2, 1, 5, 7, 4, 6] ![0, 3, 2, 1, 6, 4, 7, 5] (by decide) (by decide)

/-- Acceptance box 1 (inside frontier box []): labeled facility `k` near the image of the
Melissen–Schuur facility `[0, 3, 1, 2, 7, 6, 5, 4][k]` under symmetry code 1; accepted with `dsym 4`. -/
def accBox1 : Box8 := ⟨⟨164490805, 169859514, 221301412, 226670120⟩, ⟨903882310, 909251019, 847071704, 852440412⟩, ⟨164490805, 169859514, 847071704, 852440412⟩, ⟨903882310, 909251019, 221301412, 226670120⟩, ⟨806077315, 811446023, 534186558, 539555266⟩, ⟨262295801, 267664509, 534186558, 539555266⟩, ⟨534186558, 539555266, 878435703, 883804411⟩, ⟨534186558, 539555266, 189937413, 195306121⟩⟩

def accSym1 : Fin 8 := 4

def accPerm1 : Equiv.Perm (Fin 8) := mkPerm ![0, 2, 3, 1, 7, 6, 5, 4] ![0, 3, 1, 2, 7, 6, 5, 4] (by decide) (by decide)

end P8A

/-! # Part A instance: root, skeleton, acceptance and the assembled theorem -/

namespace P8A

open PC P8X

/-- The root box passes `rootOK`. -/
theorem root_ok : rootOK rootBox = true := by
  decide +kernel

/-- The frontier has 632 boxes. -/
theorem frontier_length : frontier.length = 632 := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- The root-to-frontier skeleton is accepted by the checker, with the frontier boxes as regions. -/
theorem skel_ok : runP3 (Ln ^ 2 * SC ^ 2) (Ld ^ 2) (Ln ^ 2) (Ld ^ 2) frontier skelIns [rootBox] = true := by
  decide +kernel

/-- If every frontier box is good for a goal, so is the root box. -/
theorem root_good (Goal : (Fin 8 → RealPoint) → Prop) (h : ∀ B ∈ frontier, Good Ln Ld Goal B) :
    Good Ln Ld Goal rootBox :=
  runP3_sound Ln Ld (by decide) Goal frontier h skelIns rootBox skel_ok

/-- **Formal assembly.**  If every frontier box is good for the localization goal, the localization
hypothesis `P8R.LocHyp` holds. -/
theorem loc_of_frontier (h : ∀ B ∈ frontier, Good Ln Ld LocGoal B) : P8R.LocHyp :=
  loc_of_root rootBox root_ok (root_good LocGoal h)

/-- **Formal assembly, final form.**  If every frontier box is good for the localization goal, then no
finite subset of the square attains the area 8-center radius. -/
theorem nonatt_of_frontier (h : ∀ B ∈ frontier, Good Ln Ld LocGoal B) : P8_NONATT :=
  P8R.nonatt_of_loc (loc_of_frontier h)

/-- Acceptance box 0 is good for the localization goal (identity symmetry). -/
theorem acc0_good : Good Ln Ld LocGoal accBox0 :=
  acc_good accBox0 accSym0 accPerm0 (by decide +kernel)

/-- Acceptance box 1 is good for the localization goal (diagonal reflection). -/
theorem acc1_good : Good Ln Ld LocGoal accBox1 :=
  acc_good accBox1 accSym1 accPerm1 (by decide +kernel)

end P8A

/-! ## Elaborated statements (fidelity review) -/
#print PC.Q
#print PC.sqd
#print PC.Cover
#print PC.rho
#print PC.P8_NONATT
#print P8R.inRect
#print P8R.msBox
#print P8R.dsym
#print P8R.LocHyp
#print P8X.Good
#print P8X.anchor
#print P8A.LocGoal
#print P8A.rootOK
#check @P8A.anchor_relabel
#check @P8A.loc_of_root
#check @P8A.acc_good
#check @P8A.root_good
#check @P8A.loc_of_frontier
#check @P8A.nonatt_of_frontier
#check @P8A.acc0_good
#check @P8A.acc1_good
#check @P8A.frontier_length
