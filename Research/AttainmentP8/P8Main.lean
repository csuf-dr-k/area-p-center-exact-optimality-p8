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

/-! ## Elaborated statements (fidelity review) -/
#print PC.Q
#print PC.sqd
#print PC.Cover
#print PC.Feas
#print PC.rho
#print PC.P8_ATT
#print PC.P8_NONATT
#print P8F.msC
#print P8F.MSFam
#print P8F.msRadii
#print P8F.R_MS
#check @P8F.main
#check @P8F.headline
#check @P8F.ms_finite
#check @P8F.ms_cover
#print P8F.P28
#check @P8F.P28_root
#check @P8F.fidelity
