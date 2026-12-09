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

/-! ## Elaborated statements (fidelity review) -/
#print PC.Q
#print PC.sqd
#print PC.Cover
#print PC.rho
#print PC.P8_NONATT
#print P8R.inRect
#print P8R.msCenter
#print P8R.msBox
#print P8R.dsym
#print P8R.LocHyp
#check @P8R.ms_robust
#check @P8R.robust_finite
#check @P8R.nonatt_of_boxed_opt
#check @P8R.nonatt_of_loc
#check @P8R.cover_transfer
#check @P8R.witness_in_boxes
