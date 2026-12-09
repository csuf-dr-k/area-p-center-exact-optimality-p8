/-!
# G0b: the explicit upper bound (U)

The root `x* = (a*, b*, c*, d*, r*)` gives the Melissen–Schuur configuration of the completed p = 8 project in its
own orientation: `P8F.msC (b*) (a*) (d*) (c*)` (old variables `(A, B, C, D) = (b, a, d, c)`, the transpose of the
handoff layout).  The four contact equations `f1, f3, f2, f4 = 0` are the four contact inequalities of
`P8F.MSFam` with equality, and the root box gives its parameter ranges.  Hence (reusing `P8F.ms_cover`,
`P8F.msC_mem`, `P8F.R_MS_least`, `P8F.ms_finite`) the eight explicit centers lie in `Q` and cover `Q` at radius
`R8`, `rho 8 Q ≤ R8`, `P8F.R_MS ≤ R8`, and every finite `V ⊆ Q` has `rho 8 V < R8`.
-/

namespace P8E

/-! ## Rational bounds for the root coordinates (from the frozen box) -/

lemma aS_bd : (1556943957786453 / 10 ^ 16 : ℝ) ≤ aS ∧ aS ≤ (1556943957786454 / 10 ^ 16 : ℝ) := by
  have h := ((mem_Bx_iff xs).1 xs_spec.1) 0
  simp only [mQ] at h
  norm_num at h
  exact ⟨by unfold aS; linarith [h.1], by unfold aS; linarith [h.2]⟩

lemma bS_bd : (2086034521470309 / 10 ^ 16 : ℝ) ≤ bS ∧ bS ≤ (2086034521470310 / 10 ^ 16 : ℝ) := by
  have h := ((mem_Bx_iff xs).1 xs_spec.1) 1
  simp only [mQ] at h
  norm_num at h
  exact ⟨by unfold bS; linarith [h.1], by unfold bS; linarith [h.2]⟩

lemma cS_bd : (2467821882307624 / 10 ^ 16 : ℝ) ≤ cS ∧ cS ≤ (2467821882307625 / 10 ^ 16 : ℝ) := by
  have h := ((mem_Bx_iff xs).1 xs_spec.1) 2
  simp only [mQ] at h
  norm_num at h
  exact ⟨by unfold cS; linarith [h.1], by unfold cS; linarith [h.2]⟩

lemma dS_bd : (1793933030364203 / 10 ^ 16 : ℝ) ≤ dS ∧ dS ≤ (1793933030364204 / 10 ^ 16 : ℝ) := by
  have h := ((mem_Bx_iff xs).1 xs_spec.1) 3
  simp only [mQ] at h
  norm_num at h
  exact ⟨by unfold dS; linarith [h.1], by unfold dS; linarith [h.2]⟩

lemma R8_bd : (2603001058865249 / 10 ^ 16 : ℝ) ≤ R8 ∧ R8 ≤ (2603001058865250 / 10 ^ 16 : ℝ) := by
  have h := ((mem_Bx_iff xs).1 xs_spec.1) 4
  simp only [mQ] at h
  norm_num at h
  exact ⟨by unfold R8; linarith [h.1], by unfold R8; linarith [h.2]⟩

lemma R8_pos : 0 < R8 := by linarith [R8_bd.1]

/-! ## The five equations at the root -/

lemma hf1 : aS ^ 2 + bS ^ 2 - R8 ^ 2 = 0 := by
  have h := congrFun xs_spec.2 0
  simpa [sys, f1, aS, bS, R8] using h
lemma hf2 : cS ^ 2 + (1 / 2 - 2 * bS) ^ 2 - R8 ^ 2 = 0 := by
  have h := congrFun xs_spec.2 1
  simpa [sys, f2, bS, cS, R8] using h
lemma hf3 : dS ^ 2 + (1 / 2 - 2 * aS) ^ 2 - R8 ^ 2 = 0 := by
  have h := congrFun xs_spec.2 2
  simpa [sys, f3, aS, dS, R8] using h
lemma hf4 : (1 / 2 - cS) ^ 2 + (1 / 2 - dS - R8) ^ 2 - R8 ^ 2 = 0 := by
  have h := congrFun xs_spec.2 3
  simpa [sys, f4, cS, dS, R8] using h
lemma hg0 : aS * dS * (1 / 2 - 2 * bS) * (1 / 2 - cS) - bS * cS * (1 / 2 - 2 * aS) * (1 / 2 - dS - R8) = 0 := by
  have h := congrFun xs_spec.2 4
  simpa [sys, g0, aS, bS, cS, dS, R8] using h

/-! ## The root is a member of the Melissen–Schuur family -/

/-- The root, in the orientation of the completed p = 8 project, satisfies `P8F.MSFam` at radius `R8`. -/
theorem fam : P8F.MSFam bS aS dS cS R8 := by
  obtain ⟨a1, a2⟩ := aS_bd
  obtain ⟨b1, b2⟩ := bS_bd
  obtain ⟨c1, c2⟩ := cS_bd
  obtain ⟨d1, d2⟩ := dS_bd
  obtain ⟨r1, r2⟩ := R8_bd
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · exact le_of_eq (by linear_combination hf1)
  · exact le_of_eq (by linear_combination hf3)
  · exact le_of_eq (by linear_combination hf2)
  · exact le_of_eq (by linear_combination hf4)

/-- The eight explicit centers. -/
noncomputable def Fc : Fin 8 → PC.Pt := P8F.msC bS aS dS cS

/-- **(U)** Eight explicit centers in `Q` cover `Q` with closed disks of radius `R8`. -/
theorem U : ∃ F : Fin 8 → PC.Pt, (∀ i, F i ∈ PC.Q) ∧ PC.Cover PC.Q F R8 :=
  ⟨Fc, P8F.msC_mem fam, P8F.ms_cover fam⟩

/-- `rho 8 Q ≤ R8`. -/
theorem rho_le : PC.rho 8 PC.Q ≤ R8 := PC.rho_le_of_cover (P8F.msC_mem fam) (P8F.ms_cover fam)

/-- The Melissen–Schuur family radius of the completed project is at most `R8`. -/
theorem R_MS_le : P8F.R_MS ≤ R8 := P8F.R_MS_least fam

/-- (N1) Every finite subset of `Q` has 8-center radius strictly below `R8`. -/
theorem N1 (V : Finset PC.Pt) (hV : ∀ v ∈ V, v ∈ PC.Q) : PC.rho 8 (V : Set PC.Pt) < R8 :=
  P8F.ms_finite fam V hV

end P8E
