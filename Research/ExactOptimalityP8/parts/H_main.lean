/-!
# Main theorem: exact global optimality of the eight-disk covering of the unit square

Assembly (hand-written, 2026-12-06).  The lower bound uses no new branch-and-bound certificate:
1. an optimal covering with centers in `Q` exists (`PC.rho_attained`, compactness);
2. the completed p = 8 certificate library proves `P8R.LocHyp` (`P8A.loc_of_frontier P8A.frontier_good`):
   every optimal covering lies, after a symmetry of the square and a relabeling (`P8R.cover_transfer`), in the
   robust boxes `P8R.msBox` (half-width `1/400`);
3. the near-field theorem `NF` (exact stress `S1` with moving contact points) gives `R8 ≤ rho 8 Q`;
4. clipping (`PC.feas_eq_feasR2`) transfers the bound to coverings with unrestricted centers.
With (U) (`U`, `rho_le`) this gives `rho 8 Q = R8` and the least-radius statement.  The pattern of the
`csInf` steps follows `Research/ExactOptimalityP9/parts/K_main.lean`.
-/

namespace P8E

open PC

/-- The localization hypothesis of the completed p = 8 project, discharged by its certificate library. -/
theorem loc : P8R.LocHyp := P8A.loc_of_frontier P8A.frontier_good

/-- `R8 ≤ rho 8 Q`: an optimal covering exists, is localized in the robust boxes, and `NF` applies. -/
theorem le_rho : R8 ≤ rho 8 Q := by
  obtain ⟨F, hFQ, hcov⟩ := rho_attained (p := 8) (by norm_num) (subset_refl Q)
  obtain ⟨g, π, hbox⟩ := loc F hFQ hcov
  exact NF _ hbox _ (P8R.cover_transfer F _ hcov g π)

/-- **(L)** Every covering of `Q` by eight closed disks of radius `s`, centers anywhere in the plane, has
`R8 ≤ s`. -/
theorem L (F : Fin 8 → Pt) (s : ℝ) (hc : Cover Q F s) : R8 ≤ s := by
  have hs : s ∈ Feas 8 Q := by
    rw [feas_eq_feasR2 (subset_refl Q)]
    exact ⟨F, hc⟩
  exact le_rho.trans (csInf_le (feas_bddBelow 8 Q) hs)

/-- `rho 8 Q = R8`. -/
theorem rho_eq : rho 8 Q = R8 := le_antisymm rho_le le_rho

/-- `R8` is the least radius of an eight-disk covering of `Q` (centers unrestricted). -/
theorem isLeast : IsLeast {s : ℝ | ∃ F : Fin 8 → Pt, Cover Q F s} R8 := by
  obtain ⟨F, -, hc⟩ := U
  exact ⟨⟨F, hc⟩, fun s ⟨G, hG⟩ => L G s hG⟩

/-- **Main theorem (p = 8).**  (U) explicit centers in `Q` cover `Q` at radius `R8`; (L) every covering with
unrestricted centers has radius at least `R8`; hence `rho 8 Q = R8`, and `R8` is the least covering radius. -/
theorem main : (∃ F : Fin 8 → Pt, (∀ i, F i ∈ Q) ∧ Cover Q F R8) ∧
    (∀ (F : Fin 8 → Pt) (s : ℝ), Cover Q F s → R8 ≤ s) ∧ rho 8 Q = R8 ∧
    IsLeast {s : ℝ | ∃ F : Fin 8 → Pt, Cover Q F s} R8 :=
  ⟨U, L, rho_eq, isLeast⟩

/-- `R8` is the `r`-coordinate of every solution of the system in the box (by uniqueness, `C0`). -/
theorem R8_char (x : Fin 5 → ℝ) (hx : x ∈ Bx) (hs : sys x = 0) : R8 = x 4 := by
  have h : xs = x := C0.unique xs_spec ⟨hx, hs⟩
  rw [R8, h]

/-- **Headline (self-contained form).**  The system `f1 = f2 = f3 = f4 = g = 0` has exactly one solution in the
frozen box `Bx`, and for that solution `x`, the coordinate `x 4 = r` is the least radius of a covering of the
closed unit square by eight equal closed disks with centers anywhere in the plane, and equals `rho 8 Q`. -/
theorem headline : (∃! x : Fin 5 → ℝ, x ∈ Bx ∧ sys x = 0) ∧
    ∀ x : Fin 5 → ℝ, x ∈ Bx → sys x = 0 →
      IsLeast {s : ℝ | ∃ F : Fin 8 → Pt, Cover Q F s} (x 4) ∧ rho 8 Q = x 4 := by
  refine ⟨C0, fun x hx hs => ?_⟩
  rw [← R8_char x hx hs]
  exact ⟨isLeast, rho_eq⟩

/-- Corollary: the Melissen–Schuur family radius `P8F.R_MS` of the completed project equals `R8 = rho 8 Q`;
the Melissen–Schuur (1996) covering is optimal. -/
theorem R_MS_eq : P8F.R_MS = R8 := by
  refine le_antisymm R_MS_le ?_
  have h := P8F.main.2.2.1
  rw [rho_eq] at h
  exact h

/-- Corollary (one line from `rho_eq` and `N1`; the unconditional statement is already `P8A.p8_nonatt`):
no finite subset of `Q` attains the eight-center radius of `Q`. -/
theorem N2 (V : Finset Pt) (hV : ∀ v ∈ V, v ∈ Q) : rho 8 (V : Set Pt) < rho 8 Q := by
  rw [rho_eq]
  exact N1 V hV

end P8E
