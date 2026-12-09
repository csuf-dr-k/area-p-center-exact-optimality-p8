/-!
# Combined statement: exact optimality of the 8-disk covering and the polynomial bridge

`full` collects the main results in one declaration: `R8` is the least radius of a covering of the closed
unit square by eight equal closed disks with unrestricted centers, it equals the p-center radius `rho 8 Q`
and the Melissen–Schuur family optimum `P8F.R_MS`, and it is the unique root of the degree-28 literature
polynomial `P8F.P28` in the literature isolating interval.
-/

namespace P8E

open PC

theorem full : IsLeast {s : ℝ | ∃ F : Fin 8 → Pt, Cover Q F s} R8 ∧ rho 8 Q = R8 ∧ P8F.R_MS = R8 ∧
    P8F.P28 R8 = 0 ∧ (6507502647 / 25000000000 : ℝ) ≤ R8 ∧ R8 ≤ 2603001059 / 10000000000 ∧
    ∀ r : ℝ, (6507502647 / 25000000000 : ℝ) ≤ r → r ≤ 2603001059 / 10000000000 →
      P8F.P28 r = 0 → r = R8 :=
  ⟨isLeast, rho_eq, R_MS_eq, bridge⟩

end P8E
