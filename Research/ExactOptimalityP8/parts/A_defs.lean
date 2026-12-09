/-!
# ExactOptimalityP8: the root system and the frozen isolating box

Variables `x 0 … x 4` = `a b c d r`, `H = 1/2`, `h = H - 2b`, `k = H - 2a`, `u = H - c`, `v = H - d - r`
(handoff `MATHEMATICS.md` §2).  The box is centred at the exact rational midpoint of
`data/exact_candidate_seed.json`, half-width `10⁻⁴⁰` in every coordinate.  The plane, the square, coverings
and `rho` are the definitions `PC.*` of the completed p = 8 project, imported from the `P8Cert` library in the
stage files that need them.
-/

namespace P8E

/-! ## The root system -/

noncomputable def f1 (a b _c _d r : ℝ) : ℝ := a ^ 2 + b ^ 2 - r ^ 2
noncomputable def f2 (_a b c _d r : ℝ) : ℝ := c ^ 2 + (1 / 2 - 2 * b) ^ 2 - r ^ 2
noncomputable def f3 (a _b _c d r : ℝ) : ℝ := d ^ 2 + (1 / 2 - 2 * a) ^ 2 - r ^ 2
noncomputable def f4 (_a _b c d r : ℝ) : ℝ := (1 / 2 - c) ^ 2 + (1 / 2 - d - r) ^ 2 - r ^ 2
noncomputable def g0 (a b c d r : ℝ) : ℝ :=
  a * d * (1 / 2 - 2 * b) * (1 / 2 - c) - b * c * (1 / 2 - 2 * a) * (1 / 2 - d - r)

/-- The system as a map `ℝ⁵ → ℝ⁵` (coordinates `0 … 4` = `a b c d r`). -/
noncomputable def sys (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![f1 (x 0) (x 1) (x 2) (x 3) (x 4), f2 (x 0) (x 1) (x 2) (x 3) (x 4),
    f3 (x 0) (x 1) (x 2) (x 3) (x 4), f4 (x 0) (x 1) (x 2) (x 3) (x 4),
    g0 (x 0) (x 1) (x 2) (x 3) (x 4)]

/-- Center of the isolating box (the exact rational midpoint of the frozen claim). -/
def mQ : Fin 5 → ℚ :=
  ![3892359894466132844129150406717775580146988581922347833599569455269667095384589 / 25000000000000000000000000000000000000000000000000000000000000000000000000000000,
    162971446989867964271922551722102522767689576589445566220062748177855245921283 / 781250000000000000000000000000000000000000000000000000000000000000000000000000,
    493564376461524971911472484567175483105400739471422484742548921430751541740811 / 2000000000000000000000000000000000000000000000000000000000000000000000000000000,
    17939330303642032658504922529494120043602253734054616846745483265132641181396511 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000,
    26030010588652494367050864655163060377584407105988691790762263654205796133745859 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000]

/-- The closed isolating box, half-width `10⁻⁴⁰` in every coordinate. -/
def Bx : Set (Fin 5 → ℝ) := {x | ∀ i, |x i - (mQ i : ℝ)| ≤ 1 / 10 ^ 40}

end P8E
