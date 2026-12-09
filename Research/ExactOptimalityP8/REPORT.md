# ExactOptimalityP8 — research report (2026-12-06)

## RESULT

**Status: AXIOM-AUDITED** (journal status `PROVED_PENDING_RESEARCH_REVIEW`; formal checkpoints S0005 for the main theorem and S0006 for the final file).

- The strict check passed on the final file `P8EMain.lean` for `P8E.full`, `P8E.main`, `P8E.headline`, `P8E.bridge`, `P8E.L` and `P8E.N2`: `verify.sh` 0, `audit_theorem.sh` 0, independent raw `#print axioms` 0, raw report present.
- The axioms are exactly `[propext, Classical.choice, Quot.sound]`.
- No new certificate library and no configuration change were needed. The far-field part reuses the completed p = 8 library `P8Cert`, whose sources match their hash manifest and whose `.olean` files are up to date.
- RESEARCH-REVIEWED is not claimed: it requires your review.
- Nothing is committed to Git.

**Main theorem** (`parts/H_main.lean`, in `P8EMain.lean`):

```lean
theorem P8E.main : (∃ F : Fin 8 → Pt, (∀ i, F i ∈ Q) ∧ Cover Q F R8) ∧
    (∀ (F : Fin 8 → Pt) (s : ℝ), Cover Q F s → R8 ≤ s) ∧ rho 8 Q = R8 ∧
    IsLeast {s : ℝ | ∃ F : Fin 8 → Pt, Cover Q F s} R8
```

So `R8 ≈ 0.26030010588652494367050864655163060377584407` is the least radius for covering the closed unit square with eight equal closed disks, centers anywhere in the plane. `R8` is the `r`-coordinate of the unique solution of the frozen polynomial system in the frozen box (`C0`).

**Combined statement, including the optional polynomial bridge** (`parts/K_final.lean`):

```lean
theorem P8E.full : IsLeast {s : ℝ | ∃ F : Fin 8 → Pt, Cover Q F s} R8 ∧ rho 8 Q = R8 ∧ P8F.R_MS = R8 ∧
    P8F.P28 R8 = 0 ∧ (6507502647 / 25000000000 : ℝ) ≤ R8 ∧ R8 ≤ 2603001059 / 10000000000 ∧
    ∀ r : ℝ, (6507502647 / 25000000000 : ℝ) ≤ r → r ≤ 2603001059 / 10000000000 →
      P8F.P28 r = 0 → r = R8
```

- `P8F.R_MS = R8`: the Melissen–Schuur family optimum of the completed p = 8 project is the global optimum.
- `P8F.P28` is the degree-28 literature polynomial (coefficients identical to the handoff's `literature_p8_polynomial.json`). `R8` is its unique root in the literature isolating interval.

**Self-contained headline** (no reference to `R8`):

```lean
theorem P8E.headline : (∃! x : Fin 5 → ℝ, x ∈ Bx ∧ sys x = 0) ∧
    ∀ x : Fin 5 → ℝ, x ∈ Bx → sys x = 0 →
      IsLeast {s : ℝ | ∃ F : Fin 8 → Pt, Cover Q F s} (x 4) ∧ rho 8 Q = x 4
```

**Secondary result:** `P8E.N2 (V : Finset Pt) (hV : ∀ v ∈ V, v ∈ Q) : rho 8 (V : Set Pt) < rho 8 Q` (finite non-attainment; already known unconditionally as `P8A.p8_nonatt` from the completed project, re-derived here in one line).

## 1. Claim (frozen at intake, journal entry 4)

Eight closed disks share a radius `s`. Their centers `F : Fin 8 → ℝ × ℝ` are unrestricted in the plane, and repeats are allowed. They must cover the closed unit square `Q = [0,1]²`. Distances are explicit squared Euclidean distances, and a covering requires `0 ≤ s`.

`R8` is the `r`-coordinate of the unique solution `x* = (a, b, c, d, r)` of the system below in a given box. Here `H = 1/2`, `h = H − 2b`, `k = H − 2a`, `u = H − c`, `v = H − d − r`.

```
f1 = a² + b² − r²,  f2 = c² + h² − r²,  f3 = d² + k² − r²,  f4 = u² + v² − r²,  g = a·d·h·u − b·c·k·v
```

The box `Bx` is closed, with half-width `10⁻⁴⁰` in every coordinate, centred at the exact rational midpoint of `data/exact_candidate_seed.json` (`a ≈ 0.1556943957786453`, `b ≈ 0.2086034521470310`, `c ≈ 0.2467821882307625`, `d ≈ 0.1793933030364203`, `r ≈ 0.2603001058865249`).

- **Claim C0:** the system has exactly one solution in `Bx`.
- **Main theorem:** (U) some eight centers in `Q` cover `Q` at radius `R8`; (L) every covering of `Q` by eight disks of radius `s`, centers unrestricted, has `R8 ≤ s`. Hence `rho(8,Q) = R8`, and `R8` is the least covering radius.
- **Optional:** identification with `P8F.R_MS`; the degree-28 polynomial bridge (desirable, not required).
- **Not claimed:** global uniqueness of the optimal configuration.

Global optimality was open at intake.

## 2. Exact Lean definitions

`Pt`, `sqd`, `Q`, `Cover`, `Feas` and `rho` are the definitions `PC.*` of the completed p = 8 project (`Research/AttainmentP8/Core.lean`, embedded in `P8Cert.Base`). They are printed from the final file in `deliverables/stmt_print.txt`.

```lean
abbrev Pt := ℝ × ℝ
def sqd (u v : Pt) : ℝ := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2
def Q : Set Pt := {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1}
def Cover {p : ℕ} (S : Set Pt) (F : Fin p → Pt) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ v ∈ S, ∃ i, sqd v (F i) ≤ r ^ 2
def Feas (p : ℕ) (S : Set Pt) : Set ℝ := {r | ∃ F : Fin p → Pt, (∀ i, F i ∈ Q) ∧ Cover S F r}
noncomputable def rho (p : ℕ) (S : Set Pt) : ℝ := sInf (Feas p S)
```

The system (`parts/A_defs.lean`) and the root (`parts/C_root.lean`):

```lean
def f1 (a b _c _d r : ℝ) : ℝ := a ^ 2 + b ^ 2 - r ^ 2
def f2 (_a b c _d r : ℝ) : ℝ := c ^ 2 + (1 / 2 - 2 * b) ^ 2 - r ^ 2
def f3 (a _b _c d r : ℝ) : ℝ := d ^ 2 + (1 / 2 - 2 * a) ^ 2 - r ^ 2
def f4 (_a _b c d r : ℝ) : ℝ := (1 / 2 - c) ^ 2 + (1 / 2 - d - r) ^ 2 - r ^ 2
def g0 (a b c d r : ℝ) : ℝ :=
  a * d * (1 / 2 - 2 * b) * (1 / 2 - c) - b * c * (1 / 2 - 2 * a) * (1 / 2 - d - r)
def sys (x : Fin 5 → ℝ) : Fin 5 → ℝ := ![f1 (x 0) … (x 4), f2 …, f3 …, f4 …, g0 …]
def mQ : Fin 5 → ℚ := ![…]   -- the JSON midpoint, digit for digit
def Bx : Set (Fin 5 → ℝ) := {x | ∀ i, |x i - (mQ i : ℝ)| ≤ 1 / 10 ^ 40}

theorem C0 : ∃! x : Fin 5 → ℝ, x ∈ Bx ∧ sys x = 0
noncomputable def xs : Fin 5 → ℝ := Classical.choose C0.exists
noncomputable def R8 : ℝ := xs 4
```

`P8F.P28` and `P8F.R_MS` are from `Research/AttainmentP8/parts/Family.lean.part`: `P28` is the explicit degree-28 polynomial, and `R_MS = sInf {R | ∃ a b c d, MSFam a b c d R}` is the optimum of the Melissen–Schuur family.

## 3. Proof structure

| Stage | Content | Key declarations | Status |
|---|---|---|---|
| C0 | Existence and uniqueness of the root in `Bx`: verified rational interval evaluator (`PE.iv_sound`, reused from P9), exact slope matrix, rational preconditioner, Banach contraction (`ContractingWith`) with contraction `≤ 10⁻²⁰` and center residual `≤ 10⁻⁷⁵` | `P8E.C0` (`P8EA.lean`) | AXIOM-AUDITED (S0001) |
| U | The root, in the old orientation `(A,B,C,D) = (b,a,d,c)`, satisfies `P8F.MSFam`; `P8F.ms_cover` and `P8F.msC_mem` give eight centers in `Q` covering `Q` at radius `R8`. Also `rho 8 Q ≤ R8`, `P8F.R_MS ≤ R8`, and `N1` (finite `V` has `rho 8 V < R8`, via `P8F.ms_finite`). | `P8E.U` (`P8EB.lean`) | AXIOM-AUDITED (S0002) |
| S1 | Exact stress identity with 22 positive polynomial weights (`wc`, `wY`, `wZ`, `wM`, `wW`, own derivation): if 22 contact distances from arbitrary centers to moving contact points with the candidate's boundary coordinates are `≤ s`, then `R8² ≤ s` | `P8E.S1` (`P8EC.lean`) | AXIOM-AUDITED (S0003) |
| NF | Near field: every covering of `Q` whose centers lie in the rectangles `P8R.msBox i` (half-width 1/400 around the 6-decimal Melissen–Schuur centers) has `R8 ≤ r`. Ten moving witnesses (eight side tie points and two circumcenters); 92 Taylor-centred sign conditions decided by `decide +kernel` | `P8E.NF` (`P8ED.lean`) | AXIOM-AUDITED (S0004) |
| LOC | Localization from the completed p = 8 project: every **optimal** covering lies in the `msBox` rectangles after a symmetry of the square and a relabelling | `P8R.LocHyp`, proved by `P8A.loc_of_frontier P8A.frontier_good` (`P8Cert.Final`) | kernel-checked when `P8Cert` was built; audited here through `P8E.main` |
| MAIN | `le_rho`: an optimal covering exists (`PC.rho_attained`), is localized (LOC), transferred by `P8R.cover_transfer`, and NF gives `R8 ≤ rho 8 Q`. `L`: clipping (`PC.feas_eq_feasR2`) transfers this to unrestricted centers. `rho_eq`, `isLeast`, `main`, `headline`, `R_MS_eq`, `N2` | `parts/H_main.lean` | AXIOM-AUDITED (S0005; re-checked in S0006) |
| BRIDGE | `P8F.P28 R8 = 0`, `R8` in the literature interval, and the only root of `P28` there | `P8E.bridge` (`parts/J_bridge.lean`) | AXIOM-AUDITED (S0006) |
| FULL | `full := ⟨isLeast, rho_eq, R_MS_eq, bridge⟩` | `parts/K_final.lean` | AXIOM-AUDITED (S0006) |

**Mathematical route for (L).**
1. Compactness gives an optimal covering `F` with centers in `Q` at radius `rho 8 Q`.
2. The completed p = 8 certificate (277 kernel-checked modules) proves that every optimal covering, after one of the eight symmetries of the square and a relabelling, has center `i` in the rectangle `msBox i`. This is exactly the localization the near-field theorem needs, so no new far-field certificate was built.
3. In that region the ten moving witnesses lie in `Q`, and each is nearest to its designated owners (92 kernel interval checks). The covering therefore satisfies the 22 contact inequalities of S1 at `s = r²`, so `R8² ≤ r²`.
4. Hence `R8 ≤ rho 8 Q`. A covering with centers outside `Q` clips to one with centers in `Q` at the same radius, so the bound holds for unrestricted centers.

**The polynomial bridge.**
1. Elimination shows that `P28` is irreducible over ℚ, and that over `K = ℚ[r]/(P28)` the system has the shape-lemma form `a = pA(r)/DN`, `b = pB(r)/DN`, `c = pC(r)/DN`, `d = pD(r)/DN`, with integer polynomials of degree 27 and a 109-digit common denominator `DN`. They were found by modular Euclid, CRT and rational reconstruction, and verified exactly over ℚ.
2. In Lean, `id1 … idg` state `numerator = quotient · P28 r` for each equation (checked by `ring`). So whenever `P28 ρ = 0`, the shape point `xr ρ` solves `sys`.
3. `P28` changes sign on an interval of width `10⁻⁶⁰` (`norm_num`), so it has a root `ρ` there (intermediate value theorem). Kernel interval evaluation of the shape numerators shows `xr ρ ∈ Bx`.
4. Uniqueness in `Bx` (`C0`) gives `xs = xr ρ`, so `R8 = ρ` and `P28 R8 = 0`.
5. `P28 r − P28 s = (r − s)·DQ(r, s)`, where `DQ` is the synthetic-division quotient, and a kernel interval check gives `DQ ∈ [−32.94645, −32.94644]` on the literature box. So `P28` is strictly decreasing there, and `R8` is its only root in the interval.

## 4. Execution record

- **Environment** (`deliverables/lean_environment.txt`):
  - `Lean (version 4.37.0-rc1, x86_64-unknown-linux-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release)`.
  - `Lake version 5.0.0-src+0b77e12 (Lean version 4.37.0-rc1)`.
  - Mathlib v4.37.0-rc1 (rev `31ce06ea…`).
  - Toolchain, manifest and `lakefile.toml` unchanged; no `lake update`; no new Lake library.
- **Reused library.** `P8Cert` (`Research/AttainmentP8/cert`):
  - `cd Research/AttainmentP8/cert && nice -n 19 sha256sum -c ../deliverables/p8cert_manifest.sha256`: 277 files OK, exit 0.
  - `nice -n 19 lake build --no-build P8Cert.Final:olean`: "All targets up-to-date (18843 jobs)", exit 0.
- **Stage files** are built by `generators/build.py` from `parts/`. Every Lean command ran at niceness 19, through `researchctl` (which also lowers its own priority).

  | Theorem | File | Checkpoint | Runs (verify, audit, raw) |
  |---|---|---|---|
  | `P8E.C0` | `P8EA.lean` | S0001 | 00002–00004 |
  | `P8E.U` | `P8EB.lean` | S0002 | 00006–00008 |
  | `P8E.S1` | `P8EC.lean` | S0003 | 00010–00012 |
  | `P8E.NF` | `P8ED.lean` | S0004 | 00014–00016 |
  | `P8E.main`, `headline`, `L`, `N2`, `R_MS_eq` | `P8EMain.lean` before the bridge (sha256 `63154c80…`) | S0005 | 00018–00032 |

- **Final file.** `P8EMain.lean`, sha256 `d8a23af328166e7c025a7b3aac55697477db2662cf891a11715ed1c4f17860ba`, 755,470 bytes; imports `Mathlib` and `P8Cert.Final`.
  - `nice -n 19 lake env lean Research/ExactOptimalityP8/P8EMain.lean`: exit 0, no output: 83 s and peak resident memory 9.1 GB when run directly; 87 s in the journaled run 00033.
  - Strict checks, each `nice -n 19 /usr/bin/python3 tools/researchctl.py check Research/ExactOptimalityP8 --file P8EMain.lean --theorem <T>`:

  | Theorem | Result | Runs (verify, audit, raw) |
  |---|---|---|
  | `P8E.full` | **PASS: verify=0; audit=0; raw=0; raw-report=yes** | 00034, 00035, 00036 |
  | `P8E.main` | **PASS** | 00037, 00038, 00039 |
  | `P8E.headline` | **PASS** | 00040, 00041, 00042 |
  | `P8E.bridge` | **PASS** | 00043, 00044, 00045 |
  | `P8E.L` | **PASS** | 00046, 00047, 00048 |
  | `P8E.N2` | **PASS** | 00049, 00050, 00051 |

  `verify.sh` output: `RESULT: PASSED (no errors or warnings)`.
- **Statements printed from the final file** (`deliverables/stmt_print.txt`, a scratch copy of `P8EMain.lean` with `#check`/`#print` appended, exit 0): the elaborated types of `full`, `main`, `headline`, `L`, `bridge`, `R_MS_eq`, `N2`, `C0`, `U`, and the bodies of `R8`, `xs`, `sys`, `f1`–`f4`, `g0`, `Bx`, `mQ`, `Pt`, `sqd`, `Q`, `Cover`, `Feas`, `rho`, `P28`, `R_MS`, `msRadii`. All are as in §2.
- **Manifest.** `deliverables/source_manifest.sha256` covers the stage files, `parts/`, the generators, the bridge data, `discovery/check8.py` and the handoff ZIP. It was re-checked after the final strict checks: `sha256sum -c`, exit 0.
- **Journal.**
  - Six formal checkpoints, S0001–S0006. Each is a snapshot of the Lean sources; S0006 is 2.3 MB.
  - Conclusion `proved` recorded with `researchctl conclude` for `P8E.main` on the checked file hash.
  - Journal status: `PROVED_PENDING_RESEARCH_REVIEW`.

## 5. Axioms

Complete raw outputs (`deliverables/axioms.txt`):

```
'P8E.full' depends on axioms: [propext, Classical.choice, Quot.sound]      (run-00036)
'P8E.main' depends on axioms: [propext, Classical.choice, Quot.sound]      (run-00039)
'P8E.headline' depends on axioms: [propext, Classical.choice, Quot.sound]  (run-00042)
'P8E.bridge' depends on axioms: [propext, Classical.choice, Quot.sound]    (run-00045)
'P8E.L' depends on axioms: [propext, Classical.choice, Quot.sound]         (run-00048)
'P8E.N2' depends on axioms: [propext, Classical.choice, Quot.sound]        (run-00051)
'P8E.R_MS_eq' depends on axioms: [propext, Classical.choice, Quot.sound]   (run-00032, before the bridge was added)
'P8E.NF' depends on axioms: [propext, Classical.choice, Quot.sound]        (run-00016, P8ED.lean)
'P8E.S1' depends on axioms: [propext, Classical.choice, Quot.sound]        (run-00012, P8EC.lean)
'P8E.U' depends on axioms: [propext, Classical.choice, Quot.sound]         (run-00008, P8EB.lean)
'P8E.C0' depends on axioms: [propext, Classical.choice, Quot.sound]        (run-00004, P8EA.lean)
```

`#print axioms` follows every constant the theorem uses, including those imported from `P8Cert`.

- **Audit result:** PASSED.
- **Policy:** only `propext`, `Classical.choice` and `Quot.sound` are allowed.
- **Forbidden constructs:** no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `macro` or `notation` in `parts/` or `P8EMain.lean`. No `set_option` either.
- **Kernel decisions:** `decide +kernel` (105 uses in code) on the rational interval evaluator `PE`.

## 6. Fidelity review (Lean statement vs. frozen claim)

- **Objects.**
  - `Pt = ℝ × ℝ`.
  - Distance is the explicit squared Euclidean `sqd`, not Mathlib's sup metric `dist` on `ℝ × ℝ`.
  - `Q` is closed, and the disks are closed (`≤ r ^ 2`).
  - `Cover` requires `0 ≤ r`.
- **The system and the box.**
  - `f1 … f4` and `g0` expand to the frozen formulas (with `h, k, u, v` substituted) and to the JSON equation strings.
  - The coordinate order is `a b c d r`.
  - `mQ` equals the JSON midpoint character for character. `Bx` is closed, with half-width exactly `10⁻⁴⁰`.
- **The radius.**
  - `R8 = xs 4`, where `xs` is the witness of `C0 : ∃! x, x ∈ Bx ∧ sys x = 0`. Uniqueness makes `xs` *the* root, not an arbitrary choice.
  - `headline` states the result for every solution in `Bx` without `Classical.choose`.
- **Centers.**
  - In (L), `L`, `main`, `IsLeast`, `headline` and `full`, the centers `F : Fin 8 → Pt` are unrestricted and may repeat.
  - Clipping into `Q` happens inside the proof (`PC.feas_eq_feasR2`), not in the statement.
  - `Feas`/`rho` constrain centers to `Q`, the convention fixed in the frozen claim.
- **Quantifiers.**
  - `main` states (U) `∃ F, (∀ i, F i ∈ Q) ∧ Cover Q F R8` and (L) `∀ F s, Cover Q F s → R8 ≤ s`.
  - It also states `rho 8 Q = R8` and `IsLeast {s | ∃ F : Fin 8 → Pt, Cover Q F s} R8`.
  - `full` repeats the least-radius and `rho` parts and adds the optional identifications. It is not weaker than `main`: (U) with centers in `Q` is in `main`.
- **Optional parts.**
  - `R_MS_eq : P8F.R_MS = R8`.
  - `bridge`: the coefficients of `P8F.P28` equal the JSON `coefficients_ascending`, and the interval endpoints equal the JSON interval.
- **No hypothesis was added and no statement was changed.** `main`, `full`, `bridge`, `L` and `C0` take no hypotheses beyond those of the frozen claim. The only conditional results (`LocHyp`, `NF`, `S1`) are discharged by kernel-checked proofs.
- **Edge cases.**
  - `s < 0` is excluded by `Cover`.
  - Coincident centers are included.
  - All eight symmetric images and every relabelling are handled inside the proof (`P8R.dsym`, `Equiv.Perm (Fin 8)` in `LocHyp`).
  - `Q` and `Feas 8 Q` are nonempty, so the `sInf` is not vacuous.
  - `N2` includes `V = ∅`.
- **Reuse is an exact match.**
  - The `PC`, `P8F` and `P8R` sections embedded in `P8Cert/Base.lean` match their hand-written sources line for line.
  - The old orientation is `(A,B,C,D) = (b,a,d,c)`. In it, the four `MSFam` contact equations are `f1, f3, f2, f4`, and `fam` uses them in that order.
- **Independent review.** A separate reviewer, a subagent given only the frozen claim and the sources and told not to run Lean, reached the same conclusion on every point above ("faithful"; no problem found). Its additional findings:
  - an independent 150-digit Newton refinement puts the root `4.8·10⁻⁸¹` from the midpoint, with Jacobian determinant ≈ −0.00685;
  - there is no name shadowing, and every file that uses bare `Q`/`Cover`/`Pt`/`rho` opens `PC`;
  - the only instances are the proved `IsClosed Bx` and `Nonempty Bx` in `C_root`;
  - the imported `P8Cert` sources contain no `sorry`, `admit`, `axiom` or `native_decide`. Their only options are `linter.mathlibStandardSet false` and `maxHeartbeats 0`, both elaboration-only.
- **Not claimed.** RESEARCH-REVIEWED requires your review.

## 7. Limitations and trust base

- **Trusted:**
  - the Lean 4.37.0-rc1 kernel, including GMP-accelerated natural-number arithmetic used by `decide +kernel`;
  - Mathlib v4.37.0-rc1;
  - the statement definitions in §2;
  - the `P8Cert` `.olean` files. They were produced by `lake build` from the hashed sources (`Research/AttainmentP8/deliverables/p8cert_manifest.sha256`) and kernel-checked then. Lake confirms they are up to date with those sources. `#print axioms` follows the dependencies into them.
- **Not trusted:** all generators.
  - The generators are my own code: `gen_root.py`, `gen_stress.py`, `gen_nf.py`, `gen_bridge.py`, `generators/bridge/*.py`, `discovery/check8.py`.
  - They only propose data. Lean re-checks every identity (`ring`, `linear_combination`) and every enclosure (`decide +kernel` through the proved-sound evaluator).
- **The handoff ZIP's Python code was never executed.** Its JSON data were read as input only.
- **Dependence on the earlier project.** The far field is the earlier `P8Cert` certificate: a computational proof of about 1 GB of kernel-checked Lean. A conventional proof of the localization step was not attempted.
- **Not claimed:** uniqueness of the optimal configuration (the handoff excludes it), and RESEARCH-REVIEWED.
- **Cost.** Checking the final file takes about 85 s and 9 GB once `P8Cert` is built. Rebuilding `P8Cert` from source is the expensive part, as recorded in `Research/AttainmentP8/REPORT.md`.
- **Margins.** The near-field conditions have a minimum relative Taylor margin of 0.918. The bridge's enclosures have relative margin ≈ 1 against the box half-width. The root `C0` lies about `5·10⁻⁸¹` from the box center, by an advisory Python computation; Lean proves only membership in the box.

## 8. Files

- `P8EA.lean` … `P8ED.lean`: stage files for C0, U, S1 and NF.
- `P8EMain.lean`: the final file (all parts).
- `parts/`: the sources.
  - `A_defs`: definitions.
  - `B_iv`: interval evaluator, reused verbatim from P9.
  - `C_rootdata`, `C_root`: C0.
  - `D_ub`: U, root bounds, `fam`, `N1`.
  - `E_stress`: S1.
  - `G_nf`: NF.
  - `H_main`: assembly.
  - `J_bridge`: the polynomial bridge.
  - `K_final`: `full`.
- `generators/`: own code, untrusted.
  - `gen_root.py`: C0 data.
  - `gen_stress.py`: S1.
  - `gen_nf.py`, `pe.py`: NF.
  - `gen_bridge.py`, `bridge/`: the bridge data pipeline (see `bridge/README.md`).
  - `build.py`: stage files.
- `discovery/check8.py`: independent numeric and symbolic checks.
- `deliverables/`:
  - `source_manifest.sha256`;
  - `lean_environment.txt`;
  - `stmt_print.txt`;
  - `axioms.txt`;
  - `P8_exact_review_package.zip`, a compact independent review package (see its `README_REVIEW.md`).
- `PROGRESS.md`: the operational journal, generated by `researchctl`.
