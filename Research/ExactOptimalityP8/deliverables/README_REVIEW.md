# Independent review package — exact optimal 8-disk covering of the unit square

**Claim.** Let `R8` be the `r`-coordinate of the unique solution, in the frozen box `Bx` (half-width `10⁻⁴⁰`), of

```
a² + b² = r²,   c² + (½ − 2b)² = r²,   d² + (½ − 2a)² = r²,   (½ − c)² + (½ − d − r)² = r²,
a·d·(½ − 2b)(½ − c) = b·c·(½ − 2a)(½ − d − r).
```

Then `R8 ≈ 0.26030010588652494367` is the least radius `s` for which eight closed disks of radius `s`, with centers anywhere in the plane, cover `[0,1]²`. It is also the unique root of the degree-28 literature polynomial `P28` in `[6507502647/25000000000, 2603001059/10000000000]`.

## What to read

1. `REPORT.md` §1–§2 (claim and definitions) and §6 (fidelity review).
2. `stmt_print.txt`: the elaborated statements of `P8E.full`, `P8E.main`, `P8E.headline`, `P8E.L`, `P8E.bridge`, `P8E.C0` and the bodies of every definition they use, printed by Lean from the final file.
3. `axioms.txt`: the raw `#print axioms` lines.
4. `P8EMain.lean`, or the `parts/` it concatenates.
   - Hand-written statements: `A_defs`, `D_ub`, `H_main`, `K_final`.
   - Generated proof data: `C_rootdata`, `E_stress`, `G_nf`, `J_bridge`.

## How to re-check

The check needs the MathResearch Lake project, pinned to Lean 4.37.0-rc1 and Mathlib v4.37.0-rc1, with the existing `P8Cert` library built from the sources hashed in `Research/AttainmentP8/deliverables/p8cert_manifest.sha256`. Run from the project root:

```bash
cd Research/AttainmentP8/cert && nice -n 19 sha256sum -c ../deliverables/p8cert_manifest.sha256 && cd -
nice -n 19 lake build --no-build P8Cert.Final:olean
cd Research/ExactOptimalityP8 && nice -n 19 sha256sum -c deliverables/source_manifest.sha256 && cd -
nice -n 19 lake env lean Research/ExactOptimalityP8/P8EMain.lean
nice -n 19 ./verify.sh Research/ExactOptimalityP8/P8EMain.lean
nice -n 19 ./audit_theorem.sh Research/ExactOptimalityP8/P8EMain.lean P8E.full
```

Expected results:
- every hash is OK;
- "All targets up-to-date";
- `lake env lean` exits 0 with no output (about 85 s, about 9 GB);
- `verify.sh` reports `RESULT: PASSED`;
- the audit reports `[propext, Classical.choice, Quot.sound]`.

## Trust base

- **Trusted:** the Lean kernel, Mathlib, the definitions printed in `stmt_print.txt`, and the `P8Cert` library. That library is the completed p = 8 localization certificate, kernel-checked when it was built.
- **Untrusted:** every generator (`generators/`, `discovery/`). They only propose data that Lean re-checks.
- **Never executed:** the handoff ZIP's Python code.
