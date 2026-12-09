# Exact global optimality of the eight-disk covering of the unit square

**Research handoff for Claude–Lean, 2026-12-05.** Separate project from the completed p=8 finite-nonattainment project. The primary goal is a new exact global covering theorem, not a second proof of nonattainment. Use Opus for mathematical discovery and the existing local research framework for verification. No requirement to use a single Lean file or a browser playground. Every new Lean source should start with the user's preferred `import MathLib` (use the spelling supported by the installed environment if the local project already uses `import Mathlib`).

## Start here

Read `CLAUDE_START.md`, `MATHEMATICS.md`, `GLOBAL_PROOF.md`, and `validation.txt`. The five-variable polynomial system, rational root box, cell geometry, exact equilibrium stress and a moving-contact neighborhood of coordinatewise radius 1/100 are new discovery results. They passed the included exact rational Python checks, but have **not been Lean verified**. The proof of global exclusion outside these neighborhoods is the outstanding mathematical step. The final decimal is not a global theorem.

The strongest route is to reuse the completed p=8 global minimizer localization, including its already verified 632 frontier boxes, then prove that each admissible region is covered by a certified local-optimality neighborhood or exclude the residual region. If the old frontier is already sufficiently narrow, no new far-field certificate is needed. Do not assume this containment; establish it using the actual local source and data. Since the earlier localization is for global minimizers, existence by compactness is sufficient to turn it into a global bound; it need not localize every feasible covering. Preserve all previous results.

## Exact target

The candidate is the unique real solution `(a,b,c,d,r)` in the explicit rational box in `data/exact_candidate_seed.json` of the five polynomial equations in `MATHEMATICS.md`. Its radius is approximately 0.26030010588652494367050864655163060377584407106. Prove that this radius is the least nonnegative radius of a covering of the closed unit square by eight equal closed Euclidean disks, with centers unrestricted in the plane. A root defined by a system plus isolation is an exact value; identifying it with the published degree-28 polynomial is desirable, but not logically necessary. Do not claim the equality from numerical overlap.

## Status distinctions

* Completed prior work (reported, not bundled): `P8A.p8_nonatt`, unconditional finite nonattainment, with localization and robust perturbation. Reuse locally; no redundant proof or compilation of unchanged artifacts.
* New Python-audited discovery: candidate existence/uniqueness in the box, covering radius of the specified configuration, strict local lower bound without assuming symmetry of competitors. The Python checker uses exact rational arithmetic for all acceptance tests; the frozen midpoint was originally obtained numerically.
* Open: global lower bound, proof-level comparison to the published univariate polynomial, Lean verification of the new obligations. No global theorem claimed by this handoff.

## Files

`data/` contains the unchanged Qinghua p=8 outputs (December 2 run), including archived coordinates, provenance, contact extraction and previous unsuccessful refinement, and the new `exact_candidate_seed.json`. `discovery/verify_candidate.py` and `interval.py` replay the exact root, geometry, stress and neighborhood checks; `validation.txt` records the actual run. `reference/` contains reusable p=9 proof-development notes and the p=8/p=9 source map. Original completed p=8 and p=9 Lean proof trees are not bundled; use the existing local repositories. No solver license is required for the included checker.

Run in a suitable Python environment:

```
python -m pip install -r requirements-discovery.txt
python discovery/verify_candidate.py
```

The discovery script is not a trusted proof; the certificate mathematics must be kernel-checked in Lean. Do not overwrite prior proof repositories. Verify the manifest before intake, retain the original package, and record the frozen theorem statement in the durable research journal. If a better layout is discovered, retain it with rigorous feasibility evidence and revise the candidate transparently rather than adding an unproved hypothesis.
