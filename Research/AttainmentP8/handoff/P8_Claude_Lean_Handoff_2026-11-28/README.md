# p=8 finite attainment/non-attainment: Claude--Lean research hand-off

**Date:** 2026-11-28. **Status:** RESEARCH PLAN; neither theorem is claimed proved.

## Mission

Decide whether the adversarial eight-center problem on the unit square admits a **finite demand set whose optimal eight-center radius equals the continuous-area optimal radius**. The working hypothesis is attainment; non-attainment is a legitimate alternative. Develop and verify the mathematics *incrementally* in the external Claude--Lean environment, and preserve a complete independent audit trail for later review.

The fixed problem is Euclidean distance, closed unit square, **freely located eight facilities** (not a grid-restricted candidate set). The finite demand set is an arbitrary finite subset of the square. Do not conflate this with the ordinary (continuous-demand) eight-circle covering problem.

## Essential result to target

Let `Q = [0,1]^2`, and for any finite `V subset Q` let `rho_p(V)` be the minimum radius that covers `V` by `p` centers in `Q`. Define `rho_p(Q)` analogously for the full square.

- **ATTAINMENT:** `exists finite V subset Q, rho_8(V) = rho_8(Q)`.
- **NON-ATTAINMENT:** `forall finite V subset Q, rho_8(V) < rho_8(Q)`.

The two claims are mutually exclusive and jointly exhaustive (classical logic), although a research run may terminate **INCONCLUSIVE**.

**Efficient positive route:** find an exact radius `R`, eight centers that cover all of `Q` at radius `R`, and a finite demand set `V` that **cannot** be covered with eight centers of any radius `r < R`. These two certificates prove *simultaneously* that `R=rho_8(V)=rho_8(Q)`; a prior global-optimality proof for the continuous covering is unnecessary.

**Caution:** It is generally WRONG to try to show that `V` cannot be covered at radius `R`, because `Q` itself is covered at `R`. The obstruction is to every *strictly smaller* radius. See `docs/03_ATTAINMENT_CERTIFICATES.md`.

## Starting geometric candidate

Melissen and Schuur (1996), *Improved Coverings of a Square with Six and Eight Equal Circles*, Section 3.2, Figure 3b, report a two-reflection-symmetry eight-circle covering at

`R_cand = 0.2603001058865249436705086465516306037758...`.

They derive a degree-28 polynomial for the radius from a quarter-square pentagon geometry, five quadratic contact equations, a stationarity condition and Groebner elimination. **The paper's candidate is not a published proof of global optimality.** Its 28-degree polynomial does NOT alone establish the existence of the correct geometric branch or global covering. The exact coefficient array is in `reference/p8_radius_polynomial.json` (transcribed from the supplied PDF, numerically checked, and given an exact-rational derivative/sign interval check).

## Package contents

| File | Purpose |
|---|---|
| `docs/01_MATHEMATICAL_SPECIFICATION.md` | Unambiguous minimax quantities, exact theorem statements, compactness and finite approximation lemmas. |
| `docs/02_P8_GEOMETRY_AND_LITERATURE.md` | Candidate p=8 geometry, provenance and source limitations. |
| `docs/03_ATTAINMENT_CERTIFICATES.md` | Rigorous finite hypergraph certificate, exact weighted geometric edge certificates and positive proof. |
| `docs/04_NONATTAINMENT_AND_DISPROOF.md` | Universal negative theorem route, p=6 lessons, and candidate-disproof distinction. |
| `docs/05_INCREMENTAL_CLAUDE_LEAN_PROTOCOL.md` | Stage-by-stage proof construction, checking, correction and progression. |
| `docs/06_REUSABLE_ARCHITECTURE.md` | General p framework, proposed Lean module separation and future extensions. |
| `docs/07_INDEPENDENT_REFEREE_PROTOCOL.md` | Source-and-certificate audit requirements for independent verification. |
| `docs/08_FIRST_CLAUDE_MESSAGE.md` | Ready-to-paste research bootstrap message. |
| `reference/p8_radius_polynomial.json` | Exact 29 integer coefficients in ascending degree order and candidate root bracket. |
| `reference/MelissenSchuur1996.pdf` | Primary source, supplied by the researcher. |
| `reference/HUT-TCS-A62.pdf` | Supporting numerical covering study, supplied by the researcher. |
| `reference/P8_Figure3b.png` | Cropped reference configuration from page 5 of the primary source (not exact coordinate data). |
| `scripts/check_candidate_polynomial.py` | Exact-rational bracket/sign diagnostic for the reported polynomial. Not a Lean proof. |
| `scripts/check_hypergraph.py` | Independent combinatorial diagnostic for a supplied finite edge list. Not a Lean proof. |
| `certificates/PROPOSED_CERTIFICATE_FORMAT.json` | Proposed portable input format; currently contains no witness. |
| `deliverables/README.md` | Deliverable and provenance conventions after a research run. |

## Key inherited context: p=6

The previously reviewed p=6 theorem is the universal strict inequality `forall finite V subset Q, rho_6(V)<rho_6(Q)`. The local p=6 work is reported under theorem `P6M.p6_finite_nonattainment`, with source hash

`bcab0641373eec989381ca4237682dc8023cb0a05d27d6723964f04629ebd012`

and an accepted audit of its compiled source, recorded axiom inventory `propext`, `Classical.choice`, `Quot.sound`. Its major strategies were global localization, local optimality certificates, robust contact improvement and a finite-demand slack argument. **This package does not contain the p=6 Lean sources or logs**: their recorded validation should not be represented as fresh execution or used as a proved imported theorem until the sources are available in the new environment. Do not rerun unchanged, source-hash-matched p=6 proofs just for reassurance; inspect the existing audit records and reuse only properly verified general lemmas.

## Explicit scope limits

No p=8 finite witness, exact eight-center coordinates, complete contact graph, polynomial root isolation proof, certified full-square covering or verified SAT/Lean obstruction is included. These are *research outputs to construct*, not hidden assumptions. The package is a specification and reproducible development protocol, not an asserted completed p=8 proof.

**Research outcome labels:** `ATTAINMENT_PROVED`, `NONATTAINMENT_PROVED`, `CANDIDATE_RADIUS_DISPROVED`, `INCONCLUSIVE`.
