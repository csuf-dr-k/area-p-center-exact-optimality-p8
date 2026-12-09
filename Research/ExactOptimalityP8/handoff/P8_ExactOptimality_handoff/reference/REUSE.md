# Local proof resources and provenance

The following are recovered from prior project discussions; they are not actual checked source copies in this ZIP. Locate them on the user's existing Claude–Lean machine, verify exact declarations and hashes against the completed journals, and preserve them unchanged. The original sources/logs were unavailable in this handoff preparation environment.

## Completed Non-Attainment p=8

- Final theorem `P8A.p8_nonatt` (reported as `nonatt_of_frontier frontier_good`): every finite subset of Q has strictly smaller eight-center radius than the area optimum. Does not prove exact global radius.
- Existing source names: `P8Main.lean`, `P8Robust.lean`, `P8Assembly.lean`, `P8Rad.lean`, `P8LocC.lean`, `cert/P8Cert/Base.lean`, `cert/P8Cert/Final.lean`.
- The previous project was referred to as `Research/AttainmentP8`; locate final actual repository rather than assuming path. Reported audit runs `run-00138`–`run-00140`. Localization of global minimizers near Melissen–Schuur neighborhoods and robust perturbation is the key reusable result. Reported 632 frontier boxes. Actual box bounds and local labeling not available here; inspect them before asserting containment.

## Completed Optimality p=9

- `P9.main` exact unrestricted global optimum; `P9.L` lower bound; `P9.nonatt` finite nonattainment. 56 modules, 2,892 frontier theorems, 6,648 runC certificates reported. Commit d022790e91a5c5114ec9ae4c154754e1e6a3c42b. Project/repository `area-p-center-exact-optimality-p9`; local path may differ.
- `cert/P9Cert/Final.lean`, `Base.lean`, `Skel.lean`, `parts/`, `generators/fullA/`, `deliverables/`, `.autonomy/logs/`. Reuse contraction root isolation, interval algebra, moving witness and stress, modular far-field checking and compactness/projection results. `P9_Independent_Audit_20261206T010407625891Z_{compact,certificate_sources}.zip` reported available from that separate project.
- Included `P9_MATHEMATICS_reference.md` and `P9_GLOBAL_SEARCH_reference.md` are earlier discovery notes only, not final Lean proofs. Their p=9 nine-anchor argument does not transfer directly to p=8.

## Literature and data

- Melissen and Schuur, Improved Coverings of a Square with Six and Eight Equal Circles, Electronic Journal of Combinatorics 3 (1996), R32, section 3.2. Degree-28 polynomial data copied from Qinghua p=8 run. Available in the broader project as `MelissenSchuur1996.pdf`.
- Nurmela and Ostergard, Covering a Square with up to 30 Equal Circles, HUT-TCS-A62 (2000), local project source.
- Wu, Li, Lai, Hao, Qiu, A novel and efficient formulation and solution approach for the region coverage problem with identical circles, INFORMS JOC; official data source `INFORMSJoC/2025.1649`, exact commit and file hash in `data/archive_provenance.json`. Original Qinghua run `run_20261202T161607_413360Z` p008. The stored decimal radius is slightly too low for its stored coordinates; the exact rational radius computation is an upper bound, not global optimality evidence.
- Qinghua exact-candidate Lean proof `QHMain.lean` has reusable real Voronoi fan and edge lemmas. It deals with other p values and quadratic fields; p=8 requires general polynomial root/interval reasoning rather than direct quadratic-field arithmetic.
