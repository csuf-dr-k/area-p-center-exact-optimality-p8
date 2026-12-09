# Status and limitations — AttainmentP8 (updated 2026-12-04: P8-NONATT proved)

## Outcome

**Research label: NONATTAINMENT_PROVED, pending your research review.** P8-NONATT holds: `P8A.p8_nonatt : PC.P8_NONATT` (no hypotheses, AXIOM-AUDITED, REPORT §24); P8-ATT is false. (Earlier blocks below keep their original wording.)
**Lean status of the new theorems: AXIOM-AUDITED.** None is RESEARCH-REVIEWED; that label needs your review.

### Update 2026-12-04, latest (stage N05, full program approved with "Approve as proposed"; REPORT §24)

1. **P8-NONATT proved (AXIOM-AUDITED):** `P8A.p8_nonatt : PC.P8_NONATT` in `cert/P8Cert/Final.lean` (sha256 `b8ea2e87…a04920`), strict check PASS runs 00138–00140, axioms `[propext, Classical.choice, Quot.sound]`.
2. **Certificates:** all 632 frontier boxes, 2,242,850 exact nodes, 31,338,065 instructions, 1,226 radial leaves, in 276 modules plus `P8Cert.Base` (995 MB); every module built with zero errors and warnings; library-level confirmation build clean; module manifest `p8cert_manifest.sha256`.
3. **Not proved:** optimality of the Melissen–Schuur covering (`ρ₈(Q) = R_MS`); it is not needed.
4. **Limitations:** the trust base includes the `.olean` files produced by `lake build` (the strict check re-elaborates only the final file; `#print axioms` covers all imported declarations); the certificate library is about 1 GB and is git-ignored (regenerable, hashes in the manifest); RESEARCH-REVIEWED needs your review.

### Update 2026-12-03 (stage N04, your choice "Size reduction pilot"; REPORT §22)

1. **`P8LocC.lean` (AXIOM-AUDITED):** decoder-generic runner `P8X.runD` (sound for every decoder) and compact decoder `P8X.decK`: single-side contractions and hexadecimal literals; `P8X.runC_sound`.
2. **`P8CompPilot.lean` (AXIOM-AUDITED, 12.2 MB):** the 20 earlier pilot subtrees from their exact frontier boxes, 22,146 nodes, 474 bytes per node (first pilots about 1,000); `P8A.pilot_good` certifies 20 frontier boxes. Same instruction stream: 0.49 of the bytes.
3. **Generator finding:** an exact lookahead at fallback nodes was needed (60,086 → 22,146 nodes).
4. **Kernel time per node unchanged** (about 65–75 ms under load); radial leaves measured (about 5–10% of the projected kernel time), not rewritten.
5. **Projection for the remaining 610 frontier boxes:** about 0.95 GB of Lean and about 35–40 kernel-hours; still needs the two authorizations.
6. The research label stays **INCONCLUSIVE**.

## Decision needed (REPORT §23; decided 2026-12-04: full program)

1. **Stop here.**
2. **Full program (recommended if you want the proof):** certificates for the remaining 610 frontier boxes with the compact encoding. Needs a multi-module `lakefile.toml` target and a checkpoint cap of roughly 1.5 GB; about 1 GB of generated files also raises a storage and Git question.
3. **Kernel-time reduction first.** No new authorizations needed.

### Update 2026-12-03 (stage N03, your choice "Formal assembly"; REPORT §20)

1. **`P8Assembly.lean` (AXIOM-AUDITED):** `P8A.nonatt_of_frontier` — if each of 632 explicit frontier boxes is good for the localization goal, then P8-NONATT. Proved from the p = 8 anchor labeling (`P8A.anchor_relabel`), the root box (`P8A.root_ok`), a kernel-checked root-to-frontier skeleton (`P8A.skel_ok`, 5,980 instructions) and `P8R.nonatt_of_loc`. Acceptance link: `P8A.acc_good`, `acc0_good`, `acc1_good`.
2. **`P8AccPilot.lean` (AXIOM-AUDITED, 6.2 MB):** the two acceptance subtrees (frontier boxes 628 and 227; 9,160 nodes, 655 radial leaves, 21 acceptance regions) are certified, giving `P8A.nonatt_of_rest`: P8-NONATT follows from pure exclusion certificates for the other 630 frontier boxes.
3. **Finding:** the frontier must consist of the exact boxes of the Lean skeleton (the C++ engine contracts at a threshold 1.1·10⁻¹⁰ below the Lean one); the 20 pilot subtree theorems therefore do not discharge frontier boxes directly.
4. **Still missing:** the certificates of the 630 remaining frontier boxes (about 2.2 GB, about 40 kernel-hours), which need the two authorizations.
5. The research label stays **INCONCLUSIVE**.

## Decision needed (REPORT §21; superseded by §23)

1. **Stop here.**
2. **Size reduction and a second pilot from exact frontier boxes (recommended next).** No new authorizations needed.
3. **Full program:** certificates for the 630 remaining frontier boxes. This needs a multi-module `lakefile.toml` target and a much higher checkpoint cap.

### Update 2026-12-01, later (stage N02-b, your choice "Formalize radial leaf"; REPORT §18)

1. **`P8Rad.lean` (AXIOM-AUDITED):** the near-field leaf, `P8Rad.radial_excl`. Polynomial witnesses, KKT weights, one global spectral certificate for the cubic term, and a short per-box check. No Taylor theorem and no fourth-derivative grid.
2. **`P8NearPilot.lean` (AXIOM-AUDITED, 3.1 MB):** four subtrees with radial leaves (3,840 nodes, 27,467 instructions, 91 radial leaves) are kernel-checked; radial leaves enter the unchanged P8Loc checker as regions through `P8N.rad_good`.
3. **Cost:** global certificate about 6.5 min once, about 5.5 s per radial leaf; the 1,815 radial leaves of the full tree add about 2.8 kernel-hours to the 37 h of the far field.
4. **Still missing:** the p = 8 anchor-labeling theorem and assembly, the acceptance link to `P8Robust`, and the full certificate (which needs the authorizations).
5. The research label stays **INCONCLUSIVE**.

## Decision needed (REPORT §19; superseded by §21)

1. **Stop here.**
2. **Formal assembly without the full certificate (recommended if continuing):** anchor labeling, root and frontier skeleton, acceptance link, and the implication from the subtree certificates to `LocHyp` and P8-NONATT. No new authorizations needed.
3. **Size reduction and a second pilot.** No new authorizations needed.
4. **Full program.** This needs a multi-module `lakefile.toml` target and a much higher checkpoint cap.

### Update 2026-12-01 (stage N02-a, your choice "Lean pilot"; REPORT §16)

1. **`P8Loc.lean` (AXIOM-AUDITED):** the p = 8 certificate checker with soundness theorem `P8X.runP3_sound`, ported from the p = 6 checker, with a new anchor-contraction instruction.
2. **`P8Pilot.lean` (AXIOM-AUDITED, 19.7 MB):** 16 sample subtrees (19,620 nodes, 312,371 instructions) are kernel-checked; `P8X.pK_good` holds for each root.
3. **Measured:** about 61 ms of kernel time and 1.0 KB of source per node (p = 6: 33 ms and 0.28 KB). Extrapolated full certificate: about 2.2 GB and 37 kernel-hours. A compact contraction encoding should roughly halve the size.
4. **Still missing:** radial leaves in Lean, the p = 8 anchor-labeling theorem with the assembly, and the full certificate (which needs the authorizations).
5. The research label stays **INCONCLUSIVE**.

## Decision needed (REPORT §17; superseded by §19)

1. **Stop here.**
2. **Formalize the near-field (radial) leaf (recommended if continuing).** No new authorizations needed.
3. **Compact encoding and a second pilot.** No new authorizations needed.
4. **Full program.** This needs a multi-module `lakefile.toml` target and a much higher checkpoint cap.

### Update 2026-12-01, later (stage N01-f, your choice "Rigorous-mode count"; numerical only; REPORT §14)

1. **A sound node test closes the localization.** The new engine `discovery/loc8r.cpp` justifies every exclusion by a valid argument with outward rounding and accepts only inside the exact Lean `msBox` images. It closed the full tree at `R_MS` in **2,159,681 nodes** (float engine: 2,182,725). All subtrees closed.
2. **0 soundness violations** in 22,855 sampled configurations from excluded regions. As untrusted evidence this supports `LocHyp`, hence P8-NONATT via `P8R.nonatt_of_loc`. It is not a proof.
3. **Correction.** The linear Lagrangian leaf needs no curvature remainder (its witness moves affinely). The certified near-field leaf expands to third order at the optimum (certified `K₀ = 28.6`) with a certified fourth-derivative bound.
4. **Lean scale at p = 6 rates:** about 9.5·10⁶ instructions, 0.60 GB, 20 kernel-hours; the per-node Lean cost for p = 8 is not yet measured.
5. The research label stays **INCONCLUSIVE**.

## Decision needed (REPORT §15; superseded by REPORT §17)

1. **Stop here.**
2. **Lean pilot (recommended if continuing).** Build a p = 8 certificate generator and a Lean checker for the W/E/N/G node types, and check sample subtrees under the current cap, to measure real per-node Lean cost. No new authorizations needed.
3. **Formalize the near-field theorem** (the radial-leaf argument). No new authorizations needed.
4. **Full program.** About 2.2 million nodes, roughly 0.6 GB of Lean. Needs a multi-module `lakefile.toml` target and a higher checkpoint cap.

### Update 2026-12-01 (stage N01-e, your choice "Exact far-field count"; numerical only; REPORT §12)

1. **Exhaustive float count of the full localization tree** at threshold `R_MS`, by a C++ port of the node test (`discovery/loc8.cpp`, validated against the Python engine): **3,507,469 nodes** with the original lookahead split, **2,182,725 nodes** with an improved split (all 16 coordinates, width guard 0.1). Every subtree closed in both runs.
2. **Prototype defect fixed.** The Python node test lacked the anchor labeling ("facility k covers anchor k"), so wrongly labeled exact copies of MS could never be excluded and that tree was infinite (2 of 730 subtrees hit the depth guard). The labeling is sound for `LocHyp`; the theorem and `LocHyp` are unchanged.
3. **Where the cost is.** About one third of the nodes are near MS, two thirds further out. The heavy far-field subtrees surround near-tight census competitors (`R_MS + 5·10⁻⁴` to `+1.1·10⁻³`), so that cost is intrinsic.
4. **Lean scale at p = 6 rates.** About 9.6·10⁶ instructions, 0.61 GB of source, 20 kernel-hours with the improved split. This is a lower estimate, because the float node test is optimistic.
5. The research label stays **INCONCLUSIVE**.

## Decision needed (REPORT §13; superseded by REPORT §15)

1. **Stop here.**
2. **Rigorous-mode count (recommended if continuing).** Make the C++ node test sound (intervals, exact rational samples, curvature remainder, certified radial constants) and recount. This measures the real certificate size. No new authorizations needed.
3. **Formalize the near-field theorem now.** It is new verified machinery and needs no new authorizations; the far field remains.
4. **Full program.** This needs a multi-module `lakefile.toml` target and a higher checkpoint cap: a certificate of roughly 0.6 GB or more. It is a multi-week effort.

### Update 2026-11-30, later (stage N01-d, your choice "Run near-field probe"; numerical only; REPORT §10)

1. **Correction.** The critical cone at MS is **7-dimensional**, not 3. The four corner contacts are only weakly active. This explains the linear-leaf stalls near the optimum.
2. **Box-centred second-order leaves fail.**
3. **What works: expanding the KKT Lagrangian at the optimum.** A third-order bound covers a sup-cube of half-width about 0.01 (Frobenius-certifiable) to 0.02 (sampled constant). Cancellation between contacts is essential.
4. **Radial leaves** with per-box LP multipliers, plus cuts at the faces of that cube, close the near-field shell in floating point.
5. **The far field is now the binding cost.** The full localization tree is estimated at about 10⁶–10⁷ float nodes, heavy-tailed. That is roughly a 0.3–2.8 GB Lean certificate at p = 6 rates.
6. The research label stays **INCONCLUSIVE**.

## Decision needed (REPORT §11; superseded by REPORT §13)

1. **Stop here.**
2. **Far-field count first (recommended if continuing).** Port the node test to C++, improve splitting, and get an exhaustive float count of the full localization tree. No new authorizations needed.
3. **Formalize the near-field theorem now.** This reduces `LocHyp` to a coarser localization at scale 0.01. It is new verified machinery; the far field remains.
4. **Full program.** This needs a multi-module `lakefile.toml` target and a higher checkpoint cap. It is a multi-week effort with uncertain feasibility.

### Update 2026-11-30 (stage N01-c, your choice "Robust step + probe first")

1. **Robust non-rigidity, proved (AXIOM-AUDITED, `P8Robust.lean`).** Take any eight centers, each within `1/400` per coordinate of the corresponding (rounded) Melissen–Schuur center. If they cover the square at a radius `R ≤ 0.2604`, then `ρ₈(V) < R` for every finite `V ⊆ Q`. Nothing is assumed about symmetry, optimality or contact structure (`P8R.ms_robust`).
2. **Reduction of the open problem, proved.** Let `LocHyp` say: every optimal covering of the square lies, after a symmetry of the square and a relabeling, in those boxes. Then `LocHyp ⟹ P8-NONATT` (`P8R.nonatt_of_loc`). One boxed optimal covering is already enough (`P8R.nonatt_of_boxed_opt`). **A local optimality certificate is therefore not logically needed.** The only remaining obligation is the localization statement `LocHyp`.
3. **Localization probe (numerical only, not a proof); see §7.**
   - The Melissen–Schuur covering is a nondegenerate strict local minimum in all 16 dimensions.
   - A census of 900,000 local searches found nothing below `R_MS`.
   - At least eight competing local minima lie within `+10⁻³` of `R_MS`.
   - The far-field branch-and-bound grows moderately: about gap^-2.7 to gap^-3.3 with Lagrangian leaves and lookahead.
   - The **near field does not close** with the p = 6 machinery. Just outside the robust boxes the excess is about `10⁻⁶`, and in 16 dimensions linear Lagrangian leaves stall there. Ball-shaped acceptance, as used for p = 6, is far worse.
   - Proving `LocHyp` therefore needs a new kind of verified leaf, and it is not a compute-only task. Decision options are in §8.


## 8. Decision needed (before the near-field probe; superseded)

1. **Stop here.** This keeps the strongest results proved:
   - no finite `V` attains `R_MS`;
   - `P8-ATT ⟹ ρ₈(Q) < R_MS`;
   - `ρ₈(Q) = R_MS ⟹ P8-NONATT`;
   - `LocHyp ⟹ P8-NONATT`, with robust non-rigidity for every unsymmetric covering near MS.
2. **Near-field probe (recommended next step if you want to continue).** Design and float-test the second-order leaf, and run a full localization-mode float search (`hybrid8.py … loc`) with acceptance at the robust boxes. This settles feasibility before any large Lean work. It needs no new authorizations and is moderate in size, about one session.
3. **Launch the full program now.** This means porting the p = 6 localization engine (Lagrangian leaf, segmented packed certificates, anchors) to 16-D, plus the new near-field leaf and a certificate of about 10⁶ or more instructions. It needs authorizations (i) and (ii) above. It is a multi-week effort, and its feasibility is uncertain.

## 9. Limitations

1. The dichotomy is **not decided**. It hinges on `LocHyp`, or equivalently for this purpose `ρ₈(Q) ≥ R_MS` together with localization. Both are open here.
2. **Probe results are untrusted floating-point evidence.** The census is heuristic: it cannot rule out an unseen lower configuration, though 900,000 starts found none.
3. The handoff's diagnostic scripts were **not executed** (untrusted-ZIP rule). Independent re-implementations were used.
4. The generic S02 tools (sandwich, weighted variance, hypergraph soundness) are proved but unused by the final results, because the positive route is impossible at `R_MS`.
5. `R_MS` is defined through the 4-D family with constraints at the reflected points `(0,2b)` and `(2a,0)`. The true 16-D contact functions differ: they are moving bisector vertices, which is why the 16-D multipliers differ from the 4-D ones. At the optimum all fourteen true contacts are tight at `R_MS` (to 10⁻⁵²), so the two descriptions agree there. This is numerical, not Lean-proved, and no theorem depends on it.
6. **Near-field probe and far-field count (REPORT §10, §12) are untrusted floating-point evidence.** The node test is optimistic relative to a rigorous one; the tree size depends on the split strategy; the Lean-scale figures extrapolate p = 6 rates.
7. **Rigorous-mode count (REPORT §14) comes from unverified C++.** Its exclusions are sound arguments with outward rounding, checked by sampling, enclosure tests and agreement with the float engine. The fourth-derivative certificate is an interval computation over about 5·10⁶ cells. The radial leaf is tried only where the float screen succeeds.
8. **Lean pilot (REPORT §16):** 0.9% of the tree, without radial leaves or acceptance; costs are extrapolated from it. The dyadic anchors and the threshold 0.260300107 are not yet connected to `LocHyp` by an anchor-labeling theorem.


---

## Earlier status (2026-11-28)


## Outcome

**Research label: INCONCLUSIVE** for the frozen dichotomy (neither P8-ATT nor P8-NONATT is proved).
**Lean status of the new theorem: AXIOM-AUDITED.** It is not RESEARCH-REVIEWED; that label needs your review.

### Major mathematical finding (formally verified)

**No finite demand set attains the Melissen–Schuur (1996) radius.** The handoff's preferred route was a finite witness `V` with `ρ₈(V) = ρ₈(Q) = R_cand`. That route is **impossible**:

- `ρ₈(Q) ≤ R_MS`, and
- `ρ₈(V) < R_MS` for **every** finite `V ⊆ [0,1]²`.

Here `R_MS` is the least radius of the Melissen–Schuur symmetric eight-disk family, and `R_lo < R_MS ≤ R_lo + 10⁻³⁰` with `R_lo = 0.260300105886524943670508646551`. The packaged degree-28 polynomial has a root within `10⁻³⁰` of `R_MS`.

Consequences, also in Lean:

- **P8-ATT ⟹ ρ₈(Q) < R_MS.** Finite attainment would mean the 1996 covering is not optimal.
- **ρ₈(Q) = R_MS ⟹ P8-NONATT.** More generally, if *any* member of the family is area-optimal, finite attainment fails.

**What remains:** exactly one inequality, `ρ₈(Q) ≥ R_MS`. This is global optimality of the eight-disk covering of the square, which is open as far as this project knows. With it, `nonatt_of_eq` gives P8-NONATT unconditionally.

By the theorem above, **no finite-demand lower bound can ever certify `ρ₈(Q) ≥ R_MS`**. Every bound of the form "`ρ₈(V) ≥ r`" for a finite `V` has `r < R_MS`. A proof of the missing inequality therefore needs a continuous argument, such as the localization, local-certificate and robust-improvement pipeline used for p = 6.

## 5. Fidelity review

- **`P8_ATT` / `P8_NONATT`.** These match the frozen statements: `Finset` `V`, membership in `Q`, strict `<`, unchanged quantifiers. `rho` is the infimum of feasible radii with centers in `Q`. `rho_eq_rhoIS` proves it equals the literal `inf_F sup_v min_i` formula for `p > 0`, `S ⊆ Q`, with `sup ∅ = 0`.
- **No hypotheses were added to any theorem about the frozen claim.** The conditional results keep their condition visible in the statement: `ρ₈(Q) = R_MS`, or "some family member is optimal".
- **Meaning of `R_MS`.** It is the least radius over the Melissen–Schuur symmetric configurations of Fig. 3b that satisfy the four contact inequalities, within an explicit parameter box. That box contains the paper's configuration: the rational member is within 10⁻³⁰ of it.
  - Lean-proved: `R_lo < R_MS ≤ R_lo + 10⁻³⁰`, and the packaged polynomial has a root in the same interval.
  - Numerical only (80 digits, `discovery/hiprec.py`): the family optimum has all four contacts tight plus stationarity, and is a root of the packaged polynomial to about 10⁻⁸⁰.
  - **Not Lean-proved:** that `R_MS` equals the paper's algebraic number exactly, and that the root in the bracket is unique. Neither is used by any theorem. They matter only for naming `R_MS` "the 1996 radius".
- **Polynomial transcription.** The coefficients were compared against `pdftotext` of the supplied paper, pp. 4–5, with signs restored. They match the JSON.

## 6. Limitations

1. The dichotomy is **not decided**. It hinges on `ρ₈(Q) ≥ R_MS` (global optimality), which is open here.
2. Non-rigidity is proved for the symmetric family, not for unsymmetric coverings near it. This is not needed for `nonatt_of_eq`: if `ρ₈(Q) = R_MS`, the family's own optimum is an optimal covering. A localization-style proof would, however, need a robust unsymmetric version, as p = 6 did (`ms_robust`).
3. The candidate-disproof search was weak: a crude unsymmetric 16-D Nelder–Mead multistart, 600 runs, found nothing below `R_cand` (best 0.2606508). This is not evidence of optimality.
4. The handoff's diagnostic scripts were **not executed** (untrusted-ZIP rule). Independent re-implementations were used.
5. The generic S02 tools (sandwich, weighted variance, hypergraph soundness) are proved. They are not used by the final result, because the positive route is impossible at `R_MS`.

## 7. Decision needed (next stage N01)

The handoff's next stage is "establish `ρ₈(Q)` rigorously". Following the p = 6 template, that means:

1. A robust, unsymmetric non-rigidity theorem near the MS configuration. This is a new Lean component of moderate size.
2. A verified global branch-and-bound **localization** over 16 dimensions: every covering of radius ≤ `R_hi` lies, up to symmetry, near the MS configuration.
3. A local quadratic-growth certificate.

Together these would give **NONATTAINMENT_PROVED**. For scale, step 2 for p = 6 (12 dimensions) needed 452,646 kernel-checked instructions and about 1 h of kernel time at 11.5 GB. Step 2 for p = 8 is expected to be substantially larger, and its feasibility is uncertain. This is a multi-day program, so it is left for your decision. The other option is to stop at the present conditional result.

