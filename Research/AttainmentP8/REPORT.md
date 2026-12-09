# AttainmentP8 — research report (2026-11-28; updated 2026-11-30 after the near-field probe, 2026-12-01 after the far-field count, the rigorous-mode count, the Lean pilot and the Lean radial leaf, and 2026-12-03 after the formal assembly and the size-reduction pilot; 2026-12-04: P8-NONATT proved)

## Outcome

**Research label: NONATTAINMENT_PROVED, pending your research review.** The frozen dichotomy is decided: **P8-NONATT holds** (`P8A.p8_nonatt : PC.P8_NONATT`, no hypotheses, AXIOM-AUDITED; §24). Consequently P8-ATT is false. (Until 2026-12-03 the label was INCONCLUSIVE; the stage updates below keep their original wording.)
**Lean status of the new theorems (including `P8Loc.lean`, `P8Pilot.lean`, `P8Rad.lean`, `P8NearPilot.lean`, `P8Assembly.lean`, `P8AccPilot.lean`, `P8LocC.lean`, `P8CompPilot.lean` and the certificate library `cert/P8Cert` with `P8A.p8_nonatt`): AXIOM-AUDITED.** None is RESEARCH-REVIEWED; that label needs your review.

### Update 2026-12-04, latest (stage N05, your choice "Approve as proposed" for the full program; details in §24)

1. **P8-NONATT is proved in Lean (AXIOM-AUDITED).** `P8A.p8_nonatt : PC.P8_NONATT` in `cert/P8Cert/Final.lean`: for every finite `V ⊆ [0,1]²`, `ρ₈(V) < ρ₈(Q)`. The theorem has no hypotheses; the statement and all definitions it uses are those of `P8Main.lean`, unchanged. Strict check PASS (runs 00138–00140); raw `#print axioms` is `[propext, Classical.choice, Quot.sound]`.
2. **How.** `P8A.nonatt_of_frontier` (§20) reduces P8-NONATT to 632 box certificates. All of them are now kernel-checked: the two acceptance subtrees (localization goal) and 630 exclusion subtrees, **2,242,850 exact nodes, 31,338,065 instructions and 1,226 radial leaves** in the library `P8Cert` (276 modules plus `P8Cert.Base`, 995 MB).
3. **Verification protocol (approved 2026-12-04).** `lake build` of every module (each module is kernel-checked when built) with zero errors and warnings, logs kept; a library-level confirmation build; the full strict check of the final theorem file (its `#print axioms` covers all imported declarations); a SHA-256 manifest of all modules (`deliverables/p8cert_manifest.sha256`).
4. **Not proved:** that the Melissen–Schuur covering is optimal (`ρ₈(Q) = R_MS`). The localization accepts coverings inside the robust boxes without excluding them, and the robust theorem gives non-attainment there without computing `ρ₈(Q)`.
5. **RESEARCH-REVIEWED** needs your review of the statement and of the verification protocol.

### Update 2026-12-03 (stage N04, your choice "Size reduction pilot"; details in §22)

1. **Certificate size halved (AXIOM-AUDITED, `P8LocC.lean`).** A decoder-generic runner `P8X.runD` is proved sound for every decoder; the compact decoder stores a contraction as the changed side and its new value instead of a whole rectangle, and literals are hexadecimal. On the same instruction stream the literals take **0.49** of the bytes.
2. **Second pilot from exact frontier boxes (AXIOM-AUDITED, `P8CompPilot.lean`, 12.2 MB).** The 20 subtrees of the first pilots, now rooted at their exact frontier boxes: **22,146 nodes, 474 bytes of source per node** (first pilots about 1,000). `P8A.pilot_good` certifies 20 of the 630 frontier boxes still needed by `P8A.nonatt_of_rest`.
3. **Generator finding.** Without changes the exact certificate had 60,086 nodes: in three subtrees the exact test failed at a few large nodes and the unguided fallback exploded. An exact lookahead at fallback nodes brought it to 22,146, 9% fewer than the C++ tree.
4. **Kernel time per node is unchanged** (about 65–75 ms under heavy machine load), and radial leaves were measured but not rewritten: they are about 5–10% of the projected kernel time.
5. **Updated projection for the remaining frontier boxes:** about **0.95 GB** of Lean (was 2.2 GB) and about 35–40 kernel-hours. It still needs the two authorizations of §8.
6. The research label stays **INCONCLUSIVE**. Decision options are in §23.

### Update 2026-12-03 (stage N03, your choice "Formal assembly"; details in §20)

1. **P8-NONATT is reduced in Lean to explicit box certificates (AXIOM-AUDITED, `P8Assembly.lean`).** `P8A.nonatt_of_frontier`: if each of 632 explicit boxes (the subtree roots of the localization tree) is good for the localization goal, then P8-NONATT holds. Here "good" means: every covering at radius ≤ 0.260300107 with its centres in the box, labeled so that facility k covers anchor k, lies after a square symmetry and a relabeling in the robust boxes of §6. The proof combines:
   - the p = 8 anchor-labeling theorem (seven anchors, eight facilities);
   - the root box;
   - a kernel-checked root-to-frontier tree (5,980 instructions);
   - `P8R.nonatt_of_loc`.
2. **Acceptance link proved.** A box whose image under a symmetry of the square and a relabeling lies in `P8R.msBox` is good for the localization goal (`P8A.acc_good`). Both acceptance boxes of the tree pass this check exactly.
3. **The two acceptance subtrees are certified (`P8AccPilot.lean`, AXIOM-AUDITED).** Frontier boxes 628 and 227, the only ones with acceptance leaves, are checked with 9,160 nodes, 655 radial leaves and 21 acceptance regions. Hence `P8A.nonatt_of_rest`: **P8-NONATT follows from pure exclusion certificates for the other 630 frontier boxes.** Each of those must show that no anchor-labeled covering at radius ≤ 0.260300107 has its centres in the box. Optimality and acceptance no longer appear in what remains.
4. **Finding: the frontier must consist of exact boxes.** The C++ engine contracts with a threshold 1.1·10⁻¹⁰ below the Lean one, so its boxes can be a few units of 2⁻³⁰ too tight. The Lean frontier is therefore the exact boxes reached by the tree. Only 13 of the 632 lie inside the rounded C++ boxes, so the 20 pilot subtree theorems of §16 and §18 do not discharge frontier boxes directly. Re-solving from the exact boxes takes seconds.
5. **What remains is computation:** certificates for the 630 remaining frontier boxes, all of a kind the checker already verifies; the untrusted C++ run indicates that every one closes. By §16–§18 that is about 2.2 GB and 40 kernel-hours, and it needs the two authorizations of §8. Until then P8-NONATT is not proved.
6. The research label stays **INCONCLUSIVE**. Decision options are in §21.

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

### Update 2026-11-30, later (stage N01-d, your choice "Run near-field probe"; numerical only; details in §10)

1. **Correction.** The critical cone of the Melissen–Schuur minimax is **7-dimensional**, not 3 as reported in §7 and S0006. The four corner contacts are only weakly active. This is why linear leaves stall near the optimum.
2. **Box-centred second-order leaves do not work**, contrary to the design proposed in §7.
3. **What works: expanding the KKT Lagrangian at the optimum.** One third-order Taylor certificate covers a sup-cube of half-width about 0.01 (Frobenius-certifiable) to 0.02 (sampled constant) around MS. Cancellation between contacts is essential.
4. **Radial leaves.** Combined with per-box LP multipliers and cuts at the faces of that cube, radial leaves close the near-field shell in floating point.
5. **The far field is now the binding cost.** Estimates put the full localization tree at roughly 10⁶–10⁷ float nodes, heavy-tailed. That is a Lean certificate of roughly 0.3–2.8 GB at p = 6 rates.
6. The research label stays **INCONCLUSIVE**. New decision options are in §11.

### Update 2026-12-01, later (stage N02-b, your choice "Formalize radial leaf"; details in §18)

1. **The near-field (radial) leaf is proved in Lean (AXIOM-AUDITED, `P8Rad.lean`).** `P8Rad.radial_excl`: if a near-field certificate passes twelve global checks and a box passes a short per-box check, then **no configuration in that box covers the square** at radius ≤ 0.260300107. It needs no Taylor theorem and no fourth-derivative grid: the witness points are explicit polynomials (third-order Taylor polynomials of the exact witnesses, rounded), so the kernel only checks rational data.
2. **One global certificate suffices.** The KKT multipliers alone close the near field: KKT-only radial leaves give 60,314 nodes on the 14 near-field roots against 60,312 with per-box LP multipliers. The cubic term is bounded once, for all displacements, by a spectral certificate in Hessian-normalized coordinates (equivalent constant `K₀ = 28.60`; C++ 28.57).
3. **Radial leaves enter the existing checker unchanged.** A bridge lemma (`P8N.rad_good`) maps a tree box through the square symmetry and facility relabeling, so each radial leaf becomes a region of `P8X.runP3`; `P8Loc.lean` is not modified.
4. **First near-field certificates are kernel-checked (AXIOM-AUDITED, `P8NearPilot.lean`, 3.1 MB).** Four subtrees with radial leaves: **3,840 nodes, 27,467 instructions and 91 radial leaves, all certified** (`P8N.pK_good`).
5. **Cost.** The global near-field certificate takes about 6.5 min of kernel time once; each radial leaf about 5.5 s. The 1,815 radial leaves of the full tree would add about 2.8 kernel-hours to the 37 h of §16, so **the near field does not change the feasibility picture**.
6. **Still missing for a proof of `LocHyp`:** the p = 8 anchor-labeling theorem with the root and frontier assembly, the link from the two acceptance boxes to `P8Robust`, and the full certificate (which needs the two authorizations).
7. The research label stays **INCONCLUSIVE**. Decision options are in §19.

### Update 2026-12-01 (stage N02-a, your choice "Lean pilot"; details in §16)

1. **The p = 8 certificate checker is proved (AXIOM-AUDITED, `P8Loc.lean`).** It ports the p = 6 checker to 8 facilities: witness, contraction, split, empty box, Lagrangian leaf, region and anchor instructions. It adds an anchor-contraction instruction. Its soundness theorem `P8X.runP3_sound` passed the strict check.
2. **First p = 8 localization certificates are kernel-checked (AXIOM-AUDITED, `P8Pilot.lean`, 19.7 MB).** 16 sample subtrees of the rigorous-mode tree (19,620 nodes, 312,371 instructions) are proved free of anchor-labeled coverings at radius ≤ 0.260300107 (`P8X.pK_good`). The strict check passed, with about 20 min per compile.
3. **Measured cost.** About **61 ms of kernel time and 1.0 KB of source per node**. 91% of the instructions are contractions, at 15.9 instructions per node, against 4.4 for p = 6.
4. **Extrapolated to the full 2.16-million-node tree:** about **2.2 GB of Lean and 37 kernel-hours**. The p = 6-rate estimate was 0.6 GB and 20 h. A compact contraction encoding should roughly halve the size.
5. **Still missing for a proof of `LocHyp`:**
   - the near-field (radial) leaves in Lean;
   - the p = 8 anchor-labeling theorem and the root/frontier assembly;
   - the link from the acceptance boxes to `P8Robust`;
   - a multi-module build with the two authorizations.
6. The research label stays **INCONCLUSIVE**. Decision options are in §17.

### Update 2026-12-01, later (stage N01-f, your choice "Rigorous-mode count"; numerical only; details in §14)

1. **A sound node test closes the localization.** A new engine (`discovery/loc8r.cpp`) justifies every exclusion by a valid argument evaluated with outward rounding, and accepts only inside the exact Lean `msBox` images. It closed the full localization tree at threshold `R_MS` in **2,159,681 nodes**, all subtrees, against 2,182,725 for the float engine (-1.1%).
2. **No soundness violations.** 22,855 random configurations drawn from excluded regions all had covering radius above the threshold (or broke the anchor labeling). As untrusted evidence, this supports `LocHyp` and hence, by the proved reduction of §6, **P8-NONATT**. It is not a proof: the engine is unverified C++.
3. **Correction to §12.6.** The linear Lagrangian leaf needs **no curvature remainder**. Its witness point moves affinely with the configuration, so each squared distance equals its linearization plus a nonnegative square. Only rounding had to be handled.
4. **New certified near-field leaf.** Expand the KKT Lagrangian to third order at the optimum, with the exact third-derivative tensor there and a certified fourth-derivative bound over cubes around it. The cubic term costs about 20% of the quadratic one, using a certified constant `K₀ = 28.6` (float estimate 26.2).
5. **Lean scale** (p = 6 rates): about 9.5·10⁶ instructions, **0.60 GB**, 20 kernel-hours. This is no longer a lower estimate for the node count itself, but the per-node Lean cost is still extrapolated from p = 6.
6. The research label stays **INCONCLUSIVE**. New decision options are in §15.

### Update 2026-12-01 (stage N01-e, your choice "Exact far-field count"; numerical only; details in §12)

1. **A finite number now replaces the estimate.** A C++ port of the localization node test (`discovery/loc8.cpp`, validated against the Python engine at node, subtree and frontier level) ran the **full localization tree to completion** at threshold `R_MS`:
   - with the original lookahead split: **3,507,469 nodes**, every subtree closed;
   - with an improved split (lookahead over all 16 coordinates with a width guard): **2,182,725 nodes**, every subtree closed.
2. **Prototype defect found and fixed.** The node test of `hybrid8.py` never imposed the anchor labeling "facility k covers anchor k". Without it, wrongly labeled exact copies of the optimum can never be excluded, so **that tree is infinite**: the first C++ run got stuck at depth 400 in 2 of 730 subtrees, at the diagonally reflected copy of MS. Imposing the labeling is sound for `LocHyp` (the anchors are more than 2L apart and `LocHyp` allows a relabeling), and the anchored tree (3,507,469 nodes) is about 30% smaller than the part of the anchor-free tree that was explored before the stuck subtrees were stopped (4,940,494 nodes). The theorem and `LocHyp` are unchanged.
3. **Where the cost is.** About one third of the nodes lie within sup-distance 0.05 of MS, two thirds further out. The heavy far-field subtrees surround the near-tight **competitor local minima** of the census (`R_MS + 5·10⁻⁴` to `+1.1·10⁻³`). That cost is intrinsic to the problem, not a splitting artefact.
4. **Lean scale.** At p = 6 rates the improved tree means about 9.6·10⁶ instructions, **0.61 GB** of Lean source and **20 kernel-hours** (p = 6: 0.45·10⁶ instructions, 28.6 MB, 57 min). The float node test is optimistic, so a rigorous certificate will be larger by a factor not yet measured.
5. The research label stays **INCONCLUSIVE**. New decision options are in §13.

### Major mathematical finding (formally verified)

**No finite demand set attains the Melissen–Schuur (1996) radius.** The handoff's preferred route was a finite witness `V` with `ρ₈(V) = ρ₈(Q) = R_cand`. That route is **impossible**:

- `ρ₈(Q) ≤ R_MS`, and
- `ρ₈(V) < R_MS` for **every** finite `V ⊆ [0,1]²`.

Here `R_MS` is the least radius of the Melissen–Schuur symmetric eight-disk family, and `R_lo < R_MS ≤ R_lo + 10⁻³⁰` with `R_lo = 0.260300105886524943670508646551`. The packaged degree-28 polynomial has a root within `10⁻³⁰` of `R_MS`.

Consequences, also in Lean:

- **P8-ATT ⟹ ρ₈(Q) < R_MS.** Finite attainment would mean the 1996 covering is not optimal.
- **ρ₈(Q) = R_MS ⟹ P8-NONATT.** More generally, if *any* member of the family is area-optimal, finite attainment fails.

**What remains (as of 2026-11-28; superseded 2026-12-04, §24: P8-NONATT is now proved by the localization route, without this inequality):** exactly one inequality, `ρ₈(Q) ≥ R_MS`. This is global optimality of the eight-disk covering of the square, which is open as far as this project knows. With it, `nonatt_of_eq` gives P8-NONATT unconditionally.

By the theorem above, **no finite-demand lower bound can ever certify `ρ₈(Q) ≥ R_MS`**. Every bound of the form "`ρ₈(V) ≥ r`" for a finite `V` has `r < R_MS`. A proof of the missing inequality therefore needs a continuous argument, such as the localization, local-certificate and robust-improvement pipeline used for p = 6.

## 1. Original claim (frozen; journal entry `spec_ready`)

- `Q = [0,1]²` (closed), Euclidean distance, eight freely located centers `F : Fin 8 → Q`.
- `ρ₈(S) = inf_F sup_{v∈S} min_i ‖v − F_i‖`, with `sup ∅ = 0`.
- **P8-ATT:** ∃ finite `V ⊆ Q` with `ρ₈(V) = ρ₈(Q)`.
- **P8-NONATT:** ∀ finite `V ⊆ Q`, `ρ₈(V) < ρ₈(Q)`.
- `V` ranges over *all* finite subsets, of any cardinality, with real coordinates, including `∅`.

## 2. Exact Lean statements (`P8Main.lean`, sha256 `3ff8f3be…cea579`)

```lean
def PC.sqd (u v : Pt) : ℝ := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2      -- Pt := ℝ × ℝ
def PC.Q : Set Pt := {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1}
def PC.Cover (S : Set Pt) (F : Fin p → Pt) (r : ℝ) : Prop := 0 ≤ r ∧ ∀ v ∈ S, ∃ i, sqd v (F i) ≤ r ^ 2
def PC.Feas (p) (S) : Set ℝ := {r | ∃ F : Fin p → Pt, (∀ i, F i ∈ Q) ∧ Cover S F r}
noncomputable def PC.rho (p) (S) : ℝ := sInf (Feas p S)
def PC.P8_ATT : Prop := ∃ V : Finset Pt, (∀ v ∈ V, v ∈ Q) ∧ rho 8 ↑V = rho 8 Q
def PC.P8_NONATT : Prop := ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 8 ↑V < rho 8 Q

noncomputable def P8F.msC (a b c d : ℝ) : Fin 8 → Pt :=
  ![(a,b), (1-a,b), (a,1-b), (1-a,1-b), (c,1/2), (1-c,1/2), (1/2,d), (1/2,1-d)]
def P8F.MSFam (a b c d R : ℝ) : Prop :=
  1/5 ≤ a ≤ 11/50 ∧ 3/20 ≤ b ≤ 4/25 ∧ 17/100 ≤ c ≤ 19/100 ∧ 49/200 ≤ d ≤ 1/4 ∧ 13/50 ≤ R ≤ 261/1000 ∧
  a^2 + b^2 ≤ R^2 ∧ c^2 + (2b - 1/2)^2 ≤ R^2 ∧ (2a - 1/2)^2 + d^2 ≤ R^2 ∧
  (c + R - 1/2)^2 + (1/2 - d)^2 ≤ R^2          -- (chained ≤ written out as conjunctions in Lean)
def P8F.msRadii : Set ℝ := {R | ∃ a b c d, MSFam a b c d R}
noncomputable def P8F.R_MS : ℝ := sInf msRadii

theorem P8F.headline :
    (R_lo < R_MS ∧ R_MS ≤ R_hi) ∧ rho 8 Q ≤ R_MS ∧
    (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 8 ↑V < R_MS) ∧
    (P8_ATT → rho 8 Q < R_MS) ∧ (rho 8 Q = R_MS → P8_NONATT)
--  R_lo = 260300105886524943670508646551 / 10^30,  R_hi = 260300105886524943670508646552 / 10^30
theorem P8F.nonatt_of_fam : (∃ a b c d, MSFam a b c d (rho 8 Q)) → P8_NONATT
theorem P8F.ms_finite : MSFam a b c d R → ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 8 ↑V < R
theorem P8F.ms_cover  : MSFam a b c d R → Cover Q (msC a b c d) R
theorem P8F.fidelity  : ∃ r, P28 r = 0 ∧ |R_MS - r| < 1 / 10^30
```

The elaborated forms printed by Lean are in the compile log `run-00044-lean.txt` (the `#print`/`#check` footer).

## 3. Proof map

| Mathematical step | Lean |
|---|---|
| `ρ` equals the literal inf–sup–min formula (fidelity of the definition) | `PC.rho_eq_rhoIS` |
| Free centers in ℝ² give the same radii (clipping) | `PC.feas_eq_feasR2`, `PC.sqd_clip_le` |
| Optimal centers exist; `ρ(V) ≤ ρ(Q)`; ATT ⟺ ¬NONATT | `PC.rho_attained`, `PC.rho_le_rho_Q`, `PC.P8_ATT_iff_not_NONATT` |
| Sandwich, weighted variance and hypergraph soundness (S02; kept for reuse) | `PC.sandwich`, `PC.edge_far`, `PC.le_rho_of_noncolorable` |
| Strict triangle lemma (scaled barycentric identity) | `P8F.tri_identity`, `P8F.fan_tri` |
| Seven-sector fan of the quarter square, apex `(3/10,1/3)`. Every point is strictly inside the disk about `(a,b)`, `(c,½)` or `(½,d)`, or is one of `(0,0)`, `(0,2b)`, `(2a,0)`, `(c+R,½)` | `P8F.fan7`, `P8F.fan_strict`, `P8F.quarter` |
| Reflection to the whole square | `P8F.fold` |
| Every family member covers `Q` at radius `R` | `P8F.ms_cover` |
| Non-rigid perturbation `msC (a−ε) b (c+ε) (d−ε)`: corner and `(0,2b)` go to `(a,b)` moving left; `(2a,0)` goes to `(½,d)` moving down; `(c+R,½)` goes to `(c,½)` moving right | `P8F.ms_pointwise` |
| Pointwise strictness ⟹ `ρ(V) < R` for finite `V` (ε chosen from `V`) | `P8F.rho_lt_of_pointwise` |
| No finite `V` attains any member radius | `P8F.ms_finite` |
| Rational member at `R_hi` (45-digit rationals) | `P8F.ms_witness` |
| Lagrangian certificate: no member has `R ≤ R_lo` | `P8F.ms_lower` |
| `R_MS` attained (compactness), bracket, main theorem and corollaries | `P8F.R_MS_spec`, `P8F.main`, `P8F.att_lt`, `P8F.nonatt_of_eq`, `P8F.nonatt_of_fam`, `P8F.headline` |
| Published polynomial: root in the same bracket (intermediate value theorem, exact signs) | `P8F.P28`, `P8F.P28_root`, `P8F.fidelity` |

**Why the perturbation works.** Every member is a covering, and the fan argument shows that only the 14 contact points can be uncovered at radius `< R`. The four in the quarter are listed above; reflections give the other ten. At each contact point the assigned disk moves toward it, so `|x − F_i(ε)|² = R² − ε(2·(…) − ε) < R²` for small ε. Every other point is strictly covered, so a small enough ε, chosen from `V`, works. ε must depend on `V`. The perturbed configuration does **not** cover `Q` at radius `< R`, as the numerics confirm (`discovery/rigidity_check.py`).

## 4. Execution

- **Environment.** Lean 4.37.0-rc1, Lake 5.0.0, Mathlib `v4.37.0-rc1`. No toolchain or configuration change. Single self-contained file, imports only Mathlib. Details in `deliverables/lean_environment.txt`.
- **Compile.** `lake env lean Research/AttainmentP8/P8Main.lean` (run-00044): exit 0, PASS, 25.2 s, no warnings.
- **Strict check** (`researchctl check`: `verify.sh` + `audit_theorem.sh` + independent raw `#print axioms`), same source hash, runs 00045–00077. **PASS (verify=0, audit=0, raw=0, raw-report=yes)** for:
  - `P8F.headline`, `P8F.main`, `P8F.fidelity`, `P8F.P28_root`
  - `P8F.ms_finite`, `P8F.ms_cover`, `P8F.nonatt_of_fam`, `P8F.ms_lower`, `P8F.ms_witness`
  - `PC.P8_ATT_iff_not_NONATT`, `PC.rho_eq_rhoIS`
- **Axioms.** Every report is `[propext, Classical.choice, Quot.sound]` (`deliverables/axiom_inventory.txt`). The source scan finds no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `unsafe` or `extern`.
- **Checkpoints.**
  - S0001: foundations, formal.
  - S0002: discovery, analysis only.
  - S0003: family theorem at bracket width 10⁻¹², formal.
  - S0004: final file at bracket width 10⁻³⁰, formal.

## 5. Fidelity review

- **`P8_ATT` / `P8_NONATT`.** These match the frozen statements: `Finset` `V`, membership in `Q`, strict `<`, unchanged quantifiers. `rho` is the infimum of feasible radii with centers in `Q`. `rho_eq_rhoIS` proves it equals the literal `inf_F sup_v min_i` formula for `p > 0`, `S ⊆ Q`, with `sup ∅ = 0`.
- **No hypotheses were added to any theorem about the frozen claim.** The conditional results keep their condition visible in the statement: `ρ₈(Q) = R_MS`, or "some family member is optimal".
- **Meaning of `R_MS`.** It is the least radius over the Melissen–Schuur symmetric configurations of Fig. 3b that satisfy the four contact inequalities, within an explicit parameter box. That box contains the paper's configuration: the rational member is within 10⁻³⁰ of it.
  - Lean-proved: `R_lo < R_MS ≤ R_lo + 10⁻³⁰`, and the packaged polynomial has a root in the same interval.
  - Numerical only (80 digits, `discovery/hiprec.py`): the family optimum has all four contacts tight plus stationarity, and is a root of the packaged polynomial to about 10⁻⁸⁰.
  - **Not Lean-proved:** that `R_MS` equals the paper's algebraic number exactly, and that the root in the bracket is unique. Neither is used by any theorem. They matter only for naming `R_MS` "the 1996 radius".
- **Polynomial transcription.** The coefficients were compared against `pdftotext` of the supplied paper, pp. 4–5, with signs restored. They match the JSON.

## 6. Robust step (2026-11-30): `P8Robust.lean`, sha256 `8a33b995…dfdd0b657`

### Exact statements

```lean
def P8R.inRect (r : Rect) (x : Pt) : Prop := ↑r.x0 ≤ x.1 ∧ x.1 ≤ ↑r.x1 ∧ ↑r.y0 ≤ x.2 ∧ x.2 ≤ ↑r.y1
def P8R.msCenter : Fin 8 → ℚ × ℚ := ![(0.208603, 0.155694), (0.791397, 0.155694), (0.208603, 0.844306),
  (0.791397, 0.844306), (0.179393, 1/2), (0.820607, 1/2), (1/2, 0.246782), (1/2, 0.753218)]   -- written as exact fractions
def P8R.msBox (i) : Rect := ⟨cᵢ.1 - 1/400, cᵢ.1 + 1/400, cᵢ.2 - 1/400, cᵢ.2 + 1/400⟩      -- cᵢ = msCenter i
def P8R.Rhi : ℚ := 651/2500                                                                  -- 0.2604
def P8R.dsym : Fin 8 → Pt → Pt   -- the eight symmetries of the square
def P8R.LocHyp : Prop := ∀ F : Fin 8 → Pt, (∀ i, F i ∈ Q) → Cover Q F (rho 8 Q) →
    ∃ g π, ∀ i, inRect (msBox i) (dsym g (F (π i)))

theorem P8R.ms_robust (F : Fin 8 → Pt) (hF : ∀ i, inRect (msBox i) (F i)) (R : ℝ) (hR : R ≤ ↑Rhi)
    (hcov : Cover Q F R) : ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 8 ↑V < R
theorem P8R.nonatt_of_boxed_opt :
    (∃ F, (∀ i, inRect (msBox i) (F i)) ∧ Cover Q F (rho 8 Q)) → P8_NONATT
theorem P8R.nonatt_of_loc : LocHyp → P8_NONATT
theorem P8R.cover_transfer (F) (R) (hcov : Cover Q F R) (g) (π : Equiv.Perm (Fin 8)) :
    Cover Q (fun i => dsym g (F (π i))) R
theorem P8R.witness_in_boxes : ∀ i, inRect (msBox i) (msC a_w b_w c_w d_w i)   -- the rational member at R_hi
```

### Proof map

| Step | Lean |
|---|---|
| Exact rational interval bounds (`maxSq`, `minSq`, `minDot`) and their soundness | `P8R.maxSq_sound`, `minSq_sound`, `minDot_sound` |
| Quadtree checker; every point of `Q` lies in a successful leaf | `P8R.check`, `P8R.check_sound` |
| Strict leaf: the point is within `√r2lo ≤ R` of a facility for every boxed `F` | `P8R.strict_leaf_real` |
| Contact leaf: owner direction has dot ≥ κ; active non-owners recede along `w`; others are farther than `Rhi` | `P8R.contact_leaf_real` |
| Escape lemma: at a critical point the owner is at distance exactly `R` (else moving along `w` leaves `Q` uncovered) | `P8R.escape_contradiction` |
| Second-order improvement of the owner | `P8R.move_improves` |
| Pointwise strict improvement of the moved configuration `F + ε·d` for small `ε` | `P8R.robust_pointwise` |
| Pointwise ⟹ finite non-attainment (reused from S03) | `P8F.rho_lt_of_pointwise`, `P8R.robust_finite` |
| The corner `(0,0)` forces `R ≥ Rlo = 0.2568` for boxed coverings | `P8R.point_forces_lo`, `P8R.msCorner_ok` |
| Instance: 112-leaf quadtree, `κ = 1/20`, kernel evaluation | `P8R.msData_ok`, `P8R.msTree_ok` (`decide +kernel`) |
| Symmetries and relabelings preserve coverings | `P8R.dsym_sqd`, `dsym_mem`, `dsym_dinv`, `P8R.cover_transfer` |
| `ρ₈(Q) ≤ R_MS ≤ R_hi < Rhi` and an optimal covering exists | `P8F.main`, `PC.rho_attained` |

Directions used:
- **Corner disks** move horizontally outward.
- **Side disks** `(c,½)` and `(1−c,½)` move inward.
- **Bottom/top disks** move toward their sides.

Owners of the fourteen contact types:
- Corners and the side points `(0,2b)`-type belong to the corner disks.
- The bottom/top points `(2a,0)`-type belong to the bottom/top disks.
- The middle triple points belong to the side disks.

The quadtree was generated by `discovery/robustgen.py`, which is untrusted, and is re-checked by the kernel.

### Execution

- **Compile.** `lake env lean Research/AttainmentP8/P8Robust.lean` (run-00078): exit 0, PASS, 24 s, no warnings.
- **Strict checks** (runs 00079–00099, same source hash): PASS for `P8R.ms_robust`, `P8R.nonatt_of_loc`, `P8R.nonatt_of_boxed_opt`, `P8R.robust_finite`, `P8R.msTree_ok`, `P8R.cover_transfer`, `P8R.witness_in_boxes`.
- **Axioms.** Every raw `#print axioms` is `[propext, Classical.choice, Quot.sound]`.
- **Source scan.** No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `unsafe` or `extern`. `decide +kernel` uses kernel reduction only and adds no axiom.
- **Checkpoint** S0005 (formal).
- **Build.** `P8Robust.lean` = `Core.lean` + `parts/Family.lean.part` + `parts/Robust.lean.part` + `parts/footer_robust.lean.part`, built with `build_main.py --out P8Robust.lean --footer footer_robust.lean.part Family.lean.part Robust.lean.part`. The extended build script still reproduces `P8Main.lean` byte for byte; both files were re-checked by hash.

### Fidelity

- **No hypothesis was added to any statement about the frozen claim.** `nonatt_of_loc` and `nonatt_of_boxed_opt` are implications whose premises are explicit, checkable geometric statements about optimal coverings.
- **`LocHyp` is not assumed anywhere.** It is the precise open obligation.
- **`ms_robust` puts no condition on `F` beyond the boxes and the covering.** The lower radius bound `R ≥ 0.2568` is derived inside the proof from the corner.
- **Box size.** The boxes have half-width `1/400`. The generator certifies up to about `0.0027`. Beyond that, the crude corner bound lets points near the center of the square become potentially critical, which this owner and escape scheme cannot handle. A global lower bound `ρ₈(Q) ≥ 0.2595`, if proved, would allow boxes of about `0.005`.

## 7. Localization probe (numerical only, not a proof; scripts and data in `discovery/`, `discovery/probe_data/`)

| Question | Result |
|---|---|
| **Local structure** (`probe_local.py`, 50 digits) | KKT multipliers with the true moving-vertex contact functions are unique (rank 13). Corners: 0 (weakly active). Side points: 0.0545. Bottom/top: 0.1051. Middle triple points: 0.1807. The **Lagrangian Hessian is positive definite on all of ℝ¹⁶** (eigenvalues 0.052 … 1.19). So `covrad² ≥ R_MS² + 0.026‖δ‖² + O(‖δ‖³)`: a nondegenerate strict local minimum up to symmetry. Minimum excess on the faces of the robust box: 9.5·10⁻⁷ (at 0.0025), 6.7·10⁻⁶ (at 0.005), 1.5·10⁻⁵ (at 0.01). |
| **Landscape census** (`lloyd8.cpp`, `census_analyze.py`) | 900,000 Lloyd runs; 406,614 below 0.2625; 1,334 coarse symmetry classes refined by minimax SLSQP. **Nothing below `R_MS`.** The best optimum is MS (5,089 hits), and all spurious near-MS optima merge into it. Genuine competitors (excess over `R_MS`, sup-distance to MS images): +2.48·10⁻⁴ (0.16, the dominant basin, 136k hits), +2.92·10⁻⁴ (0.16), +3.38·10⁻⁴ (0.013), +5.70·10⁻⁴ (0.040), +6.46·10⁻⁴ (0.16), +6.73·10⁻⁴ (0.021), +6.93·10⁻⁴ (0.16), +7.30·10⁻⁴ (0.16), and more above. |
| **Competitor exclusion** (`lagbb8.py`, float Lagrangian leaf) | The boxes `C ± 0.004` around the two nearest competitors (+2.48·10⁻⁴, +3.38·10⁻⁴) are each excluded by **one** leaf. |
| **Far field**: global lower-bound B&B with 7 anchors (`genlb8.cpp`, `hybrid8.py`) | See the node-count table below this one. The effective exponent with lookahead falls from about 3.3 to 2.7. For comparison, the old p = 6 engine needed 2·10⁵ nodes at gap 7.3·10⁻⁴ in 12-D. |
| **Near field** (`lagbb8.py`): exclude everything between the robust box and a larger box | **Robust box as acceptance region:** the shell 0.0025 → 0.003 closes with 3,949 nodes. The shells to 0.004 and 0.006 stall at 88% and 80% of the volume after about 22,000 nodes each (depth up to 79); without lookahead, 76% after 210,000 nodes. **Euclidean-ball acceptance** (the p = 6 design, local certificate ball of radius 0.002 to 0.004) is far worse in 16-D: depth 150–225 with 0.2% resolved. A 16-D ball fills only about 4·10⁻⁶ of its bounding cube. |

Far-field node counts:

| Gap | Fixed witness + contraction | Hybrid, widest split | Hybrid, one-step lookahead |
|---|---|---|---|
| 0.0103 | 1,143 | — | — |
| 0.0053 | 85,053 | 50,651 | 10,777 |
| 0.0038 | 393,959 | — | 32,223 |
| 0.0023 | — | — | 123,137 |
| 0.0013 | — | — | not finished in 1 h on 34 cores (≳ 2.4·10⁵ by wall-time ratio) |

The hybrid engine adds Lagrangian leaves to fixed witnesses and contraction.

**Assessment.**

**Far field: probably feasible but large.** Extrapolating the hybrid counts and adding the competitor valleys suggests on the order of 10⁶ nodes, perhaps several 10⁶. At p = 6 rates (about 7.6 ms of kernel time and 63 bytes of source per instruction, with a bit more per instruction for 8 facilities), that is roughly:
- 2–10 h of kernel time;
- 60–300 MB of certificate source.

That size exceeds the 50 MiB checkpoint cap and is impractical as a single self-contained file. It would need your authorization for:
- (i) a multi-module Lake target, which means editing `lakefile.toml`;
- (ii) a higher checkpoint cap in `researchctl.py`.

**Near field: the main obstacle.** It is a design problem, not a compute problem. Linear Lagrangian leaves cannot tile the faces of a small 16-D acceptance box where the excess is about 10⁻⁶. A new verified leaf is needed: a second-order bound, i.e. a box-constrained convex-quadratic dual bound with per-contact cubic error control. Per-contact control matters because each contact involves only 4–6 of the 16 coordinates; a global cubic constant makes the error scale with √16 times the box width and kills the bound. Larger robust boxes would also help, but they need a global lower bound `ρ₈(Q) ≥ ~0.2595`. Whether such leaves close the near field is **untested**. *(Superseded by §10: box-centred second-order leaves fail; what works is expansion at the optimum, and the combined cross-contact constant, not per-contact control, is what matters.)*

## 8. Decision needed (2026-11-30, before the near-field probe; superseded by §11)

1. **Stop here.** This keeps the strongest results proved:
   - no finite `V` attains `R_MS`;
   - `P8-ATT ⟹ ρ₈(Q) < R_MS`;
   - `ρ₈(Q) = R_MS ⟹ P8-NONATT`;
   - `LocHyp ⟹ P8-NONATT`, with robust non-rigidity for every unsymmetric covering near MS.
2. **Near-field probe (recommended next step if you want to continue).** Design and float-test the second-order leaf, and run a full localization-mode float search (`hybrid8.py … loc`) with acceptance at the robust boxes. This settles feasibility before any large Lean work. It needs no new authorizations and is moderate in size, about one session.
3. **Launch the full program now.** This means porting the p = 6 localization engine (Lagrangian leaf, segmented packed certificates, anchors) to 16-D, plus the new near-field leaf and a certificate of about 10⁶ or more instructions. It needs authorizations (i) and (ii) above. It is a multi-week effort, and its feasibility is uncertain.

## 9. Limitations

1. **Superseded on 2026-12-04 (§24):** the dichotomy is decided, P8-NONATT is proved. Until then it hinged on `LocHyp`, which is now proved via the certificates. `ρ₈(Q) ≥ R_MS` (optimality of the Melissen–Schuur covering) remains open and is not needed.
2. **Probe results are untrusted floating-point evidence.** The census is heuristic: it cannot rule out an unseen lower configuration, though 900,000 starts found none.
3. The handoff's diagnostic scripts were **not executed** (untrusted-ZIP rule). Independent re-implementations were used.
4. The generic S02 tools (sandwich, weighted variance, hypergraph soundness) are proved but unused by the final results, because the positive route is impossible at `R_MS`.
5. `R_MS` is defined through the 4-D family with constraints at the reflected points `(0,2b)` and `(2a,0)`. The true 16-D contact functions differ: they are moving bisector vertices, which is why the 16-D multipliers differ from the 4-D ones. At the optimum all fourteen true contacts are tight at `R_MS` (to 10⁻⁵²), so the two descriptions agree there. This is numerical, not Lean-proved, and no theorem depends on it.
6. **Near-field probe (§10) is untrusted floating-point evidence.**
   - The third-derivative constants are sampled suprema (60 points per region), not certified bounds.
   - The witness-legitimacy test uses linearized vertex ranges with ad hoc padding.
   - The QP lower bounds rely on floating-point L-BFGS-B followed by a convexity correction.
   - Knuth tree-size estimates are heavy-tailed, and their standard errors are as large as their means.
7. **Far-field count (§12) is untrusted floating-point evidence.**
   - The node test is optimistic relative to a rigorous one: the radial leaves use sampled third-derivative constants, and witness legitimacy is checked with linearized ranges. (The linear Lagrangian leaf is sound apart from rounding; see §14.)
   - Sample points are floating-point, not exact rationals.
   - The count is for one split strategy and one frontier; other strategies give other trees. The two strategies tried differ by a factor of about 1.6 (3,507,469 against 2,182,725 nodes).
   - The Lean-scale figures extrapolate p = 6 per-node rates. They are not measured on p = 8 certificate code.
8. **Rigorous-mode count (§14) is produced by untrusted C++ code.**
   - Its exclusions are sound arguments evaluated with outward rounding, but the code itself is not verified. It was checked by sampled soundness tests, interval-enclosure tests and agreement with the float engine.
   - The one-time fourth-derivative certificate Q* is an interval computation over about 5·10⁶ cells. A Lean version would need either the same interval certificate or an analytic bound.
   - The radial leaf is attempted only where the float screen succeeds, so the rigorous count is an upper bound for this design, not a minimum.
9. **Lean pilot (§16).**
   - The pilot certifies 16 sample subtrees, 0.9% of the tree. None contains radial leaves or acceptance boxes.
   - The per-node costs are extrapolated from them.
   - Its anchors are dyadic points near the discovery engine's decimal anchors, and its threshold 0.260300107 is slightly above `R_MS + 10⁻⁹`.
   - No p = 8 anchor-labeling theorem connects `Good` to `LocHyp` yet.
10. **Radial leaf in Lean (§18).**
    - The near-field pilot certifies 4 subtrees (3,840 nodes, 91 of the 1,815 radial leaves). The two subtrees with acceptance boxes were not covered there; they are certified in §20.4.
    - The KKT-only design was validated on the 14 near-field roots in the C++ engine (60,314 nodes); the per-box check was confirmed exactly in Python on 5,823 dumped radial tests and in Lean on the 91 radial leaves of the pilot, not yet on all 1,815 radial leaves of the full tree.
    - The per-box cost (about 5.5 s) uses exact rational arithmetic; integer scaling as in P8Loc would make it several times faster but was not needed for the pilot.

11. **Formal assembly (§20).**
    - `P8A.nonatt_of_frontier` and `P8A.nonatt_of_rest` are implications. Their premises (certificates for the frontier boxes) are discharged only for the two acceptance subtrees; the other 630 are open, so P8-NONATT is still not proved.
    - The frontier boxes are the exact boxes of the Lean skeleton. The pilot certificates of §16 and §18 were built from the rounded C++ boxes and therefore do not discharge frontier boxes; they remain evidence of feasibility and cost only.
    - The acceptance pilot needed 655 radial leaves against 472 in the C++ run, because of the slivers at the acceptance boundaries; a full certificate should expect a similar overhead near the acceptance boxes only.
12. **Size-reduction pilot (§22).**
    - The 20 certified frontier boxes (and the 2 acceptance subtrees) are in separate files; combining them with `P8A.nonatt_of_rest` needs the multi-module build.
    - The kernel time per node was compared across runs on a machine with different background load (22–26 against about 33), so it is accurate to about ±20%.
    - The projection to the full tree assumes the exact/C++ node ratio (0.91) and the bytes per node of this sample; subtrees near competitor minima may differ.

## 10. Near-field probe (2026-11-30, your choice "Run near-field probe"; numerical only, not a proof)

Scripts: `discovery/nearfield8.py`, `nearfield8b.py`, `nf2.py`, `nf3.py`, `nfshell.py`, `knuth8.py`, `deeppaths.py`, `finish_subtrees.py`, and the extended `hybrid8.py`. Data: `discovery/probe_data/` (`nearfield*.json`, `nf2_shell_*`, `nfshell_*`, `knuth_*`, `hybrid_shell0.05_rlp_cut.txt`, `hybrid_subtrees_*`). All numbers are untrusted double-precision evidence.

### 10.1 Corrected local geometry

**Correction to §7 and checkpoint S0006: the critical cone is 7-dimensional, not 3.**

- The 10 strongly active contacts (side points and triple points, all with positive multipliers) have Jacobian rank 9, so their null space is 7-D.
- The 4 corner contacts have multiplier 0 (weakly active). They only cut that 7-D space by half-spaces; the resulting polyhedral cone has nonempty interior in 7-D.
- §7 counted the null space of all 14 contacts (3-D), which treats the corners as equalities.
- Along the cone the covering radius grows quadratically; the Lagrangian Hessian restricted to the 7-D space has eigenvalues 0.108 … 0.446. Transverse to it the growth is linear (sampled rate ≥ 0.042).

**Consequence.** A box method with linear leaves must refine near the optimum in about 7 directions at once. With box widths of roughly 1/8 of the distance to the optimum, that is on the order of 8⁷ boxes at every distance scale. This explains the stalls reported in §7.

### 10.2 What does and does not work near the optimum

| Leaf design | Result |
|---|---|
| **Second-order leaf expanded at the box centre** (`nf2.py`; the design §7 proposed) | **Fails.** The cubic error grows like (box width)³ while the gain near the robust box is about 10⁻⁷. Only boxes with half-width ≲ 0.003 lying at least 4 half-widths from the optimum are certified, which cannot tile 16-D shells. |
| **Expansion at the optimum with the KKT multipliers** (`nearfield8.py`, `nearfield8b.py`) | **Works on a whole neighborhood at once.** Let φ = Σ μ*ₖ gₖ. Then φ(x₀+d) ≥ R² + ½‖d‖²_H (1 − K_H‖d‖_H/3), where ‖·‖_H is the norm of the Lagrangian Hessian and K_H bounds the third derivative. Sampled K_H: 26.2 at x₀; 30.8, 36.8, 50.8 and 82.7 as sup over sup-cubes of half-width 0.005, 0.01, 0.02 and 0.03. This certifies covrad > R_MS on the sup-cube of half-width about **0.02** outside a negligible core, using the sampled K_H. With the Frobenius norm, an easily certified upper bound for K_H, it certifies about **0.01**, four times the robust box. Contact vertices remain legitimate witnesses up to 0.03 and fail by 0.04. The exact φ exceeds R² along 300 random directions out to Euclidean distance 0.08. |
| **Cancellation between contacts** | Essential. The combined Euclidean third-derivative constant of φ is about 6.3. The per-contact constants are 21–60, and summing them would shrink the certified region below the robust box. A rigorous version must therefore bound the **combined** third-derivative tensor; bounding contact by contact is not enough. |
| **Radial leaves in the branch-and-bound** (`nf3.py`, run through `hybrid8.py … nfr rlp nfcut=0.02`) | Every contact is expanded at the optimum. The cubic error is coupled pointwise, \|d_S\|³ ≤ r·\|d_S\|², so it scales with the distance to the optimum rather than with box width. Multipliers are either KKT or chosen per box by LP. Boxes are cut at the faces of the 0.02-cube. Together these remove the near-field stall (§10.3). |

### 10.3 Tree sizes: exhaustive runs and Knuth estimates

*Superseded for the full localization tree by the exhaustive count of §12. The estimates below used the anchor-free engine, whose tree is not finite (§12.2).*

**Method.** `knuth8.py` follows random root-to-leaf paths of the actual branch-and-bound. The node test is the `hybrid8.py` one: fixed witnesses, contraction, linear Lagrangian leaf, radial leaves, lookahead split, threshold R_MS, acceptance at the robust boxes. Each path gives an unbiased estimate of the tree size; importance sampling toward MS is optional.

**Calibration.** On the known gap-0.0023 tree (actual size 123,137) the estimator gives 6.5·10⁴ ± 1.6·10⁴, so it runs about **2× low** on these heavy-tailed trees.

| Tree | Estimate (mean ± s.e.) | Remarks |
|---|---|---|
| **Near-field shell**, robust box → sup-cube 0.05 | 1.4·10⁴ ± 0.6·10⁴ (uniform); 8.7·10⁴ ± 5.1·10⁴ (biased toward MS) | **Exhaustive run: complete, 81,165 nodes.** All 206 subtrees closed; two of them were finished without a time limit, using 11,155 and 14,099 nodes. Leaves: 1,545 radial; the rest are linear Lagrangian, fixed-witness and contraction leaves. Run time 27 min on 10 cores, plus 2 subtrees of about 40 min. |
| **Full localization**, radial leaves without face cuts | 2.3·10⁶ ± 1.5·10⁶ (uniform, 1,500 paths); 5.0·10⁶ ± 3.8·10⁶ (biased) | Deepest paths stall just outside the 0.02-cube, at sup-distance 0.023–0.1. |
| **Full localization**, radial LP leaves and 0.02-cube cuts | 4.6·10⁵ ± 1.7·10⁵ (biased, 1,500 paths); 6.7·10⁶ ± 5.7·10⁶ (uniform, 3,000 paths) | The uniform mean comes almost entirely from one depth-33 path. Using the conservative constant K_H = 107 changes nothing (4.6·10⁵), so the near-field constant is not the bottleneck. |
| **Full localization**, same settings, **time-limited real run** (`hybrid8.py … loc nfr rlp nfcut=0.02 tlim=180`, 588 subtrees, 8 cores, 71 min) | — | 446 of 588 subtrees closed, using 50,344 nodes. The other 142 hit the 180 s limit after about 1,100 nodes each: 160,892 nodes processed and 1,798 boxes still open. Of those 142 root boxes, 65 lie within sup-distance 0.05 of an MS image (2 contain one); the rest are spread out to 0.42. The final size is not determined, which is consistent with the estimates of 10⁶ or more. |

**Where the cost is.**

- The heaviest uniform Knuth paths end in the **far field**, 0.14–0.47 (sup-norm) from MS. Their final boxes have covering-radius excess 0.01–0.05 (`deeppaths.py`). That points to inefficient splitting in a few regions rather than to near-optimal configurations.
- The heaviest MS-biased paths end 0.0035–0.08 from MS: in the transition zone, not inside the shell already closed above.
- The unfinished subtrees of the time-limited run are large boxes (median width 0.30) spread over both kinds of region.

### 10.4 Assessment

1. **The near field is no longer the obstacle**, as a design question. One analytic certificate (expansion at the optimum) plus radial leaves closes it in floating point. A **rigorous** version needs new formal machinery with no p = 6 analogue:
   - a multivariate third-order Taylor bound for the ten rational contact functions over a 16-D cube;
   - a certified bound on the combined H-normalized third-derivative tensor;
   - per-leaf positive-semidefiniteness certificates (16×16 LDLᵀ) for the LP radial leaves.
2. **The far field is now the binding cost.**
   - The float localization tree is probably **10⁶–10⁷ nodes**: heavy-tailed, with the estimator about 2× low.
   - At p = 6 rates (about 4.4 instructions per node, and 63 bytes and 7.6 ms of kernel time per instruction) that means roughly **4·10⁶–4·10⁷ instructions, 0.3–2.8 GB of Lean source and 9–90 kernel-hours**.
   - For comparison, p = 6 needed 452,646 instructions, 28.6 MB and 57 min.
   - Feasibility is unsettled because the uniform estimates have standard errors as large as their means.
   - Any such certificate needs the two authorizations of §8 (multi-module `lakefile.toml` target, higher checkpoint cap).
3. **An exact float count of the full localization tree** would settle that range. It needs a faster engine (C++) and better splitting in the heavy-tail regions.

## 11. Decision needed (supersedes §8; superseded by §13)

1. **Stop here.** All proved results stay as they are (§Outcome, §6). The probe findings are recorded.
2. **Far-field count first (recommended if you want to continue).** Port the localization node test to C++, improve splitting in the heavy-tail regions, and get an **exhaustive** float count of the full localization tree with the near-field radial leaves. This turns the 10⁶–10⁷ range into a number and decides whether a Lean certificate is realistic. It needs no new authorizations, about one session.
3. **Formalize the near-field theorem now.** Prove in Lean that every covering with centers in the 0.01-cube around MS (up to symmetry) at radius ≤ R_MS lies in the robust boxes. That reduces the open obligation to a coarser localization, `LocHyp` at scale 0.01. It is a new verified component and probably fits one file under the current cap, but the far field remains.
4. **Full program.** Options 2–3 plus a far-field certificate of 10⁶–10⁷ nodes. This needs the two authorizations of §8 and is a multi-week effort with uncertain feasibility.

## 12. Far-field count (2026-12-01, your choice "Exact far-field count"; numerical only, not a proof)

### 12.1 Engine and validation

`discovery/loc8.cpp` ports the localization node test of `hybrid8.py`. In order:

1. fixed-witness exclusion and single-coverer contraction (12 rounds over sample points);
2. the linear Lagrangian moving-witness leaf (its LP solved by a dense simplex);
3. the KKT radial and radial-LP leaves within sup-distance 0.05 of an acceptance centre;
4. acceptance in one of the two labeled robust boxes (half-width 0.0025);
5. splitting at acceptance and 0.02-cube faces, otherwise by lookahead.

Both engines read the same constants (`loc8_export.py` → `probe_data/loc8_consts.txt`). `loc8_check.py` compares them, with the Python lookahead made tie-stable:

| Check | Result |
|---|---|
| 1,028 node tests recorded from 9 Python subtrees | 0 outcome mismatches; contracted boxes equal to 1.2·10⁻¹⁵; Lagrangian bounds equal to 9.5·10⁻¹¹ |
| 600 random near-field boxes | `kkt_radial` and `radial_lp` outcomes identical (both leaf types fire and fail) |
| 40 whole subtrees | identical node counts (2,058 nodes) |
| frontier at depth 10 | identical: 730 boxes after 877 pre-nodes |
| same checks with the anchor step of §12.2 | 734 node tests, 0 mismatches; 40 subtrees identical (1,464 nodes) |

The first simplex version drifted off the equality constraint on 7 of 1,028 boxes. A Harris two-pass ratio test and a final feasibility check against the original data fixed it. The C++ engine needs about 3 ms per node per thread, about 60 times less than the Python engine.

The 2026-11-30 Python run had passed `L` on the command line truncated by 7·10⁻¹⁷. That changes one tie in the frontier split (588 boxes there, 730 here) and nothing else.

### 12.2 Finding: the prototype lacked the anchor labeling

The localization labels seven facilities by seven anchor points, which are pairwise at least 0.5359 > 2L apart. Any covering at radius ≤ L covers each anchor by a different facility, so a relabeling, which `LocHyp` allows through its permutation π, makes facility k cover anchor k. The acceptance boxes are built for exactly that labeling.

The node test never used it. The root box encodes it only as the sup-norm square `anchor ± L`. A wrongly labeled exact copy of MS has covering radius `R_MS` and lies in no acceptance box, so no node test can exclude it and **the tree is infinite**.

Observed with the anchor-free engine: **4,940,494 nodes; 728 of 730 subtrees closed.** Subtrees 321 and 338, at root sup-distance 0.112, hit the depth guard of 400. The descent converges to the diagonally reflected MS copy: covering radius minus `R_MS` = 1.2·10⁻⁹, while facility 0 is at distance 0.293 > L from anchor 0.

The fix is an **anchor step** in every contraction round, in both `hybrid8.py` (flag `ANCHOR`) and `loc8.cpp` (option `anch`):

- exclude the box if facility k's box misses the disk of radius L around anchor k;
- otherwise contract facility k's box to the bounding box of its intersection with that disk.

The Knuth estimates and the time-limited run of §10.3 used the anchor-free engine.

### 12.3 Exhaustive counts (threshold L = R_MS = 0.26030010588652497)

| Engine | Split | Nodes | Status |
|---|---|---|---|
| anchor-free | lookahead over the 6 widest coordinates | 4,940,494 | 728/730 subtrees closed; 2 stuck at a mislabeled exact optimum (tree infinite) |
| anchored | lookahead over the 6 widest coordinates | **3,507,469** | **all 696 subtrees closed**; max depth 59; wall 2446 s on 6 threads |
| anchored | lookahead over all 16 coordinates, width guard 0.1 | **2,182,725** | **all 696 subtrees closed**; max depth 60; wall 3537 s on 6 threads |

Leaves of the improved tree: fixed witness 321,466, contraction 269,004, linear Lagrangian 476,277, radial 2,242, anchor 22,286, acceptance 2.

Node share by the root box's sup-distance to the nearest labeled MS centre (anchored, 6-coordinate lookahead):

| Distance | < 0.02 | 0.02–0.05 | 0.05–0.1 | 0.1–0.2 | 0.2–0.3 | ≥ 0.3 |
|---|---|---|---|---|---|---|
| Share of nodes | 7.9% | 25.4% | 16.3% | 7.0% | 41.6% | 1.8% |

### 12.4 Splitting

Benchmark: the 9 heaviest roots of the anchor-free run, solved by the anchored engine (`loc8x.cpp`).

| Split rule | Nodes |
|---|---|
| lookahead over the 6 widest coordinates (original) | 36,641 |
| same, but scored by a continuous exclusion margin | 40,217 |
| lookahead over all 16 coordinates, no guard | one root ran away (530,944 nodes, depth 113) |
| margin-scored, all 16 coordinates | 7 of 9 roots hit depth 401 |
| all 16 coordinates, only those at least 0.5 / 0.25 / 0.15 / **0.1** / 0.05 × the widest | 61,747 / 26,773 / 17,739 / **16,065** / 17,369 |

The runaway is a Zeno chain. The lookahead keeps halving an already thin coordinate, because one half is excluded each time, while the other half never closes. The width guard stops this. On the full tree the guarded rule needs 2,182,725 nodes instead of 3,507,469 (38% fewer).

### 12.5 Where the cost is

- **Near field.** About one third of the nodes have roots within sup-distance 0.05 of MS: the transition from the robust boxes outward, closed by contraction, linear and radial leaves.
- **Far field.** The heaviest far-field subtree (`308`, root sup-distance 0.24, 222,591 nodes) was re-solved with a node dump, and 300 nodes at depth 38–50 were analysed (`loc8_deep.py`).
  - Every one lies within sup-distance 0.05 of a **census competitor local minimum**, with values `R_MS + 4.7·10⁻⁴` to `+1.14·10⁻³`; the most frequent are c32, c93 and c79.
  - The covering-radius excess inside these boxes is only 1.4·10⁻³ to 2.9·10⁻³ (10–90%).
  - The far-field cost therefore comes from **near-tight competitor configurations**. It is intrinsic, and better splitting alone cannot remove it.

### 12.6 What this means for a Lean certificate of `LocHyp`

At p = 6 rates (4.4 instructions per node; 63 bytes and 7.6 ms of kernel time per instruction):

| Tree | Instructions | Lean source | Kernel time |
|---|---|---|---|
| original split, 3,507,469 nodes | 15.4·10⁶ | 0.97 GB | 33 h |
| improved split, 2,182,725 nodes | 9.6·10⁶ | 0.61 GB | 20 h |
| p = 6 (proved) | 0.45·10⁶ | 28.6 MB | 57 min |

- The kernel time is total CPU time. Lake checks independent modules in parallel, so wall time with 20–30 parallel modules would be a few hours, memory permitting.
- These figures are a **lower estimate**. A rigorous node test needs margins the float test does not have: a curvature remainder in the linear Lagrangian leaf, exact rational sample points, and certified third-derivative bounds for the radial leaves. The p = 8 overhead factor has not been measured.
  - *Superseded by §14:* the linear Lagrangian leaf needs no curvature remainder, the sample points are exact dyadic rationals already, and the measured rigorous overhead is -1.1%.
- A certificate of this size needs the two authorizations of §8: a multi-module `lakefile.toml` target, and a higher checkpoint cap than 50 MiB. It also needs the new formal machinery for the radial leaves (§10.4), used here by 2,242 leaves.
- **Assessment.** The localization is finite and of moderate size in floating point: about 21 times the p = 6 certificate with the improved split. A Lean proof of `LocHyp` along these lines looks **feasible but large**. Its true size depends on the rigorous overhead, which is the next thing to measure.

## 13. Decision needed (supersedes §11; superseded by §15)

1. **Stop here.** All proved results stay as they are (§Outcome, §6). The probe and count findings are recorded.
2. **Rigorous-mode count (recommended if you want to continue).** Make the C++ node test sound:
   - outward-rounded interval arithmetic and exact rational sample points;
   - a curvature remainder in the linear Lagrangian leaf;
   - certified third-derivative bounds in the radial leaves.

   Then recount. This measures the size of a real certificate and is the core of the generator any Lean proof would need. It needs no new authorizations, about one session.
3. **Formalize the near-field theorem now.** Prove in Lean that every covering with centres in the 0.01-cube around MS (up to symmetry) at radius ≤ R_MS lies in the robust boxes. It needs no new authorizations and is probably one file under the current cap. It removes the main new-machinery risk, but the far field remains.
4. **Full program.** Options 2–3, plus a certificate generator and a multi-module Lean certificate of roughly 0.6 GB or more. This needs the two authorizations of §8 and is a multi-week effort.

## 14. Rigorous-mode count (2026-12-01, your choice "Rigorous-mode count"; numerical only, not a proof)

### 14.1 The sound node test (`discovery/loc8r.cpp`)

Same search as §12 (anchored node test, 16-coordinate lookahead with width guard 0.1, radial leaves, 0.02-cube cuts), but each exclusion carries a valid argument. Rounding is handled by stepping every computed value outward by at least one ulp, or, for simple expressions, by an a-priori relative error factor. Thresholds: `τ = fl(R_MS + 10⁻⁹)` for W, E, N and G; `L = 0.26030010588652497` (a double, ≥ `R_hi` ≥ `R_MS`) for Q.

| Leaf | Sound argument |
|---|---|
| W, fixed witness | A sample point (a double, hence an exact dyadic rational) is farther than `τ` from every facility box. The distance is lower-bounded with a relative factor 1 − 2⁻⁵⁰. |
| E, contraction; N, anchor | A facility must lie within `τ` of a point only it can cover, or of its anchor. The disk bounds are rounded outward, computed at the extreme sample of each side. |
| G, linear Lagrangian | The witness `p(F) = p₀ + A(F − F₀)` is affine, so `|p(F) − F_m|² = C_m + G_m·s + |B_m s|² ≥ C_m + G_m·s` **exactly**. The rows, the far-facility skip test and the final bound for the LP multipliers are re-evaluated in interval arithmetic. **No curvature remainder is needed** (correction to §12.6). |
| Q, radial | `Σ ν_k (g_k(x₀+d) − L²) ≥ c₀ + lin·d + ½dᵀHd − ½κ dᵀHd − ½ Σ P_i d_i²`. Here `c₀`, `lin`, `H` and the third-derivative tensor `T₀` come from interval jets at the point `x₀`. The cubic term `(1/6)|T₀[d,d,d]| ≤ ½κ dᵀHd` uses a certified spectral bound of the H-normalized unfolding (`K₀ = 28.57` for the KKT multipliers). The fourth-order remainder `(1/24) Q*[|d|⁴]` is coupled as a diagonal penalty `P`. The box minimum is a convexified QP whose PSD shift is certified by Cholesky with Rump's margin. Witness legitimacy uses interval mean-value forms. |
| A, acceptance | Inclusion in the exact Lean `P8R.msBox` images (6-decimal centres ± 1/400), rounded inward. |

`Q*` is the entrywise supremum of `|D⁴ g_k|` over the cubes `x₀ ± 0.01, 0.02, 0.05`. It is the entrywise minimum of two certified interval computations:
- an 8⁶ grid in the contact's original coordinates;
- image-exact cells of a 16-point grid in translation-invariant reduced coordinates (vertex form).

It is computed once (about 15 min on 8 threads) and cached in `probe_data/loc8r_q4*.txt`.

### 14.2 What did not work, and validation

- **Interval tensors over hulls fail.** Interval third-order jets over the hull of `x₀` and the box (the first design) are 10–100× too wide. The H-normalizing transform amplifies their radii a further ~30×. A piecewise integral remainder did not fix it. Rewriting the contact functions in closed form made the enclosures wider.
- **Diagonal penalties fail.** Taken from tensor magnitudes, they make `H − diag(r)` indefinite, because H's weakest eigenvalue is 0.052.
- **The working design** (§14.1) expands at the point `x₀`. Only the fourth-order bound is an interval quantity, and it is small near `x₀`.
- **Enclosure tests** (`loc8r jettest`, `q4test`, `probe_data/loc8r_validation.txt`):
  - interval jets: 0 violations in 12,000 sampled checks of values, gradients, Hessians and third derivatives;
  - `Q*` against sampled fourth derivatives: 0 violations; sum ratio 1.9 / 2.7 / 6.0 on the three cubes.
- **14 near-field roots** that hold all radial leaves of the float run:
  - rigorous 60,312 nodes, against 60,082 in float mode;
  - the rigorous radial leaf confirms 5,825 of 6,187 float screens;
  - the Lagrangian leaf confirms 102,686 of 102,686;
  - 14,699 sampled configurations in excluded regions, 0 violations.

### 14.3 The rigorous count (threshold `R_MS`, Lean acceptance boxes)

| Engine | Nodes | Status |
|---|---|---|
| float (§12.3, improved split) | 2,182,725 | all 696 subtrees closed |
| **rigorous** (`loc8r run … look16 wfrac=0.1 nfcut=0.02 anch`) | **2,159,681** | **all 632 subtrees closed** (837 frontier pre-nodes); max depth 63; wall 3,680 s on 6 threads |

Leaves of the rigorous tree:

| Leaf | Count |
|---|---|
| Fixed witness | 317,138 |
| Contraction | 262,606 |
| Linear Lagrangian | 475,470 |
| Radial | 1,815 |
| Anchor | 22,707 |
| Acceptance | 2 |

- **Rigorous confirmations:**
  - Lagrangian: 2,517,271 of 2,517,271 float exclusions;
  - radial: 4,882 of 5,109 float screens (by variant: H-relative 4,880, diagonal 2, isotropic 0).
- **Soundness sampling:** 0.2% of nodes, 8 configurations each, 22,855 checks, **0 violations** (0 within 10⁻¹² of the threshold).
- **Frontier.** The rigorous frontier (632 boxes) differs slightly from the float one (696). The root box is rounded outward to `τ`, and the acceptance boxes are the Lean ones, shifted by up to 4.5·10⁻⁷.

### 14.4 Lean scale and new machinery

At p = 6 rates: 9.5·10⁶ instructions, 0.60 GB of source, 20 kernel-hours (about 21× the p = 6 certificate).

The node count is now that of a sound test. What remains unmeasured is the per-node Lean cost for p = 8 node types (16-D boxes, more LP rows). Beyond the p = 6 machinery (witnesses, contraction, affine-witness Lagrangian leaves, anchors), a Lean proof needs:

1. the third-order Taylor expansion with fourth-order remainder for the ten rational contact functions, at a rational point near MS, where `T₀` is an exact rational tensor;
2. the fourth-derivative certificate `Q*` (about 5·10⁶ interval cells here: 1.7·10⁶ grid cells and 3.3·10⁶ reduced cells over the three cubes) or an analytic replacement;
3. per-leaf PSD certificates (16×16 Cholesky) for the 1,815 radial leaves, plus a spectral certificate for `K₀`;
4. the two authorizations of §8 for a certificate of this size (multi-module `lakefile.toml` target, higher checkpoint cap).

### 14.5 Assessment

- **The size question is settled for this design.** A sound localization certificate of `LocHyp` has about 2.2 million nodes. Rigor costs almost nothing in node count.
- **The rest is formal engineering, not mathematical uncertainty:**
  - a p = 8 certificate generator and Lean checker;
  - the radial-leaf theory;
  - roughly 0.6 GB of Lean, if p = 6 per-node rates hold.
- **What the tree is evidence for.** Every anchor-labeled configuration with covering radius `≤ R_MS` lies in the acceptance boxes. That is `LocHyp`, since `ρ₈(Q) ≤ R_MS` is proved. With the proved reduction `LocHyp ⟹ P8-NONATT` (§6), it is evidence for **P8-NONATT**.
- **It is not a proof.** The engine is unverified C++, and the claim becomes a theorem only when a Lean certificate of the tree is checked. It does not show `ρ₈(Q) = R_MS`, because configurations inside the acceptance boxes are not excluded.

## 15. Decision needed (supersedes §13; superseded by §17)

1. **Stop here.** All proved results stay as they are. The counts and the sound-engine design are recorded.
2. **Lean pilot (recommended if you want to continue).** Build the p = 8 certificate generator (from `loc8r`) and a Lean checker for the W, E, N and G node types. Check a sample of real subtrees in one module under the current cap. This measures the actual per-node Lean cost for p = 8 (replacing the p = 6 extrapolation) and builds the infrastructure the full proof needs. No new authorizations needed.
3. **Formalize the near-field theorem.** Prove the radial-leaf argument of §14.1 in Lean (Taylor expansion at a rational point, certified `K₀` and `Q*`) for the 0.01–0.02 cube around MS. This is the main new formal machinery. No new authorizations needed.
4. **Full program.** Options 2–3, plus the full certificate of about 2.2 million nodes. This needs the two authorizations of §8 and is a multi-week effort.

## 16. Lean pilot (2026-12-01, your choice "Lean pilot")

### 16.1 The p = 8 checker: `P8Loc.lean` (sha256 `567fae5b…87ba3e`), AXIOM-AUDITED

- **How it was built.** `parts/build_p8loc.py` generates it from the AXIOM-AUDITED p = 6 checker `NonAttainmentP6/P6Loc.lean`. Dimension-generic parts are copied with 6 → 8 facilities and 12 → 16 coordinates; the dimension-specific blocks are generated: `Box8`, the 16-field vectors `W16`/`V16`, the 8-way maxima, and the anchor and decoder parts.
- **How it works.** Certificates are lists of natural numbers decoded into instructions for a stack machine over boxes. Coordinates are natural numbers divided by `SC = 2^30`, and the kernel evaluates only `Nat` arithmetic.
- **Instructions:**
  - witness `W`, empty facility box `E`, contraction `C`, split `S`;
  - Lagrangian leaf `L` (contacts and natural weights; the witness is recomputed from the box);
  - region `R`, anchor exclusion `N`;
  - anchor contraction `A` (new for p = 8).
- **Anchors.** The seven anchors are dyadic points, so anchor contraction is a single-point contraction justified by the labeling hypothesis instead of by coverage.

```lean
def P8X.Good (Ln Ld : ℕ) (Goal : (Fin 8 → RealPoint) → Prop) (B : Box8) : Prop :=
  ∀ F : Fin 8 → RealPoint, (∀ i, zIn (B.get i) (F i)) → ∀ r : ℝ,
    (Ld : ℝ) ^ 2 * r ^ 2 ≤ (Ln : ℝ) ^ 2 →
    (∀ k : Fin 7, sqDist (anchor k) (F k.castSucc) ≤ r ^ 2) →
    (∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 8, sqDist x (F i) ≤ r ^ 2) → Goal F
theorem P8X.runP3_sound (Ln Ld : ℕ) (hLd : 0 < Ld) (Goal : (Fin 8 → RealPoint) → Prop)
    (regs : List Box8) (hregs : ∀ R ∈ regs, Good Ln Ld Goal R) (ins : List ℕ) (B : Box8)
    (h : runP3 (Ln ^ 2 * SC ^ 2) (Ld ^ 2) (Ln ^ 2) (Ld ^ 2) regs ins [B] = true) :
    Good Ln Ld Goal B
```

Strict check (`researchctl check … --theorem P8X.runP3_sound`): verify PASS, audit PASS, raw `'P8X.runP3_sound' depends on axioms: [propext, Classical.choice, Quot.sound]`; 21 s per compile.

### 16.2 Generator and emitter (untrusted)

- **`generators/gen8.py`** ports the p = 6 exact generator. Every emitted instruction is verified in exact integer arithmetic by a Python port of the Lean checker, including the Lagrangian witness computation `witF`. It replays the split trace of the rigorous C++ engine (`loc8r … trace=FILE`), so that the certificate reproduces that tree, and closes each node with its own exact node test.
- **`generators/emit8.py`** re-checks everything exactly, packs the instructions, cuts each subtree into segments of at most 8,000 weighted instructions, and emits one `decide +kernel` theorem per segment plus a skeleton per subtree.

### 16.3 Pilot certificate: `P8Pilot.lean` (sha256 `43e4ab2e…98aada`, 19.74 MB, P8Loc inlined), AXIOM-AUDITED

- **Selection.** 16 subtrees of the rigorous-mode tree without radial leaves or acceptance, 4 in each band of sup-distance to MS (< 0.05, 0.05–0.15, 0.15–0.25, ≥ 0.25).
- **Size.** The C++ tree has 18,344 nodes; the exact certificate has **19,620 nodes**, with 318 fallback splits where the exact test could not close a node the float test closed.
- **Instructions:** **312,371** in all.

  | Type | Count |
  |---|---|
  | Contractions | 283,936 |
  | Splits | 9,802 |
  | Anchor contractions | 8,815 |
  | Lagrangian leaves | 4,427 (37,933 contacts, 8.7 per leaf) |
  | Empty boxes | 3,590 |
  | Witnesses | 1,729 |
  | Anchor exclusions | 72 |

- **Theorems.** 246 segment theorems and 14 skeletons, 260 `decide +kernel` proofs in all. For each subtree `K`, `theorem P8X.pK_good (Goal) : Good 260300107 1000000000 Goal pK_root`: no configuration in the box `pK_root` whose first seven centres cover the anchors covers the square at radius ≤ 0.260300107.
- **Strict check** (`--theorem P8X.p5_good`): verify PASS (run-00103), audit PASS (run-00104), raw `'P8X.p5_good' depends on axioms: [propext, Classical.choice, Quot.sound]` (run-00105). Each compile took 1,222–1,239 s, exit 0.

### 16.4 Measured Lean cost

| Quantity | p = 8 pilot | p = 6 certificate |
|---|---|---|
| Instructions per node | 15.9 (contractions 14.5) | 4.4 |
| Source bytes per instruction | 63 | 63 |
| Source bytes per node | ~1,000 | ~280 |
| Kernel time per instruction | 3.8 ms | 7.6 ms |
| Kernel time per node | ~61 ms | ~33 ms |

Per-type kernel costs, fitted on 12 single-segment files: contraction 1.0 ms, Lagrangian contact 10.8 ms, other instruction 5.9 ms. The model gives 857 s for the pilot against 1,200 s measured. The difference is large-file overhead such as elaborating 19.7 MB of literals.

### 16.5 Extrapolation and levers

| Full localization tree (2,159,681 nodes) | Estimate |
|---|---|
| Lean source | about **2.2 GB** |
| Kernel time | about **37 hours** (single-threaded; module-parallel builds would cut the wall time) |
| Instructions | about 34·10⁶ |

Levers, not yet measured:

1. **Compact contraction encoding.** One changed side and its new value, instead of the full 4-coordinate box. Contractions are 91% of the instructions, so this should roughly halve the source.
2. **Fewer contraction rounds.** This is tree-dependent. Raising the significance threshold to 5% or 10% of the width *increased* nodes (+46%) and total instructions, so the current setting is close to right.
3. **Hexadecimal literals**, about 17% fewer bytes.
4. **Generator fidelity.** About 1.7% of nodes are fallback splits.

### 16.6 What a full proof of `LocHyp` still needs

1. **Radial leaves in Lean** (§14.1): the Taylor expansion at a rational point near MS, the certified constant `K₀`, the fourth-derivative certificate `Q*`, PSD certificates, and witness legitimacy. These cover 1,815 leaves.
2. **The p = 8 anchor-labeling theorem.** The seven anchors are pairwise more than 2 × 0.2604 apart, so every optimal covering has a labeling with facility k covering anchor k. With it come the root box (`rootOK`) and the frontier skeleton.
3. **Acceptance.** The two acceptance boxes must be identified with images of `P8R.msBox` (as `acc_good` / `locAt_of_glob` do for p = 6), and the result assembled into `LocHyp`, hence P8-NONATT via `P8R.nonatt_of_loc`.
4. **The full certificate** of about 2.2 GB (or about 1.1 GB with the compact encoding). This needs a multi-module `lakefile.toml` target and a checkpoint cap far above 50 MiB, the two authorizations of §8.

## 17. Decision needed (supersedes §15; superseded by §19)

1. **Stop here.** All proved results stay as they are, now including the p = 8 checker and the pilot certificates.
2. **Formalize the near-field (radial) leaf (recommended if you want to continue).** This is the one node type the pilot does not cover and the main remaining technical risk. It is a self-contained Lean development (Taylor bound at a rational point, `K₀` and `Q*` certificates, PSD certificates) and needs no new authorizations.
3. **Compact encoding and a second pilot.** Add a single-side contraction instruction, rerun the pilot and measure the reduction. No new authorizations needed.
4. **Full program.** Options 2–3, the anchor labeling and assembly, and the full certificate of about 1–2 GB in many modules. This needs the two authorizations of §8 and is a multi-week effort.

## 18. Near-field (radial) leaf in Lean (2026-12-01, your choice "Formalize radial leaf")

### 18.1 Design: polynomial witnesses instead of a Taylor theorem

The radial leaf of the rigorous engine (§14.1) needs a third-order Taylor expansion of ten rational contact functions with a certified fourth-derivative bound `Q*` (about 5·10⁶ interval cells). That is far too heavy for the kernel. The Lean version replaces it by an argument in which the kernel only checks rational data:

- **Polynomial witnesses.** For each of the ten moving contacts, the witness point is a *polynomial* `p_k(d)` of degree ≤ 3 in the displacement `d = F − x₀` (the third-order Taylor polynomial of the exact edge point or circumcentre at `x₀`, rounded to 2⁻⁴⁴; any polynomial is admissible, so rounding is harmless). If the square is covered at radius `r`, the point `p_k(d)` is covered by some facility.
- **Legitimacy on a cube.** On the whole near-field cube `|dᵢ| ≤ ρ = 0.0201` every witness stays in the square (margin 0.26) and every non-defining facility stays farther than `L` (margin `gap² − L² ≥ 0.033`). One global check, no per-box test.
- **Owner bound.** With `e = p_k − F_owner = α + λ + q + t` (degree parts), `|e|² ≥ α² + 2αλ + λ² + 2αq + 2λq + 2αt + 2λt` (the dropped part is `(q + t)² ≥ 0`). The other defining facilities differ from the owner by `E = |p − F_o|² − |p − F_s|²`, a polynomial whose parts of degree ≤ 3 cancel up to rounding (bound `ε_E = 2.1·10⁻¹⁴`; the cancellation happens only after adding the x- and y-components) and whose degree-4 part is coupled pointwise.
- **KKT weights only.** Weighting with the KKT multipliers gives `c₀ + lin·d + dᵀH_q d + C(d) + quartic ≤ 0` for every covering. Per-box LP multipliers are unnecessary: on the 14 near-field roots, KKT-only radial leaves give 60,314 nodes against 60,312 (`discovery/probe_data/loc8r_nf_kkt.jsonl`).
- **Cubic term, one global certificate.** `C(d)² ≤ γ′ (dᵀH_q d)³` for **all** `d`, certified once: an upper-triangular `X` with `XᵀH_qX ⪰ (1 − ε)I` (LDLᵀ with residual), the change of variables `d = Xu` (kernel-checked staged contraction `A1 → A2 → M̂`), and the Gram-matrix bound `γI − M̂M̂ᵀ ⪰ 0` (LDLᵀ). The equivalent constant is `K₀ = 28.60` (C++: 28.57).
- **Per box** (the only per-leaf work): `κ² ≥ γ′ · Σ|H_q,ij| mᵢmⱼ`, a quartic coupling `Σ Pᵢdᵢ²` from the box extents, `Pᵢ ≤ (1 − κ)λ` with the global `H_q ⪰ λI` (λ = 0.0251), and a convex quadratic lower bound at a rational point `d*` that must be positive.

On the 5,823 radial tests dumped from the near-field run, the exact Python mirror certifies every box inside the cube; the smallest margin is about 1.5·10⁻⁷ at the Lean threshold `L = 0.260300107`.

### 18.2 `P8Rad.lean` (sha256 `38ed8242…628b42`), AXIOM-AUDITED

Generic theory (1,725 lines, no data). Main theorem:

```lean
theorem P8Rad.radial_excl (P : NF) (hP : P.ok) (lo hi : Fin 16 → ℚ) (kap : ℚ) (ds Pv : Fin 16 → ℚ)
    (hb : P.radOK lo hi kap ds Pv = true) (d : V) (hd : ∀ i, (lo i : ℝ) ≤ d i ∧ d i ≤ hi i) (r : ℝ)
    (hr : r ^ 2 ≤ (P.L2 : ℝ)) (hcov : ∀ x, inUnitSquare x → ∃ m, sqDist x (cfg P.x0 d m) ≤ r ^ 2) :
    False
```

`NF.ok` is the conjunction of twelve Boolean checks (contacts and legitimacy, symmetrized local cubic parts, aggregated `lin`, `H_q`, `C`, the constants `c₀`, `ε_E`, convexity, `X`, `A1`, `A2`, `M̂`, Gram matrix and spectral bound). Proof map: `comp_lower` (owner expansion) ← `sq4_lower`; `comp_diff` (difference polynomial); `legit` (`inSq_sound`, `far_sound`, `gap_sq`); `owner_reach`; `Ediff_bound` (`resb_bound`); `quart_con` (`quart_one`, `prod_abs_le`, `wl_bound`); aggregation `F1_emb`/`F2_emb`/`F3_emb` and `f3_sym3`; `cubic_global` (`X_surj` via `Matrix.det_of_isUpperTriangular`, `F3_X`, `F2_X`, `cubic_spec`, `psd_sound`); `cubic_box`; `qp_bound` (`F2_expand`, `min_le_lin`); assembly `radial_excl`.

Strict check: verify PASS (run-00113), audit PASS (run-00114), raw `'P8Rad.radial_excl' depends on axioms: [propext, Classical.choice, Quot.sound]` (run-00115); about 13 s per compile.

### 18.3 Bridge to the tree checker: `parts/p8near_bridge.lean` (namespace `P8N`)

A radial leaf of the localization tree is a tree-frame box whose image under one of the two acceptance symmetries (square symmetry plus facility relabeling) lies in the near-field cube. `P8N.rad_good` maps the box exactly (`msLo`, `msHi`), transports the covering through the symmetry (`symP_dist`, `symP_surj`) and concludes `P8X.Good Ln Ld Goal B` for every goal from `radial_excl`. Radial leaves therefore enter the unchanged checker `P8X.runP3` as **regions** (instruction `R`); `P8Loc.lean` is not modified.

### 18.4 Near-field pilot: `P8NearPilot.lean` (sha256 `133e227d…2b04e2`, 3.13 MB; P8Loc + P8Rad + bridge inlined)

- **Selection.** Subtrees 224, 624, 199 and 629 of the rigorous run: the smallest ones that contain radial leaves and no acceptance box.
- **Size.** C++ re-solve with KKT-only radial leaves: 3,550 nodes, 91 radial leaves (identical to the full run). Exact certificate: **3,840 nodes** (34 fallback splits), **27,467 instructions** (23,027 contractions, 1,918 splits, 1,577 Lagrangian leaves with 16,099 contacts, 600 anchor contractions, 183 empty boxes, 68 witnesses, 3 anchor exclusions) and **91 radial leaves, all certified** (κ between 0.145 and 0.246).
- **Theorems.** The certificate `P8N.nf` with its twelve global checks (`nf_ok`), 91 radial checks `pK_radJ_ok` and region theorems `pK_radJ`, 94 segment theorems and 4 skeletons; for each subtree `P8N.pK_good (Goal) : Good 260300107 1000000000 Goal pK_root`.
- **Strict check:** verify PASS (run-00110), audit PASS (run-00111), raw `'P8N.p3_good' depends on axioms: [propext, Classical.choice, Quot.sound]` (run-00112); each compile about 1,240 s, exit 0. `P8N.p3_good` is the subtree with 50 radial leaves; it depends on `nf_ok`, the radial checks and `P8N.rad_good`.

### 18.5 Measured Lean cost

| Item | Kernel time |
|---|---|
| Global near-field certificate (`nf_ok`, twelve checks; once) | about 380 s, of which about 4 × 1 min for the dense spectral contractions |
| One radial leaf (`pK_radJ_ok`) | about 5.5 s (7.5 s before grouping the sparse cubic coefficients by first index) |
| Other nodes of the near-field subtrees | about 85 ms per node (more Lagrangian contacts per node than in the far-field pilot: 4.2 against 1.9) |
| Whole file `P8NearPilot.lean` | 1,240 s (single-threaded) |

- **Full tree.** 1,815 radial leaves × 5.5 s ≈ **2.8 kernel-hours**, plus the one-time 6.5 min, against about 37 kernel-hours for the other 2.16 million nodes (§16.5). The radial data add about 2.0 KB of source per leaf (about 3.7 MB in all) and 0.83 MB for the global certificate, negligible against the 2.2 GB of §16.5.
- **Optimization not yet done.** Exact `ℚ` arithmetic was used for simplicity; integer scaling (as in P8Loc) would cut the per-leaf time several-fold.

### 18.6 What a full proof of `LocHyp` still needs

1. **The p = 8 anchor-labeling theorem** with the root box and the frontier skeleton (§16.6 item 2).
2. **Acceptance.** The two subtrees with acceptance boxes must be linked to `P8R.msBox` (§16.6 item 3) and the result assembled into `LocHyp`, hence P8-NONATT via `P8R.nonatt_of_loc`.
3. **The full certificate**: 2.16 million nodes and 1,815 radial leaves, about 2.2 GB (about 1.1 GB with a compact contraction encoding), in many modules. This needs a multi-module `lakefile.toml` target and a checkpoint cap far above 50 MiB, the two authorizations of §8.

The near-field leaf is no longer an open design question: it is proved once (`radial_excl`) and costs a bounded per-box check.

## 19. Decision needed (supersedes §17; superseded by §21)

1. **Stop here.** All proved results stay as they are, now including the near-field theory and the near-field pilot.
2. **Formal assembly without the full certificate (recommended if you want to continue).** Prove the p = 8 anchor-labeling theorem (every optimal covering can be relabeled so that facility k covers anchor k), the root box and the frontier skeleton, and the link from the two acceptance boxes to `P8R.msBox`, and assemble a theorem `(all subtree certificates) ⟹ LocHyp ⟹ P8-NONATT`. After this, the only remaining step would be computing the certificates. No new authorizations needed.
3. **Size reduction and a second pilot.** Compact contraction encoding (§16.5) and integer arithmetic for the radial check, then remeasure on a mixed sample. No new authorizations needed.
4. **Full program.** Options 2–3 and the full certificate of about 1–2 GB in many modules (about 40 kernel-hours). This needs the two authorizations of §8 (multi-module `lakefile.toml` target, checkpoint cap far above 50 MiB).

## 20. Formal assembly (2026-12-03, your choice "Formal assembly")

### 20.1 The assembled theorem: `P8Assembly.lean` (sha256 `82eec1b5…5cff`), AXIOM-AUDITED

```lean
def P8A.LocGoal (G : Fin 8 → ℝ × ℝ) : Prop :=
  ∃ (g : Fin 8) (π : Equiv.Perm (Fin 8)), ∀ i, P8R.inRect (P8R.msBox i) (P8R.dsym g (G (π i)))
theorem P8A.loc_of_frontier (h : ∀ B ∈ P8A.frontier, P8X.Good P8A.Ln P8A.Ld P8A.LocGoal B) : P8R.LocHyp
theorem P8A.nonatt_of_frontier (h : ∀ B ∈ P8A.frontier, P8X.Good P8A.Ln P8A.Ld P8A.LocGoal B) : PC.P8_NONATT
theorem P8A.acc_good (A : Box8) (g : Fin 8) (π : Equiv.Perm (Fin 8)) (h : accOK A g π = true) :
    Good Ln Ld LocGoal A
theorem P8A.acc0_good : Good Ln Ld LocGoal accBox0      -- and acc1_good
theorem P8A.frontier_length : frontier.length = 632
```

`P8A.frontier` is an explicit list of 632 boxes (natural numbers in units of 2⁻³⁰), `Ln / Ld = 0.260300107`, and `P8X.Good Ln Ld Goal B` is the checker's box predicate of §16.1: every configuration with centres in `B` whose first seven centres cover the seven anchors and which covers the square at a radius `r` with `r ≤ Ln/Ld` satisfies `Goal`. `LocGoal` is literally the conclusion of `P8R.LocHyp` for one configuration.

**What this means.** P8-NONATT is now reduced, inside Lean, to 632 finite statements about explicit boxes, each of the kind the checker `P8X.runP3` certifies (§16, §18). Nothing about the reduction itself is left open: the anchor labeling, the root box, the root-to-frontier tree and the acceptance link are proved and kernel-checked. The 632 hypotheses are **not** assumed anywhere; they are exactly the subtree certificates of the localization tree, and the full program (§21, option 3) would discharge them.

### 20.2 Proof map

| Step | Lean |
|---|---|
| The seven anchors (dyadic, `P8X.ancN`) are pairwise at squared distance ≥ 7/25 > 4·0.2604² and lie in the square (exact rational check) | `P8A.anchorQ_sep`, `anchorQ_in` (`decide +kernel`), `anchors_separated`, `anchor_in_square` |
| Two anchors covered by the same disk of radius `r` are within `2r` | `P8A.same_disk_pair_bound` |
| Distinct anchors are covered by distinct facilities; an injection `Fin 7 → Fin 8` extends to a permutation | `P8A.anchor_labeling`, `P8A.extend_perm` (the missing value fills position 7; cardinality argument) |
| **Anchor labeling for p = 8:** after a relabeling, facility `k` covers anchor `k` (`k < 7`) | `P8A.anchor_relabel` |
| `ρ₈(Q) ≤ R_MS ≤ R_hi < RT = 0.260300106 < Ln/Ld` | `P8A.rho_le_RT` (from `P8F.main`) |
| Root box: facility `k < 7` lies in the square around anchor `k` of half-width `RT`; facility 7 anywhere in the square | `P8A.rootOK`, `rootOK_anc`, `rootOK_free`; instance `P8A.root_ok` (`decide +kernel`) |
| Good root box ⟹ `LocHyp` (relabel, place in the root box, apply `Good`, compose the permutations) | `P8A.loc_of_root` |
| Root-to-frontier skeleton: 5,980 packed instructions, the 632 frontier boxes as regions | `P8A.skel_ok` (`decide +kernel`, a few seconds), `P8A.root_good` via `P8X.runP3_sound` |
| Acceptance: the image of a box under `P8R.dsym g` is a rational rectangle; inclusion in `P8R.msBox` after the relabeling gives the localization goal | `P8A.imgRect`, `img_in`, `rectSubQ_in`, `P8A.acc_good` |
| The two acceptance boxes (exact `P8R.msBox` images, rounded inward to the 2⁻³⁰ grid; identity and diagonal reflection) | `P8A.acc0_good`, `P8A.acc1_good` |
| Assembly | `P8A.loc_of_frontier`, `P8A.nonatt_of_frontier` (with `P8R.nonatt_of_loc`) |

### 20.3 How the frontier was obtained, and a finding

- **Frontier trace.** A new command `loc8r front` replays the frontier construction of the rigorous run depth-first and writes the root box, the pre-order trace of the 837 pre-nodes (734 splits, 56 witnesses, 35 contractions to empty, 12 anchor exclusions) and the 632 frontier boxes. They are identical, bit for bit, to the subtree roots of the full run (`probe_data/loc8r_full.jsonl`).
- **Exact skeleton.** `generators/genskel.py` replays this trace with the exact node test of `gen8.py` (4,212 contractions, 289 anchor contractions, 59 empty, 46 witnesses, 3 anchor exclusions; 3 pre-nodes closed by an unguided exact fallback). `generators/emit_skel.py` re-checks everything exactly (a mirror of the stack machine, `rootOK`, the anchor separation, `accOK`, and the pack/decode round trip) and emits the data.
- **Finding: the frontier must be the exact boxes, not the C++ boxes.** The C++ engine contracts with `TAU = fl(R_MS + 10⁻⁹) = 0.2603001068865`, slightly below the Lean threshold `0.260300107`, so its boxes can be a few units of 2⁻³⁰ too tight for an exact certificate at the Lean threshold. Only 13 of the 632 exact frontier boxes lie inside the rounded C++ boxes. The frontier is therefore defined as the exact boxes reached by the skeleton. **Consequence:** the 20 pilot subtree theorems of §16 and §18 (whose roots are the rounded C++ boxes) do not discharge frontier hypotheses directly; certificates must start from the exact frontier boxes. Re-solving from those boxes is cheap (§20.4: 40 s for the two acceptance subtrees).

### 20.4 Acceptance pilot: `P8AccPilot.lean`

- **Selection.** The two frontier boxes that contain the acceptance boxes: **628** (acceptance box 0, identity symmetry) and **227** (acceptance box 1, diagonal reflection). They are the only subtrees of the localization tree with acceptance leaves; 227 also has the second-largest number of radial leaves in the full run (324, after subtree 173 with 406).
- **C++ re-solve from the exact frontier boxes** (`loc8r sub … norlp trace=…`, 40 s): 2,015 + 6,625 nodes, 472 radial leaves, 2 acceptance leaves.
- **Exact certificate** (`gen8.py` with the near-field certificate and the new option `GEN8_ACC`): **9,160 nodes** (2,677 + 6,483), **44,420 instructions** (35,012 contractions, 4,579 splits, 3,494 Lagrangian leaves, 248 anchor contractions, 253 empty boxes, 156 witnesses, 2 anchor exclusions), **655 radial leaves** (239 + 416, every one certified by the exact mirror of `NF.radOK`) and **21 acceptance regions**.
- **Why 655 radial leaves rather than 472.** For the same reason as in §20.3 the exact boxes stick out of the acceptance boxes by a few grid units where the C++ engine accepted. The generator splits off these thin slivers at the acceptance boundary (145 splits) and closes each sliver with a radial leaf: a sliver lies just outside `P8R.msBox`, where every covering radius exceeds `R_MS` by about 10⁻⁷, far more than `L − R_MS ≈ 1.1·10⁻⁹`.
- **Regions.** Radial leaves (good for every goal, `P8N.rad_good`), `accBox0` and `accBox1` (good for the localization goal, `P8A.acc0_good`, `acc1_good`), and segments; 161 segment theorems, 655 radial checks, 2 skeletons.
- **Theorems.**
  ```lean
  theorem P8A.a628_good : Good Ln Ld LocGoal a628_root      -- and a227_good
  theorem P8A.a628_root_eq : frontier[628]? = some a628_root  -- and a227_root_eq (kernel)
  theorem P8A.nonatt_of_rest (h : ∀ B ∈ frontier, B ≠ a628_root → B ≠ a227_root →
      ∀ Goal : (Fin 8 → P8X.RealPoint) → Prop, Good Ln Ld Goal B) : PC.P8_NONATT
  ```
  **P8-NONATT now follows from pure exclusion certificates for the other 630 frontier boxes**: for each, no anchor-labeled covering of radius ≤ 0.260300107 has its centres in the box. Acceptance and optimality no longer appear in what remains.
- **File.** `P8AccPilot.lean` (sha256 `7e3abafa…0b1273`, 6.17 MB) = `P8Assembly.lean` without its footer + `P8Rad.lean` + the bridge + the near-field certificate + the two certificates; generated by `generators/emit_acc.py`. Status: **AXIOM-AUDITED**.
- **Strict check** (`--theorem P8A.nonatt_of_rest`): verify (run-00126), audit (run-00127) and raw `#print axioms` (run-00128), all PASS; raw `'P8A.nonatt_of_rest' depends on axioms: [propext, Classical.choice, Quot.sound]`; 5,620–5,814 s per compile (94–97 min), exit 0.

### 20.5 Execution

- **`P8Assembly.lean`** (sha256 `82eec1b5…5cff`, 0.73 MB; built by `parts/build_assembly.py` from `Core.lean`, `parts/Family.lean.part`, `parts/Robust.lean.part`, `P8Loc.lean`, `parts/Assembly.lean.part`, the generated `parts/assembly_data.lean.part`, `parts/AssemblyMain.lean.part` and `parts/footer_assembly.lean.part`). Compile run-00116: exit 0, 61 s, no warnings. **Strict checks PASS (verify=0, audit=0, raw=0)** for `P8A.nonatt_of_frontier` (runs 00117–00119), `P8A.loc_of_frontier` (00120–00122) and `P8A.acc1_good` (00123–00125). Every raw report is `[propext, Classical.choice, Quot.sound]`. Checkpoint **S0012** (formal).
- **`P8AccPilot.lean`**: **Strict check** (`--theorem P8A.nonatt_of_rest`): verify (run-00126), audit (run-00127) and raw `#print axioms` (run-00128), all PASS; raw `'P8A.nonatt_of_rest' depends on axioms: [propext, Classical.choice, Quot.sound]`; 5,620–5,814 s per compile (94–97 min), exit 0.
- **Source scans.** Neither file contains `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern` or `implemented_by`. The only `set_option` is `maxHeartbeats 0` on the `decide +kernel` certificate checks, as in the pilots.
- **Kernel cost.** Skeleton check: a few seconds. Acceptance pilot: 5,620–5,814 s per compile in total (single-threaded, on a machine with load about 30 from other jobs), dominated by the 655 radial checks (about 5.5 s each unloaded) and the one-time near-field certificate (about 6.5 min).

### 20.6 Fidelity

- **No statement about the frozen claim changed, and no hypothesis was added to it.** `P8R.LocHyp`, `PC.P8_NONATT` and every definition they use are the ones of `P8Robust.lean`, inlined verbatim by `parts/build_assembly.py`: the inlined part is byte-identical to the checked `P8Robust.lean` without its `#print`/`#check` footer, and `P8Loc.lean` is inlined without its `import` line (both checked by string comparison). `P8AccPilot.lean` starts with `P8Assembly.lean` (without footer) verbatim, followed by `P8Rad.lean` and the bridge, also verbatim.
- `nonatt_of_frontier` and `nonatt_of_rest` are implications whose premises are explicit finite statements about listed boxes; the premises are decided by certificates of the existing, AXIOM-AUDITED checker, not assumed.
- The threshold `Ln/Ld = 0.260300107` is above `R_hi ≥ ρ₈(Q)` (proved), so `Good` at this threshold covers every optimal covering. The root box uses `RT = 0.260300106 ≥ R_hi`.
- The anchors are dyadic approximations of the discovery anchors; the labeling theorem needs only that they lie in the square and are pairwise more than `2·0.2604` apart, both checked exactly.
- The acceptance boxes are certified against the exact rational `P8R.msBox` (`accOK`), not against floating-point data.

### 20.7 What remains for a proof of P8-NONATT

1. **The remaining frontier certificates** (the 630 frontier boxes other than 628 and 227). Each is a `P8X.runP3` certificate from an exact frontier box, possibly with radial leaves (`P8N.rad_good`); by §16 and §18 about 2.2 GB of source and about 40 kernel-hours in all, in many modules. This needs the two authorizations of §8 (multi-module `lakefile.toml` target, a checkpoint cap far above 50 MiB).
2. Optionally, the size reductions of §16.5 (compact contraction encoding, integer radial arithmetic) before that.

No new proof technique is needed: every remaining obligation is a box certificate of a kind the AXIOM-AUDITED checker already verifies, and the untrusted C++ run (§14) indicates that all of them close. Until they are computed and kernel-checked, however, P8-NONATT remains unproved.

## 21. Decision needed (supersedes §19; superseded by §23)

1. **Stop here.** All proved results stay as they are, now including the formal assembly: P8-NONATT is a Lean consequence of explicit, checkable certificates for 630 frontier boxes.
2. **Size reduction and a second pilot from exact frontier boxes (recommended next).** Compact contraction encoding (contractions are 79–91% of the instructions), integer arithmetic for the radial check, then re-pilot a mixed sample of frontier boxes and remeasure. This shrinks what the authorizations of option 3 must cover (about 2.2 GB and 40 kernel-hours today). No new authorizations needed.
3. **Full program.** Generate and check the certificates of the 630 remaining frontier boxes, in many modules. This needs the two authorizations of §8: a multi-module `lakefile.toml` target and a checkpoint cap far above 50 MiB. With them, `P8A.nonatt_of_rest` would yield P8-NONATT unconditionally.

## 22. Size reduction and second pilot (2026-12-03, your choice "Size reduction pilot")

### 22.1 Compact encoding: `P8LocC.lean` (sha256 `329f6577…d94a1d`), AXIOM-AUDITED

`P8Loc.lean` is unchanged; `P8LocC.lean` is `P8Loc.lean` plus Part C (`parts/P8LocC.lean.part`):

```lean
def P8X.runD (dec : Box8 → ℕ → Ins3) (T D Tn Td : ℕ) (regs : List Box8) : List ℕ → List Box8 → Bool
theorem P8X.runD_runG : runD dec T D Tn Td regs ins stk = true → ∃ insG, runG T D Tn Td regs insG stk = true
theorem P8X.runD_sound (dec : Box8 → ℕ → Ins3) … (h : runD dec (Ln^2*SC^2) (Ld^2) (Ln^2) (Ld^2) regs ins [B] = true) :
    Good Ln Ld Goal B
def P8X.decK (B : Box8) (n : ℕ) : Ins3        -- compact decoder
theorem P8X.runC_sound … (h : runC (Ln^2*SC^2) (Ld^2) (Ln^2) (Ld^2) regs ins [B] = true) : Good Ln Ld Goal B
```

- **Decoder-generic runner.** `runD dec` reads packed numbers and decodes each with access to the box on top of the stack. Each step performs exactly the check and the stack update of `runG` for the decoded instruction (`stepOK`, `next`, `runG_cons`), so `runD` is sound for **every** decoder: the decoder can only choose which instruction is checked, never weaken a check.
- **Compact instructions.** A contraction that changes one side is stored as the side and its new value (tag 9: facility, side, sample point, value; about 102 bits) instead of the whole new rectangle (tag 2; about 199 bits). An anchor contraction becomes one tag-10 instruction per changed side (about 41 bits each), each re-checked against the box at that step. Every contraction of the gen8 generator changes a single side, so all of them convert.
- **Hexadecimal literals** (`0x…`), about 17% fewer characters than decimal.
- **Strict check** (`--theorem P8X.runC_sound`): runs 00129–00131 PASS, raw `'P8X.runC_sound' depends on axioms: [propext, Classical.choice, Quot.sound]`; 25 s per compile.

### 22.2 Second pilot from exact frontier boxes: `P8CompPilot.lean` (sha256 `09abcf03…cffeef`, 12.15 MB), AXIOM-AUDITED

- **Selection.** The 20 subtrees of the first two pilots (16 far-field ones of §16, 4 near-field ones of §18), now from their **exact** frontier boxes, so that the certificates discharge frontier boxes of `P8A.frontier` and the sizes compare directly.
- **C++ re-solve** (`loc8r sub … norlp trace=…`, 44 s): 24,378 nodes, 76 radial leaves. (A run with the C++ exclusion threshold raised to the Lean threshold gave the identical tree, so the threshold offset is not what matters inside subtrees.)
- **Finding: the exact generator needed a better fallback.** Without changes, the exact certificate had **60,086** nodes: in three subtrees (126, 199, 459) the exact test failed at a few large nodes that the C++ engine closed, and the unguided fallback (split the widest coordinate) exploded; subtree 459 alone grew from 2,397 to 18,633 nodes. In two of them the exact frontier box is up to 10⁻³ wider than the C++ box (the skeleton skips contractions below 2% of the width; 80 of the 632 frontier boxes differ by more than 1,000 grid units), in the third it differs by 3 units only. An aggressive retry of the exact test did not help. **An exact lookahead at fallback nodes did** (`GEN8_LOOK=1`: try each coordinate of width ≥ 10% of the widest, run the exact test on both halves, keep the best split): subtree 459 dropped to 1,371 nodes and the whole pilot to **22,146 nodes, 9% fewer than the C++ tree**.
- **Certificate.** 325,514 instructions (294,314 contractions, 11,063 splits, 9,054 anchor contractions → 9,866 single-side ones, 5,714 Lagrangian leaves, 3,521 empty boxes, 1,701 witnesses, 71 anchor exclusions) and 76 radial leaves; 326,656 packed numbers.
- **Theorems.** For each subtree `K`: `P8A.fK_root_eq : frontier[K]? = some fK_root` and `P8A.fK_good (Goal) : Good Ln Ld Goal fK_root`; together
  ```lean
  theorem P8A.pilot_good : ∀ B ∈ pilotRoots, B ∈ frontier ∧ ∀ Goal, Good Ln Ld Goal B
  ```
  So 20 of the 630 frontier boxes that `P8A.nonatt_of_rest` still needs are now certified (in this file; the two acceptance subtrees are in `P8AccPilot.lean`). Combining files needs the multi-module build.
- **Strict check:** verify (run-00135), audit (run-00136) and raw `#print axioms` (run-00137), all PASS with no errors or warnings; raw `'P8A.pilot_good' depends on axioms: [propext, Classical.choice, Quot.sound]`; 2,619–2,752 s per compile (44–46 min, machine load about 33), exit 0. A first run (00132–00134) failed on 21 linter warnings only (an unused `List.mem_append` in emitted membership proofs with a single region chunk; no errors, every certificate accepted); the emitter was fixed, the certificate literals are byte-identical.

### 22.3 Measured effect

| Quantity | First pilots (§16, §18) | Compact pilot |
|---|---|---|
| Subtrees / exact nodes | 20 / 23,460 | 20 / 22,146 |
| Certificate source per node | about 1,000 B (far field), 550 B (near field) | **474 B** (all 20 together) |
| Same instruction stream, literal bytes per node | 919 B (old encoding, decimal) | **451 B** (ratio **0.49**) |
| Bytes per packed number | 63 | 30.6 |
| Kernel time per node | 61 ms (far field), 85 ms (near field) | about 65–75 ms (machine load about 33 against 22–26 before): **unchanged** |
| Whole file | 19.7 MB + 3.1 MB, 1,230 s + 1,240 s | 12.15 MB including the 0.7 MB assembly and the 0.8 MB near-field certificate; 2,619–2,752 s |

- **Size: halved.** Contractions are 90% of the instructions; their encoding went from about 63 to about 31 characters each.
- **Kernel time: unchanged.** The kernel spends its time on the checks (distance bounds, Lagrangian leaves, radial leaves), not on decoding.
- **Radial leaves: measured, not changed.** On one box the radial check takes about 3.6 s, of which 2.7 s is the quartic penalty vector (`NF.Pvec`, which re-sums the cubic coefficients of each contact) and under 1 s the cubic bound and the quadratic program. Radial leaves are about 5–10% of the projected kernel time and about 2 KB of source each, so an integer rewrite (a new, re-audited `P8Rad`) would save perhaps 2 of about 40 kernel-hours. It was **not done**.

### 22.4 Updated projection for the remaining 630 frontier boxes

| | Before (§16.5, §18.5) | Now |
|---|---|---|
| Exact nodes | about 2.2 million | about 2.0 million (exact/C++ 0.91 in this pilot) |
| Lean source | about 2.2 GB | **about 0.95 GB** |
| Kernel time | about 37 + 2.8 h | about 35–40 h single-threaded (unchanged per node); modules can be checked in parallel |

Further size levers, not implemented: storing the sample point relative to the new side, or letting the kernel compute the new side with an integer square root (about 25% more), and grouping several instructions per number.

## 23. Decision needed (supersedes §21; decided 2026-12-04: full program, see §24)

1. **Stop here.** All proved results stay as they are: P8-NONATT is a Lean consequence (`P8A.nonatt_of_rest`) of exclusion certificates for 630 frontier boxes, 20 of which are now certified (§22), with a compact encoding that halves the certificate size.
2. **Full program (recommended if you want the proof).** Generate and check the certificates of the remaining 610 frontier boxes with the compact encoding: about 0.95 GB of generated Lean and about 35–40 kernel-hours single-threaded, in many modules that can be checked in parallel. This needs the two authorizations of §8: a multi-module `lakefile.toml` target (one module per batch of subtrees, importing a common base module) and a checkpoint cap of roughly 1.5 GB instead of 50 MiB. About 1 GB of generated files also raises a storage and Git question (for example, whether to keep them out of Git and regenerate them from the pickles). With these, the final module would combine `P8A.nonatt_of_rest`, the two acceptance subtrees and all exclusion certificates into an unconditional proof of P8-NONATT.
3. **Kernel-time reduction first.** Profile and speed up the dominant kernel checks (Lagrangian contacts and contractions), and if it pays, the radial per-box arithmetic. This shortens the 35–40 kernel-hours but does not change the size or the authorizations needed. No new authorizations needed.

## 24. Full program: P8-NONATT proved (2026-12-04, your approval "Approve as proposed")

### 24.1 The theorem: `cert/P8Cert/Final.lean` (sha256 `b8ea2e87…a04920`), AXIOM-AUDITED

```lean
theorem P8A.frontier_good : ∀ B ∈ P8A.frontier, P8X.Good P8A.Ln P8A.Ld P8A.LocGoal B
theorem P8A.p8_nonatt : PC.P8_NONATT := nonatt_of_frontier frontier_good
-- PC.P8_NONATT := ∀ V : Finset PC.Pt, (∀ v ∈ V, v ∈ PC.Q) → PC.rho 8 ↑V < PC.rho 8 PC.Q
```

Elaborated forms printed from the built library: `PC.P8_NONATT`, `PC.P8_ATT`, `PC.rho`, `PC.Feas`, `PC.Cover`, `PC.Q` and `PC.sqd` are identical to `P8Main.lean` (§2). Raw `'P8A.p8_nonatt' depends on axioms: [propext, Classical.choice, Quot.sound]`.

### 24.2 Proof structure

| Layer | Lean | Where |
|---|---|---|
| Finite non-attainment at any covering in the robust boxes | `P8R.ms_robust`, `P8R.nonatt_of_loc` | `P8Robust.lean` (§6), inlined in `P8Cert.Base` |
| `ρ₈(Q) ≤ R_MS ≤ R_hi` | `P8F.main` | §2 |
| Anchor labeling, root box, root-to-frontier skeleton, acceptance link; `LocHyp` from good frontier boxes | `P8A.nonatt_of_frontier` | §20, `P8Cert.Base` |
| Compact runner, sound for every decoder | `P8X.runC_sound` | §22, `P8Cert.Base` |
| Near-field (radial) leaf | `P8Rad.radial_excl`, `P8N.rad_good` | §18, `P8Cert.Base` |
| 630 exclusion subtrees | `P8A.f<K>_good : ∀ Goal, Good Ln Ld Goal f<K>_root` | `P8Cert.B<n>`, `P8Cert.S<K>…` |
| 2 acceptance subtrees (628, 227) | `P8A.a<K>_good : Good Ln Ld LocGoal a<K>_root` | `P8Cert.S628`, `P8Cert.S227` |
| Every frontier box is good (each `f<K>_root` / `a<K>_root` unfolds to the literal frontier box) | `P8A.frontier_good` | `P8Cert.Final` |

### 24.3 Pipeline and numbers

- **C++ re-solve** of the 610 subtrees not yet certified, from their exact frontier boxes (`loc8r sub … norlp trace=…`, 8 threads, 36 min): 2,141,816 nodes, all closed.
- **Exact generation** (`gen8.py` with `GEN8_RAD`, `GEN8_LOOK`, `GEN8_OUTDIR`, 8 workers, 2 h 51 min, 21.5 CPU-hours): 2,211,544 exact nodes (C++ ratio 1.033), 495 radial leaves; four subtrees overran the C++ count by 1.5–2.4 times, all complete. The acceptance subtrees and the 20 subtrees of the second pilot were reused from §20.4 and §22.
- **Emission** (`generators/emit_full.py`, helpers `certlib.py` copied verbatim from `emit_comp.py`): every instruction re-checked exactly; **632 frontier boxes, 2,242,850 exact nodes, 31,338,065 instructions, 1,226 radial leaves**; 276 certificate modules plus `P8Cert.Base`, **995 MB** of Lean. Small subtrees are batched; large ones are split into radial, base, part and skeleton modules (largest subtree 285,637 nodes). Module files use the Lean module system (`module`, `public import`, `@[expose] public section`) and `set_option linter.mathlibStandardSet false`: the package `[leanOptions]` switch on Mathlib's style linters only under `lake build`, never under `lake env lean` (used by `verify.sh` throughout this project), so this keeps the linting environment of every earlier check. No proof or check is affected.
- **Build** (`generators/build_cert.py`, at most 8 concurrent `lake build <module>:olean`, each started after its imports): **276 of 276 modules built, 0 failures, 0 warning or error lines**; wall 16,502 s (4.6 h); total module build time 36.6 h; longest module 1380 s. `P8Cert.Base` (1.66 MB) built in 443 s. Logs: `generators/full/buildlogs/`.
- **Library-level confirmation:** `lake build P8Cert:elabArts P8Cert.Final:olean` → "Build completed successfully (18,844 jobs)", 0 warnings, 0 errors, nothing replayed (`generators/full/lake_build_P8Cert.log`).
- **Strict check** (`researchctl check --file cert/P8Cert/Final.lean --theorem P8A.p8_nonatt`): verify PASS (run-00138), audit PASS (run-00139), raw `#print axioms` PASS (run-00140).
- **Manifest:** `deliverables/p8cert_manifest.sha256` (277 module files; `P8Cert/Base.lean` sha256 `aec6d2fe…d23319`).
- **Checkpoint S0015** (formal; snapshot of all Lean sources, 992 MB, under the approved 2 GiB cap). **Conclusion recorded: PROVED_PENDING_RESEARCH_REVIEW.**

### 24.4 Settings changed with your approval (2026-12-04)

- `lakefile.toml`: one `[[lean_lib]]` `P8Cert` (`srcDir = "Research/AttainmentP8/cert"`, `globs = ["P8Cert.+"]`); nothing else. `lake-manifest.json` and `lean-toolchain` unchanged.
- `tools/researchctl.py`: `MAX_CHECKPOINT_SIZE` raised from 50 MiB to 2 GiB.
- `.gitignore`: `Research/AttainmentP8/cert/` (the modules are regenerable; their hashes are in the manifest).
- Verification protocol for the module library as described in §24.3.

### 24.5 Fidelity

- **The proved statement is the frozen P8-NONATT** (§1): `V` ranges over all finite subsets of the closed unit square (a `Finset` of real points, any size, including `∅`), the centres are free in `Q`, and the inequality is strict. `PC.rho_eq_rhoIS` (§3) identifies `rho` with the literal inf–sup–min formula.
- **No hypothesis, assumption or axiom was added.** `P8A.p8_nonatt` has no arguments. All intermediate conditional results (`nonatt_of_loc`, `nonatt_of_frontier`) are discharged by kernel-checked certificates.
- **What is not shown:** `ρ₈(Q) = R_MS`. Coverings inside the acceptance boxes are accepted, not excluded; the robust theorem gives non-attainment for them directly. The Melissen–Schuur covering's optimality therefore remains open, and it is not needed.
- **Trust base.** The Lean kernel (with the three allowed axioms), Mathlib, and the compiled `.olean` files produced by `lake build` from the listed sources. All generators and the C++ engine are untrusted and only propose certificates.

### 24.6 Reproduction

From `Research/AttainmentP8/generators/`: C++ traces (`full/trace.txt`, `pilot2/trace.txt`, `accpilot/trace.txt`), exact generation (`gen8.py`, options as above; per-subtree pickles `full/gen/`), emission (`emit_full.py … ../cert --acc accpilot --sub pilot2/gen.pkl --subdir full/gen --no-base --plan full/plan.json`, and once without `--no-base` for `P8Cert.Base`), build (`build_cert.py full/plan.json full/buildlogs 8`). The resulting module files must match `deliverables/p8cert_manifest.sha256`.

## Files

- `P8Main.lean`: the 2026-11-28 self-contained proof file (S0004; unchanged). Built from `Core.lean`, `parts/Family.lean.part` and `parts/footer.lean.part`.
- `P8Robust.lean`: the 2026-11-30 self-contained proof file (S0005). Built from `Core.lean`, `parts/Family.lean.part`, `parts/Robust.lean.part` and `parts/footer_robust.lean.part`.
- `Core.lean`: S00–S02 foundations, checkpoint S0001.
- `P8Loc.lean`: the p = 8 certificate checker and its soundness (2026-12-01; AXIOM-AUDITED). Generated by `parts/build_p8loc.py` from `NonAttainmentP6/P6Loc.lean`.
- `P8Pilot.lean`: P8Loc plus the pilot certificates for 16 subtrees (2026-12-01; AXIOM-AUDITED, 19.74 MB). Generated by `generators/emit8.py`.
- `P8Rad.lean`: the near-field (radial) leaf theory, main theorem `P8Rad.radial_excl` (2026-12-01; AXIOM-AUDITED).
- `parts/p8near_bridge.lean`: the bridge `P8N.rad_good` (radial leaves as regions of the P8Loc checker); inlined in `P8NearPilot.lean`.
- `P8NearPilot.lean`: P8Loc + P8Rad + bridge + the near-field certificate `P8N.nf` + certificates of four subtrees with radial leaves (2026-12-01; AXIOM-AUDITED, 3.13 MB). Generated by `generators/emit_near.py`.
- `P8Assembly.lean`: the formal assembly (2026-12-03; AXIOM-AUDITED, 0.73 MB): P8Robust + P8Loc inlined, then `P8A` (anchor labeling, root box, skeleton, acceptance link, `nonatt_of_frontier`). Built by `parts/build_assembly.py` from `parts/Assembly.lean.part` (generic), `parts/assembly_data.lean.part` (generated by `generators/emit_skel.py`), `parts/AssemblyMain.lean.part` and `parts/footer_assembly.lean.part`.
- `P8AccPilot.lean`: P8Assembly + P8Rad + bridge + near-field certificate + certificates of the two acceptance subtrees and `P8A.nonatt_of_rest` (2026-12-03; AXIOM-AUDITED, 6.17 MB). Generated by `generators/emit_acc.py`.
- `P8LocC.lean`: `P8Loc.lean` plus the compact encoding (`P8X.runD`, `runD_sound`, `decK`, `runC_sound`; 2026-12-03; AXIOM-AUDITED). Part C source: `parts/P8LocC.lean.part`.
- `P8CompPilot.lean`: P8Assembly + Part C + P8Rad + bridge + near-field certificate + compact certificates of 20 frontier subtrees, `P8A.pilot_good` (2026-12-03; AXIOM-AUDITED, 12.15 MB). Generated by `generators/emit_comp.py`.
- `cert/P8Cert/`: the certificate library (Lean modules, git-ignored, regenerable): `Base.lean`, 276 certificate modules and `Final.lean` with `P8A.p8_nonatt` (2026-12-04; AXIOM-AUDITED). Hashes: `deliverables/p8cert_manifest.sha256`.
- `generators/`: untrusted exact certificate generator `gen8.py` (with radial leaves, `GEN8_RAD`, and acceptance regions, `GEN8_ACC`), emitters `emit8.py`, `emit_near.py`, `emit_skel.py`, `emit_acc.py`, `emit_comp.py` and `emit_full.py` (helpers `certlib.py`), build scheduler `build_cert.py`, skeleton generator `genskel.py`, near-field certificate generator `radgen.py`, pilot data `generators/pilot/`, `generators/nearpilot/`, `generators/radial/`, `generators/assembly/`, `generators/accpilot/`, `generators/pilot2/`, `generators/full/` (see `generators/README.md`).
- `discovery/`: untrusted numerical tools.
  - `robustgen.py`, `probe_local.py`, `lloyd8.cpp`, `census_analyze.py`, `genlb8.cpp`, `hybrid8.py`, `lagbb8.py` are new.
  - Near-field probe (§10): `nearfield8.py`, `nearfield8b.py`, `nf2.py`, `nf3.py`, `nfshell.py`, `knuth8.py`, `deeppaths.py`, `finish_subtrees.py`; data index `discovery/probe_data/README_nearfield.md`; `hybrid8.py` gained the `nfr`, `rlp`, `nfcut=`, `shell=`, `ha=` and `tlim=` options.
  - Far-field count (§12): `loc8.cpp` (C++ engine), `loc8x.cpp` (experimental split rules and node dumps), `loc8_export.py`, `loc8_check.py`, `loc8_summary.py`, `loc8_deep.py`; `hybrid8.py` gained the `ANCHOR` flag. Data files are indexed at the end of `discovery/probe_data/README_nearfield.md`.
  - Rigorous-mode count (§14): `loc8r.cpp` (sound engine; `jettest`, `q4test`, `check`, `sub`, `run`; new options `qdump=FILE` and `norlp` used in §18); data `probe_data/loc8r_*` (index at the end of `probe_data/README_nearfield.md`); acceptance boxes `probe_data/loc8_consts_lean.txt` (`loc8_export.py lean`).
  - Radial-leaf design (§18): `nfpoly.py` (float prototype), `nfgen.py` (exact prototype); data `probe_data/loc8r_nf_kkt.*`, `probe_data/loc8r_nf_qdump.txt`.
  - Formal assembly (§20): `loc8r front` (root box, pre-order frontier trace, frontier boxes); data `probe_data/loc8r_front.txt`.
  - Size reduction (§22): `probe_data/loc8_consts_leanT.txt` (constants with the C++ exclusion threshold raised to the Lean threshold).
  - Data is in `discovery/probe_data/`.
- `deliverables/`:
  - `proof_map.md`
  - `limitations_and_status.md`
  - `source_manifest.sha256`
  - `lean_environment.txt`
  - `axiom_inventory.txt`
  - `p8_certificate.json`
- `PROGRESS.md`: the generated journal.
