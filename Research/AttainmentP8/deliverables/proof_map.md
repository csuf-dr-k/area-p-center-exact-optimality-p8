# Proof map — AttainmentP8 (P8Main.lean sha256 3ff8f3be65b78097b276f4d931aee35b8cb992c22684eb0059dc151829cea579)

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

## Robust step (2026-11-30): `P8Robust.lean`, sha256 `8a33b995…dfdd0b657`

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


## Lean pilot (2026-12-01): `P8Loc.lean` (sha256 `567fae5b…87ba3e`) and `P8Pilot.lean` (sha256 `43e4ab2e…98aada`)

- **`P8X.runP3_sound`** (`P8Loc.lean`): if the packed certificate runs to `true` from the box `B`, with regions that are already good, then `Good Ln Ld Goal B`. The proof is by induction over the instruction list. The cases are:
  - witness (`allFar_sound`);
  - empty box;
  - contraction (`othersFar_sound`, `conValid_sound`);
  - split;
  - Lagrangian leaf (`leafF_sound` ← `leafOK_sound` ← `contact_int` ← `combine_list`);
  - region (`good_mono`);
  - anchor exclusion (`ancFar_sound`);
  - anchor contraction (`conValid_sound` with the anchor as the point and the labeling hypothesis as coverage).
- **`P8X.pK_good`** (`P8Pilot.lean`, 16 subtrees): `runP3_sound` applied to `decide +kernel` evaluations of the packed certificates. Larger subtrees are segmented, and their skeletons refer to the segment roots as regions.

## Radial leaf (2026-12-01): `P8Rad.lean` (sha256 `38ed8242…628b42`), `parts/p8near_bridge.lean`, `P8NearPilot.lean` (sha256 `133e227d…2b04e2`)

- **`P8Rad.radial_excl`**: from `NF.ok` (twelve Boolean checks) and `NF.radOK` for a box, no displacement in the box gives a covering at radius `r` with `r² ≤ L2`. Steps:
  - legitimacy of the polynomial witnesses on the cube (`legit` ← `inSq_sound`, `far_sound`, `ev_near`, `gap_sq`);
  - owner reach (`owner_reach`) and the owner expansion (`owner_lower` ← `comp_lower` ← `sq4_lower`);
  - the other defining facilities (`Ediff_bound` ← `comp_diff`, `resb_bound`, `f2_sym`, `f3_sym3`);
  - quartic coupling (`quart_con` ← `quart_one` ← `abs_f3_le_w`, `wl_bound`, `prod_abs_le`);
  - aggregation with the KKT weights (`NF.agg_lin`, `NF.agg_Hq`, `NF.agg_Cs`, `NF.agg_pen` ← `F1_emb`, `F2_emb`, `F3_emb`, `sel_sum`);
  - the cubic term (`NF.cubic` ← `cubic_global` ← `X_surj` (`Matrix.det_of_isUpperTriangular`, `Matrix.mulVec_surjective_iff_isUnit`), `F3_X`, `F2_X`, `cubic_spec` (Cauchy–Schwarz, `gram_pair`), `psd_sound`), then `cubic_box`;
  - the convex box minimum (`qp_bound` ← `F2_expand`, `min_le_lin`; convexity `M2_psd`).
- **`P8N.rad_good`**: the tree box is mapped exactly to the reference frame (`msLo`, `msHi`, `zIn_cmp`, `cmp_symP`), the covering is transported through the square symmetry (`symP_dist`, `symP_surj`), and `radial_excl` gives `P8X.Good` for every goal.
- **`P8N.pK_good`** (`P8NearPilot.lean`, 4 subtrees): `P8X.runP3_sound` with the radial boxes (and, for the skeletons, the segment roots) as regions; the radial regions are good by `rad_good`.

## Formal assembly (2026-12-03): `P8Assembly.lean` (sha256 `82eec1b5…a65cff`) and `P8AccPilot.lean` (sha256 `7e3abafa…0b1273`)

- **`P8A.anchor_relabel`**: the seven anchors are pairwise at squared distance ≥ 7/25 (`anchorQ_sep`, kernel) and in the square; two anchors in one disk of radius `r` are within `2r` (`same_disk_pair_bound`), so distinct anchors have distinct coverers (`anchor_labeling`); the injection extends to a permutation (`extend_perm`).
- **`P8A.loc_of_root`**: `ρ₈(Q) ≤ R_hi < RT` (`rho_le_RT` ← `P8F.main`); relabel; each facility lies in the root box (`rootOK_anc`, `rootOK_free`); apply `Good` for the localization goal; compose the permutations.
- **`P8A.root_good`**: `P8X.runP3_sound` with the 632 frontier boxes as regions and the kernel-checked skeleton `skel_ok`.
- **`P8A.loc_of_frontier`, `P8A.nonatt_of_frontier`**: `loc_of_root rootBox root_ok (root_good …)`, then `P8R.nonatt_of_loc`.
- **`P8A.acc_good`**: the image of a scaled box under `P8R.dsym g` is a rational rectangle (`imgRect`, `img_in`); inclusion in `P8R.msBox` (`rectSubQ_in`) after the relabeling gives the localization goal. Instances `acc0_good`, `acc1_good` (kernel).
- **`P8A.a628_good`, `P8A.a227_good`** (`P8AccPilot.lean`): `runP3_sound` for the localization goal with regions = radial leaves (`P8N.rad_good`) ++ acceptance boxes (`acc0_good`, `acc1_good`) ++ segments; `aK_root_eq : frontier[K]? = some aK_root` (kernel).
- **`P8A.nonatt_of_rest`**: `nonatt_of_frontier`, with the two acceptance subtrees discharged and the other frontier boxes good for every goal by hypothesis.

## Size reduction (2026-12-03): `P8LocC.lean` (sha256 `329f6577…d94a1d`) and `P8CompPilot.lean` (sha256 `09abcf03…cffeef`)

- **`P8X.runD_sound`**: `runD dec` performs at each step `stepOK` and `next` of the decoded instruction; `runG_cons` shows `runG (I :: rest) (B :: stk) = stepOK I B && runG rest (next I B stk)`, so an accepted `runD` run yields an accepted `runG` run (`runD_runG`, induction over the packed list), and `runG_sound` applies. No property of the decoder is used.
- **`P8X.runC_sound`**: `runD_sound` with the compact decoder `decK` (tags 9 and 10 rebuild the new rectangle from the current box with `setSide`).
- **`P8A.fK_good`, `P8A.pilot_good`** (`P8CompPilot.lean`, 20 frontier boxes): `runC_sound` with regions = radial leaves (`P8N.rad_good`) and segments; `fK_root_eq : frontier[K]? = some fK_root` (kernel), `fK_mem` via `List.mem_of_getElem?`.

## Full program (2026-12-04): `P8A.p8_nonatt : PC.P8_NONATT` (`cert/P8Cert/Final.lean`, sha256 `b8ea2e87…a04920`)

- **`P8A.p8_nonatt`** = `P8A.nonatt_of_frontier P8A.frontier_good` (`nonatt_of_frontier`: §20 of REPORT; uses `P8R.nonatt_of_loc`, `P8R.ms_robust`, `P8F.main`, `PC.rho_attained`).
- **`P8A.frontier_good : ∀ B ∈ frontier, Good Ln Ld LocGoal B`**: `frontier` is `front_0 ++ … ++ front_6`; for each chunk, a `List.forall_mem_cons` chain whose entries are `f<K>_good LocGoal` (exclusion) or `a<K>_good` (acceptance); `f<K>_root`/`a<K>_root` unfold to the literal frontier boxes.
- **`P8A.f<K>_good`, `P8A.a<K>_good`**: `P8X.runC_sound` with regions = radial leaves (`P8N.rad_good` ← `P8Rad.radial_excl`), acceptance boxes (`P8A.acc0_good`, `acc1_good`; acceptance subtrees only) and segment roots (each `runC_sound` of its own `decide +kernel` check).
