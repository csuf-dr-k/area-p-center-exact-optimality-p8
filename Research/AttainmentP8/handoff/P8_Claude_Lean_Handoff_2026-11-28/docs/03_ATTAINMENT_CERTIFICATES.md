# 3. Positive branch: a finite obstruction to strict improvement

This is the primary research route for p=8 and the key reusable method for other p.

## 3.1 The finite p-center problem as a coloring problem

Take a proposed finite demand set `V={v_0,...,v_(n-1)}` within Q, and target radius `R>0`. For a nonempty `S subseteq V`, let `MEC(S)` be the radius of the smallest Euclidean disk containing S, with centers permitted anywhere in R^2 (one may subsequently project into Q). A cluster S is coverable at radius r iff `MEC(S)<=r`.

For each S of size 2 or 3 with `MEC(S) >= R`, form a **critical hyperedge**. Singletons never obstruct R>0. Define hypergraph `H_R(V)` by these edges.

**Key theorem (finite obstruction equivalence).** For fixed finite V and R>0:

`rho_p(V) >= R` if and only if `H_R(V)` is NOT p-colorable.

Here a p-coloring is a map `color:V->Fin p` such that no critical hyperedge is monochromatic. Color classes are the points assigned to a common facility (possibly empty).

Proof, forward implication: If a proper p-coloring existed, each color class would contain no pair/triple with MEC>=R. For every nonempty color class, all its subsets of cardinality at most 3 have MEC<R. By finiteness there is a **single r<R** exceeding all these finitely many MEC values (also r>=0). The planar Helly theorem applied to the closed disks `{ B(v,r) : v in color class }` says that if every triple of disks intersects, then all intersect (the cases with at most 2 disks are immediate). Therefore a radius-r disk covers each color class. Hence `rho_p(V)<R`, contradiction.

Proof, reverse implication: If `rho_p(V)<R`, choose a center tuple covering V at some r<R and color each v by a center that covers it (choose a deterministically least-indexed one to avoid any choice ambiguity). A monochromatic critical edge would be contained in a radius-r disk, which contradicts `MEC(S)>=R`. Hence the coloring is proper. Contrapose.

**Warning about equality**: The weak inequality `MEC(S) >= R` is INTENTIONAL. An edge with MEC exactly R is forbidden at *every radius r<R* but may be coverable at R. If one instead uses only `MEC(S)>R`, the hypergraph can miss attainment-obstructing edges. Conversely proving that eight radius-R disks do not cover V would contradict a certified radius-R full-square covering.

For **positive proof soundness**, a weaker, easier-to-formalize certificate suffices: supply *some* pair/triple edges each certified to have MEC>=R and prove those edges admit no proper p-coloring. Completeness of all critical-edge enumeration and formal Helly are not required to check this sufficient certificate. They are valuable generic search/correctness lemmas, but should not block a successful short witness.

## 3.2 Lean-friendly geometric inequality: weighted variance certificate

For each proposed critical edge `E={v_1,...,v_k}`, k=2 or 3, exhibit nonnegative **exact** weights `lambda_i` satisfying `sum lambda_i=1`. Define `m=sum(lambda_i * v_i)` and

`W(E,lambda) = sum(lambda_i * ||v_i||^2) - ||m||^2`.

Prove the elementary identity, valid for every center c in R^2:

`sum_i lambda_i * ||v_i-c||^2 = ||c-m||^2 + W(E,lambda)`.

Thus if `W(E,lambda)>=R^2`, every center c has at least one v in E at squared distance >=R^2. In particular, no disk of radius r<R can cover all of E. This gives a **small finite exact arithmetic certificate** for every critical edge, avoiding the need to implement circumcircle formulas in the trusted proof checker. The actual search may use any MEC algorithm or symbolic geometry, but Lean can verify the supplied weights and squared-distance identity directly.

The weights need not be rational when the contact coordinates are algebraic. If rational weights suffice, use them; otherwise represent each as an exactly isolated algebraic value and verify all sign conditions. No floating tolerance is admissible in the final inequality `W>=R^2`. A certificate with `W=R^2` is perfectly valid, and is often precisely what the optimal geometry predicts.

For a pair `{a,b}` choose weights `1/2,1/2`: `W=||a-b||^2/4`. For an acute triangle the circumcenter's barycentric coordinates provide valid nonnegative weights; for an obtuse triangle the support may reduce to the two endpoints of its longest side. Weighted certificates of size up to 3 match the fact that Euclidean minimum covering circles in R^2 have at most 3 support points.

**Soundness proof without Helly**: given any eight centers F and an assignment `color(v)` to a nearest center, the verified hypergraph noncolorability gives a monochromatic E; its weighted geometric certificate forces `d2(v,F_color(v))>=R^2` for some v in E. Therefore `max_v min_i d2(v,F_i)>=R^2` and no r<R covers V. The only heavy combinatorics is the exactly verified finite coloring obstruction.

## 3.3 Build the non-p-colorability certificate

The hypergraph is a finite list of vertex-index subsets `E`, each with an exact variance/weight certificate. The checker must establish:

1. Each E refers to actual indices in V, has 2 or 3 **distinct** indices, and its weights are nonnegative and sum to 1.
2. Each E satisfies `W(E,lambda)>=R^2` in exact arithmetic.
3. There is **no** function `color:Fin n -> Fin 8` avoiding monochromaticity on all the certified edges.
4. The obstruction checks precisely eight colors, even if some colors are unused.

For exploration, SAT or a branch-and-bound graph coloring algorithm may search for a proof of UNSAT. Encode one-hot variables `x_(v,c)` for vertex v and color c. Enforce exactly one color per vertex and, for every edge E and color c, add `OR_{v in E} (NOT x_(v,c))`. No satisfying assignment means no proper 8-coloring. The final Lean proof must either evaluate a formally correct finite decision procedure or check a finite *proof object* (e.g. a verified resolution/LRAT checker). An external solver's claim of UNSAT without a checked certificate is not enough.

A plain `decide` proof on a small finite instance is acceptable if it actually reduces successfully in Lean's kernel. If using `native_decide`, disclose possible `Lean.trustCompiler` dependency and the exact axiom audit. Do not pretend `native_decide` has the same trusted base as a kernel-evaluated decision.

## 3.4 How to discover a candidate V

- Reconstruct all eight center coordinates and the exact critical contact network of the 1996 candidate.
- Enumerate its tight contacts with the boundary and neighboring circles, including interior triple-disk intersections, Voronoi vertices and quarter-square pentagon vertices. Include square corners where geometrically relevant.
- Start with these finite contacts; consider symmetry orbits, but retain unrestricted V-search as a possibility.
- Compute for each pair/triple whether its MEC is >= a high-precision candidate R, using robust numerical intervals. A near-tie is a target for exact algebraic confirmation, not a rounded threshold decision.
- Construct the critical-edge hypergraph, test 8-colorability, and optimize witness cardinality if an obstruction is found. Obtain one certificate first; cardinality minimality is a **separate later project**.
- For each selected hyperedge derive a nonnegative weighted variance witness. For any edge lacking convenient weights, recompute exact MEC support; drop redundant edges if possible.
- If the critical-contact set is 8-colorable, use local or global optimization over additional demand points to find a stronger V. Do not conclude p=8 non-attainment from failure on the initial contact set.
- Try alternative exact representations if symbolic elimination of all coordinates is onerous: primitive-element field representation, triangular algebraic extensions with isolation bounds, interval algebra with exact decision proofs, or a certified rational sequence plus compactness argument. Preserve correctness at equality.

A finite V attaining R need not be unique or symmetric. No cardinality is established in the source; do not impose one. The p=7 16-point witness work is a useful **regression example** for finite obstruction methods, not a cardinality predictor for p=8.

## 3.5 Full constructive attainment theorem

Input artifacts:

- `R`: exact real algebraic or otherwise exact positive real, with a uniqueness/branch specification;
- `centers[8]`: exact points in Q;
- `coverage_partition`: exact triangles (or equivalent verified Voronoi polygons) proving every x in Q lies in a disk centered at one of these eight centers;
- `V`: finite exact points in Q;
- `critical_edges`: 2- or 3-point subsets of V with verified nonnegative exact weights, unit total weight and W>=R^2;
- `noncolorability_proof`: proof that these edges admit no 8-coloring.

Prove:

```
Theorem p8_finite_attainment:
  exists V : Finset Point,
     (forall v in V, v in unitSquare) /\
     rho 8 (V : Set Point) = rho 8 unitSquare.
```

Stronger reporting theorem (preferred):

```
Theorem p8_exact_radius_and_witness:
   rho 8 unitSquare = R /\
   rho 8 V = R.
```

Neither theorem may be stated as proved until the proof body and transitive dependencies have been compiled, audited and checked against the intended mathematical definitions.

## 3.6 A realistic practical difficulty

The p=8 degree-28 radius may make exact coordinate arithmetic expensive. **Separate discovery from proof**: use high-precision numerical/symbolic programs to find coordinates and edge lists, then generate small checkable exact certificates. Avoid relying on a giant monolithic elimination or a black-box global optimizer inside Lean. The certificate should consist of many small independently checked equalities and inequalities, with fast failure and precise diagnostic information.
