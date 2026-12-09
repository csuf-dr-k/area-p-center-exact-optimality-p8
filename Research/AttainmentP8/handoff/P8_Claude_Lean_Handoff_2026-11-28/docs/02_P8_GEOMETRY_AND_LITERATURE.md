# 2. Eight-circle candidate, geometry reconstruction, source fidelity

## 2.1 The specific p=8 lead

Primary source: J. B. M. Melissen and P. C. Schuur, "Improved Coverings of a Square with Six and Eight Equal Circles", *Electronic Journal of Combinatorics* 3 (1996), R32, Section 3.2 and Figure 3b. The supplied primary source is `reference/MelissenSchuur1996.pdf`.

The paper reports an improved full-square covering with eight equal circles:

- radius `R_cand = 0.26030010588652494367050864655...`, compared with the earlier circa 0.2605481431 configuration;
- two reflection axes in the square (use as a discovery simplification, **not** as a condition on every conceivable optimum);
- a pentagon in one quarter of the square with five vertex coordinates/degrees of freedom plus R (six unknowns in the authors' description), five quadratic geometric equations, and an additional local-minimality/stationarity condition;
- a degree-28 irreducible integer polynomial for R, derived by introducing differentiated unknowns and using a Groebner basis;
- the candidate root is described by the authors as the smallest positive root of that polynomial.

The supplied page-5 Figure 3b is reproduced as `reference/P8_Figure3b.png`. It is a **picture of a numerical candidate**, not an exact coordinate or covering certificate. The figure cannot be used to silently infer identities of contacts or full coordinate formulas. Reconstruct them explicitly, verify each equation and isolate the physically correct algebraic branch.

The full coefficient array, in ascending powers R^0 through R^28, is in `reference/p8_radius_polynomial.json`. Check it against pages 4-5 of the paper. A rational interval bracket `[0.260300105886, 0.260300105887]` has opposite polynomial signs, as independently reproduced by the included diagnostic script. The independent exact-rational script also encloses the derivative between -33 and -32 throughout this bracket, so the polynomial has exactly one root **in this interval**. The calculation must still be reproduced or trusted appropriately inside Lean. Neither the root isolation nor the polynomial establishes branch fidelity, full-square covering or global optimality.

## 2.2 Required contact-network reconstruction

Discovery work must create a stable object table with the following exact information:

1. Eight center labels and their coordinate expressions in a common algebraic representation; record the two reflection maps explicitly.
2. Critical square boundary points, vertices/intersections of disks and Voronoi boundaries, and all polygon vertices used for the exact coverage partition. Every label must have an exact definition (polynomial relations + isolating box, rational expression in a uniquely isolated primitive element, or an equally verifiable alternative).
3. Contact incidences: for each claimed tight contact `(v,center)`, the exact equality `d2(v,center) = R^2`.
4. Other required incidences and strict separation inequalities with exact sign certificates.
5. A square partition, preferably the exact (closed) Voronoi cells or an equivalent polygonal/triangular decomposition, with certified disk containment.
6. Evidence that the selected branch lies in the unit square and exhibits the claimed combinatorial topology.
7. Source for each equation: publication, geometric derivation, or symbolic elimination, explicitly distinguished.

**Important:** The degree-28 equation for R does not uniquely define the eight centers. The original paper's stationarity equations and elimination are a way to reconstruct a locally optimized geometry, not a proof that this is the best arrangement globally. A proof of finite attainment will supply global optimality separately through the finite obstruction.

## 2.3 Exact covering certificate (recommended)

A transparent and Lean-friendly certificate is a finite family of **closed triangles** whose union contains Q, each tagged with a center i such that all three vertices satisfy `d2(vertex,C_i) <= R^2`.

Why this works: a closed Euclidean disk is convex, so if its radius-R disk contains all three triangle vertices, it contains the triangle's entire convex hull. Check the polygon/triangle partition of Q using exact orientation and intersection inequalities. Triangle regions may share boundaries. An alternative is to construct each clipped Voronoi polygon (Q intersect finitely many halfspaces) and check each of its vertices against its own center; a convex function (squared distance) attains its maximum over a convex polygon at a vertex. Both are finitely checkable in exact arithmetic.

**Do not use only** a numerical grid, sampled points, rendered image, or a finite collection of disk-contact checks to claim all of Q is covered. A subdivision checker is acceptable if it yields a complete terminating proof at exact R; near tangencies naive interval subdivisions may not terminate because there is no strict slack.

## 2.4 Auxiliary literature and limits of transfer

- Suzuki and Drezner (1996), *The p-center location problem in an area*: continuous area coverage; Voronoi and finishing-up heuristic. An upper bound/heuristic, not an automatic global-optimality theorem for p=8.
- Nurmela and Oestergard (2000), *Covering a Square with Up to 30 Equal Circles* (`reference/HUT-TCS-A62.pdf`): Table 1 reports the same p=8 radius to high precision and discusses underdetermined geometric contact networks; numerical confirmation is not a proof of the adversarial finite-witness claim. The study explicitly cautions that locally optimal contact networks may have continuous degrees of freedom.
- Melissen and Schuur (1996), Section 4: geometric/combinatorial lower bounds from point subsets. Their method motivates finite witnesses but the displayed bounds for p=8 do **not** establish the candidate radius.
- Liu (2022), *Two lower-bounding algorithms for the p-center problem in an area*: explains the finite-demand p-center lower-bound relationship and its practical computational difficulty. The present theorem asks for **exact equality** at one finite set, which is stronger than numerical convergence of discrete lower bounds.
- Callaghan, Salhi and Nagy (2017), exact continuous planar **finite-demand** p-center algorithms: potentially useful for search and verification but do not alone verify full-area coverage.
- Cafieri and Messine (2025): rigorous interval-based global optimization for selected six-circle rectangle configurations. A methodological reference for certified inequalities, not a previously proved p=8 theorem.

## 2.5 What not to assume

- No established exact global p=8 area-optimal radius is supplied here.
- The existence of reflection axes in a good candidate does not imply every global optimum has those axes.
- A stationarity equation proves neither global optimality nor finite attainment.
- A finite contact set requiring the candidate eight centers to be optimal **within one fixed topology** does not automatically force the global finite p-center optimum.
- An exact polynomial for a *candidate radius* is not a proof that its root is a feasible covering radius; branch reconstruction and a continuous coverage certificate are needed.
