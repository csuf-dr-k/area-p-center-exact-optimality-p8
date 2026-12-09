# 4. The negative branch and ways the candidate can fail

## 4.1 Non-attainment theorem (full universal scope)

To disprove finite attainment for p=8, prove:

`forall (V : Finset Point), V subset Q -> rho_8(V) < rho_8(Q)`.

The quantifier is over *every finite subset* of Q, of *arbitrary cardinality and arbitrary real coordinates*. It is not enough to check V drawn from a candidate contact graph, all V with |V|<=N for a chosen N, all rational V, or all symmetric V. A numerical sequence of increasingly large finite V approaching the continuous value is also insufficient.

One effective blueprint is:

- establish the true area optimum `R_star = rho_8(Q)` via a separate rigorous global lower-bound/localization argument (or an equivalent exact characterization);
- show, for each arbitrary finite V and for every candidate optimizing eight-center arrangement at R_star, a perturbation exists giving strictly smaller maximum distance to V;
- use compactness and the universal nature of the perturbation argument to conclude that the minimized finite-demand radius is strictly smaller than R_star.

Alternatively prove directly, without characterizing the full set of area minimizers:

`forall finite V subset Q, exists eight centers F, exists r<R_star, Cover(V,F,r)`.

Proving existence of `r<R_star` from a pointwise strict margin may require selecting a finite maximum and managing equality correctly; the finiteness of V is essential. A perturbation that only covers a proper subset of V at lower radius is not enough.

## 4.2 Reuse the *method*, not the p=6 conclusion

The project has an earlier locally verified p=6 universal theorem `P6M.p6_finite_nonattainment`, with reported audited source hash

`bcab0641373eec989381ca4237682dc8023cb0a05d27d6723964f04629ebd012`.

Its methodology (from the earlier review) comprised:

- certified global localization across all real six-center configurations;
- local quadratic/Lagrangian optimality certificates;
- robust contact improvement;
- a final finite-demand strict-slack argument.

The p=6 theorem concerns six facilities and **does not imply** a corresponding p=8 statement. Its algebraic or geometric local lemmas may be reusable only after proving or verifying the exact assumptions for p=8. Avoid import of a p=6 black-box "nonattainment principle" unless a sound generic lemma is explicitly isolated.

A negative p=8 proof must also confront potentially many globally optimal p=8 coverings, symmetry-broken geometries and degenerate configurations. A local perturbation about the symmetrical 1996 candidate by itself proves no universal statement.

## 4.3 A distinct failure mode: the reported area covering is not globally optimal

It is possible that a certified full-square covering with R'<R_cand exists. If found, the degree-28 radius is an upper bound but not the global optimum. This is **not** proof of non-attainment: a finite witness could exist at R', even if none exists at R_cand. Label outcome `CANDIDATE_RADIUS_DISPROVED`; revise the search target and repeat.

It is also possible the original radius equation was transcribed correctly but the reconstructed algebraic geometry chose the wrong root or contact branch. Such failures invalidate that candidate reconstruction, not the theorem.

## 4.4 A formal research decision tree

```
START with candidate R and eight-circle geometry
 |
 +-- exact area coverage at R? -- NO --> correct geometry or seek new candidate
 |                                 YES
 |
 +-- find finite V with exact strict-undercut obstruction at R?
 |       |
 |       +-- YES --> P8-ATT and exact rho_8(Q)=R (no separate global proof)
 |       |
 |       +-- NOT FOUND --> expand search; no negative conclusion
 |                                |
 |                                +-- establish rho_8(Q) rigorously
 |                                |
 |                                +-- prove universal finite-demand slack
 |                                        |
 |                                        +-- YES --> P8-NONATT
 |                                        +-- NO  --> INCONCLUSIVE
 |
 +-- better full-square covering R'<R discovered?
         |
         +-- YES --> CANDIDATE_RADIUS_DISPROVED; restart at R'
```

Do not call the theorem *proved* because a solver completes or because a particular experiment terminates. The final statement must be verified by Lean and independently mathematically audited for statement fidelity.
