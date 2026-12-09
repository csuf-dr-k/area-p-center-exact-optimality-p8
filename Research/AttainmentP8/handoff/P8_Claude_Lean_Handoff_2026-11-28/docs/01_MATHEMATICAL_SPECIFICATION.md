# 1. Exact mathematical specification and theorem targets

## 1.1 Domain, center convention, distance

Let `Q = {(x,y) in R^2 : 0 <= x <= 1, 0 <= y <= 1}`. Distance is Euclidean. Let `F = (f_1,...,f_p) in Q^p`, p >= 1, and define the squared distance `d2(u,v)=(u_x-v_x)^2+(u_y-v_y)^2`.

For a (possibly infinite) `S subset Q`, define

`rad_p(S,F) = sup_{v in S} min_{1<=i<=p} ||v-f_i||`, and

`rho_p(S) = inf_{F in Q^p} rad_p(S,F)`.

Set `rad_p(empty,F)=0`. For nonempty compact S the sup is a max. For finite V the sup is a finite max and the inf is attained, because `Q^p` is compact and `F |-> max_{v in V} min_i ||v-f_i||` is continuous. Likewise the continuous square case admits a minimizing center tuple. The definitions should be set up to avoid inconsistent empty-set behavior in Lean.

Centers may equivalently range over all of `R^2`: coordinatewise clipping/projection into `Q` does not increase the distance to points in `Q`. PROVE this reduction before using it. Do not assume that centers are drawn from V or from a fixed grid.

An exact-radius covering predicate avoiding square roots is:

```
Cover(S,F,R) :=
  (R >= 0) AND
  (forall v in S, exists i : Fin p, d2(v,F i) <= R^2)
```

The p-center optimization is the least nonnegative R for which such a tuple exists. The full-square demand case and arbitrary finite-set demand case should use the **same** cover predicate.

## 1.2 Main dichotomy, exact quantifiers

**P8-ATT**:

`exists (V : Finset R2), (forall v in V, v in Q) AND rho_8(V)=rho_8(Q)`.

**P8-NONATT**:

`forall (V : Finset R2), (forall v in V, v in Q) -> rho_8(V)<rho_8(Q)`.

Other types representing a finite subset (`Set.Finite`) are acceptable, provided that the extracted final result is logically equivalent and covers every finite subset, not just sets with bounded or assumed cardinality, rational coordinates, symmetric data, or special contact patterns.

For each finite `V subset Q`, monotonicity gives `rho_8(V) <= rho_8(Q)`. Consequently, `not P8-ATT` is logically equivalent to `P8-NONATT` (using classical quantifier negation and order trichotomy). Prove the equivalence in the generic p library.

The following is a stronger, constructive sufficient condition for P8-ATT:

**P8-CERT**: there exist `R>0`, `C:Fin 8 -> Q`, finite `V subset Q` such that

(A) `forall x in Q, exists i:Fin 8, d2(x,C_i) <= R^2`;

(B) `forall r, 0<=r<R -> forall F:Fin 8 -> Q, exists v in V, forall i, d2(v,F_i)>r^2`.

Then `rho_8(Q)<=R` by (A) and `rho_8(V)>=R` by (B), while `rho_8(V)<=rho_8(Q)` by monotonicity. Hence equality to R. A direct proof of `rho_8(V)>=R` from B should explicitly handle the infimum/minimizer and radius-zero boundary cases.

An equivalent lower-certificate predicate may be written without radius quantification:

`forall F:Fin 8 -> Q, exists v in V, forall i, d2(v,F_i) >= R^2`.

**Why equivalent?** Since V and Fin 8 are finite, the chosen maximum nearest-center distance is attained; if it is >=R, no r<R is feasible. Conversely if a particular F has max nearest distance < R, it gives a smaller feasible radius. When moving between formulations, carefully handle R>0 and square roots. Note that `>=R^2` is NOT `>R^2`.

## 1.3 A required simultaneous optimality lemma

Generic theorem for all p>=1, all R>=0:

```
continuous_cover_and_finite_lower_bound
  (coverQ : exists F, Cover(Q,F,R))
  (lowerV : exists finite V subset Q, rho_p(V)>=R)
  : rho_p(Q)=R AND rho_p(V)=R
```

The formal proof may use explicit minimizing witnesses instead of an infimum if more convenient. The equality result should be completely generic in p.

## 1.4 Compactness and finite approximations (NOT attainment)

Establish:

- Set monotonicity: `A subset B => rho_p(A)<=rho_p(B)`.
- Radius monotonicity: `Cover(S,F,r) AND r<=s => Cover(S,F,s)` for 0<=r<=s.
- Optimal center existence for finite V and Q.
- For every delta>0 there is a finite delta-net `V_delta subset Q` such that each x in Q is within delta of some v in V_delta.
- If `V_delta` is such a net, then `rho_p(Q) <= rho_p(V_delta)+delta`, by the triangle inequality and a center tuple optimal for V_delta.
- Consequently `rho_p(Q) = sup_{V finite subset Q} rho_p(V)`.

**The last equality does NOT imply a finite V attains the supremum.** It is consistent with p=6 non-attainment and must not be mistaken for the desired theorem.

## 1.5 Three mutually distinguished research outcomes

1. **Attainment proven**: exact finite witness and certified area cover at the same radius.
2. **Non-attainment proven**: universal strict inequality for every finite V at the *actual* continuous optimum.
3. **Candidate disproved**: a full-square covering with radius `< R_cand` is found and certified. This defeats the 1996 numerical candidate but does not decide attainment at the new true optimum. Return to discovery with the better candidate.

Failure to discover a finite witness, local stationarity of a covering, a positive solver MIP gap, or exhaustion of a limited finite-cardinality search are none of these theorems.
