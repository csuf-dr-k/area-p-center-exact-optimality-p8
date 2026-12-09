# Algebraic candidate and near-field theorem

## 1. Definitions and target

Q=[0,1]^2; sqd(x,y)=(x_1-y_1)^2+(x_2-y_2)^2. Cover(Q,F,s) means s>=0 and every x in Q has some i in Fin 8 with sqd(x,F_i)<=s^2. Centers in R^2 may be unrestricted. Projection coordinatewise to Q is nonexpansive relative to all x in Q, so the constrained and unrestricted optimal radii agree. With constrained centers, Q^8 is compact, and R(F)=max_{x in Q} min_i ||x-F_i|| is continuous (indeed Lipschitz in the maximum center displacement). Thus a global minimizer exists. This avoids requiring a global localization theorem for all feasible layouts if the previous localization only treats minimizers.

Target: `IsLeast {s : R | exists F : Fin 8 -> R^2, Cover Q F s} R8`, with R8 exactly characterized below. Also provide the equivalent rho equality using the existing PC definitions. Existing nonattainment is already unconditional and not a new obligation.

## 2. Symmetric candidate (symmetry is not imposed on competitors)

Let H=1/2, h=H-2b, k=H-2a, u=H-c, v=H-d-r. The four contact polynomials and equilibrium equation are

```
f1 = a^2+b^2-r^2
f2 = c^2+h^2-r^2
f3 = d^2+k^2-r^2
f4 = u^2+v^2-r^2
g  = a*d*h*u-b*c*k*v
```

Set all five equal to zero. Define (a*,b*,c*,d*,r*) as the unique real root in the rational closed box specified in `data/exact_candidate_seed.json`. Halfwidth 10^-40, frozen rational midpoint (decimal approximations displayed here only):

```
a 0.15569439577864531376516601626871102320587954327689391334398277821078668381538356
b 0.20860345214703099426806086620429122914264265803449032476168031766765471477924224
c 0.2467821882307624859557362422835877415527003697357112423712744607153757708704055
d 0.17939330303642032658504922529494120043602253734054616846745483265132641181396511
r 0.26030010588652494367050864655163060377584407105988691790762263654205796133745859
```

These were reconstructed from the archived reflection-symmetric geometry, not a guessed PSLQ polynomial. The candidate coordinates are (archived order, zero-based):

```
0 (1-c,H)    right middle
1 (H,1-d)    top middle
2 (c,H)      left middle
3 (1-a,1-b)  top right
4 (1-a,b)    bottom right
5 (a,1-b)    top left
6 (H,d)      bottom middle
7 (a,b)      bottom left
```

All variables a,b,c,d,r,h,k,u,v are strictly positive in the root box. The candidate has both axis reflections and 180-degree symmetry; a 90-degree rotation produces the other orientation. Permutations of center indices are irrelevant. Do not assume global uniqueness or force symmetry on competing layouts.

### Certified root isolation

For P=(f1,f2,f3,f4,g), m the rational midpoint, and B=DP(m)^(-1), define Phi(z)=z-B P(z). Exact interval calculations on the box bound infinity norm of I-B DP by q<9.06e-39 and infinity norm of B P(m) by e<4.80e-81. With delta=10^-40, e+q delta<delta and q<1. The mean-value bound gives a self-map contraction on the box, hence a unique fixed point. Since B is invertible, the fixed point is exactly the unique zero of P in this box. In Lean reuse the p=9 root-isolation proof/interval polynomial checker, or prove the contraction estimate directly using polynomial derivative bounds. The actual rational values are in the source, not the rounded displayed diagnostics. Avoid reliance on numerical roots or added existence axioms.

### Relation to the literature

Melissen–Schuur (1996), EJC 3 R32, section 3.2, provide a degree-28 polynomial for this covering family. `data/literature_p8_polynomial.json` contains its coefficients in ascending order and a rational isolating interval. An exact Sturm count gives one root in that interval, which contains the new system radius box. This does NOT prove equality. An optional exact elimination identity or separate proof of equivalence of the defining systems, combined with root isolation, can establish the relation. Neither the polynomial nor the published covering construction establishes unrestricted global optimality. Use the isolated multivariate root as the primary target so the global theorem does not depend on difficult elimination. If proving an elimination identity, verify exact polynomial membership after clearing nonzero denominators, rather than accepting a numerical residual.

## 3. Exact continuous upper bound

Fourteen critical points and incident owner sets (matching data):

```
 0 (0,0)          [7]
 1 (0,2*b)        [2,7]
 2 (0,1-2*b)      [2,5]
 3 (0,1)          [5]
 4 (2*a,0)        [6,7]
 5 (2*a,1)        [1,5]
 6 (H,d+r)        [0,2,6]
 7 (H,1-d-r)      [0,1,2]
 8 (1-2*a,0)      [4,6]
 9 (1-2*a,1)      [1,3]
10 (1,0)          [4]
11 (1,2*b)        [0,4]
12 (1,1-2*b)      [0,3]
13 (1,1)          [3]
```

Additional vertices 14–17 are circumcenters of triples (2,6,7),(1,2,5),(0,4,6),(0,1,3), respectively, defined by two linear equal-distance equations with determinants proved nonzero. Exact checks give strictly smaller squared distance than r^2 for their owners and strictly greater squared distance for nonowners than for owners (the same strict nearest-owner comparison holds at the critical points). Every critical incidence squared distance minus r^2 is a rational linear combination of f1..f4, verified by polynomial coefficient matching.

The eight polygons in counterclockwise order:

```
0 [17,7,6,16,11,12]
1 [15,7,17,9,5]
2 [15,2,1,14,6,7]
3 [17,12,13,9]
4 [16,8,10,11]
5 [15,5,3,2]
6 [14,4,8,16,6]
7 [14,1,0,4]
```

Every directed edge has all other cell vertices strictly to its left. It is a square side or the bisector with the unique other common owner of its endpoints. Orient square edges using the square midpoint, bisectors using the cell's center. For any x in Q pick a nearest center: all its polygon edge inequalities hold, hence it belongs to that polygon. Convexity of squared norm implies distance <=r there. The corner (0,0) has nearest distance exactly r, giving equality for this layout. Reuse p=9 or Qinghua general fan and edge geometry lemmas. Circumcenter owner equalities follow algebraically from the defining linear equations. No area computation or discretization is needed.

## 4. New local lower-bound certificate

For each of 26 critical incidences (j,i) assign a weight L_{ji}. Let

```
Y=b/h; Z=a/k; W=b*c/(h*u); T=2*Z*d/r.
```

For the four corner contacts give zero weight. For a side contact, give the corner facility weight 1; give a left/right middle facility weight Y and a top/bottom middle facility weight Z. At the two interior triple contacts 6,7 give the left/right middle facilities weight W and the top/bottom middle facility weight T. These 22 remaining weights are strictly positive. The four corner facilities are indexed 3,4,5,7.

Equilibrium holds at each center in both coordinates and at each contact in every free coordinate (both for interior, tangent coordinate for side, none for corner). To see why, use antipodal side vectors at each corner facility; tangential contact equations b=Y*h and a=Z*k; the middle center equations W*u=Y*c and T*r=2*Z*d; and interior contact equation T*r=2*W*v, which is exactly g=0 after multiplying by the positive denominators. Reflection gives the other equations. The script verifies all equations by exact polynomial reduction modulo g after clearing denominators. Normalize all weights by their positive sum to obtain lambda.

For any competing layout F' and moving contacts V' with the same fixed coordinates at corners and sides, satisfying every incidence inequality sqd(V'_j,F'_i)<=s^2, expand the squares. The cross terms cancel by equilibrium, so

```
s^2 >= sum lambda_{ji} sqd(V'_j,F'_i)
    = r^2 + sum lambda_{ji} ||(V'_j-V_j)-(F'_i-F_i)||^2 >= r^2.
```

This gives a global bound on the incidence model, not yet on all possible coverings. It is a geometric moving-witness argument; fixed finite demand sets cannot establish the sharp lower bound because nonattainment has already been proved. Equality forces all positive-edge displacements equal along each connected component. The positive graph on the centers and noncorner contacts is connected; side contacts on both horizontal and vertical sides force a common displacement to be zero. Thus equality within the certified topology implies the same ordered center configuration (optional local rigidity theorem).

## 5. Uniform near-field topology: coordinatewise eta=1/100

For arbitrary F' such that |F'_i[k]-F_i[k]|<=eta for every coordinate, let Delta_i=F'_i-F_i. At corners keep V'_j=V_j. At a side contact keep its fixed coordinate and solve one equal-distance equation; at an interior triple solve two equal-distance equations. In relative coordinates z=V'_j-V_j and base owner i, for other owner l:

```
delta_n = -2 (V_j-F_n).Delta_n + ||Delta_n||^2
2 (F'_l-F'_i).z = delta_l-delta_i
```

All nonowners l satisfy strict gap

```
sqd(V'_j,F'_l)-sqd(V'_j,F'_i)
= sqd(V_j,F_l)-sqd(V_j,F_i)+delta_l-delta_i+2*z.(F'_i-F'_l) > 0.
```

Using the candidate root box and Delta in [-eta,eta]^16, exact rational interval bounds certify all required determinants/denominators exclude zero, free witness coordinates remain in (0,1), and all nonowner gaps stay strictly positive. `move_check(1/100)` passed. This implies the moved witness has exactly the designated nearest owners. Any true covering at radius s then satisfies all the moving incidence inequalities, so s>=r by the stress inequality. The proof applies to arbitrary asymmetric competitors within this neighborhood, and to every symmetry image/relabeling. This result is Python-audited and mathematically specified, but not yet Lean checked.

The missing theorem is global exclusion/localization of all possible global minimizers to these neighborhoods. See GLOBAL_PROOF.md.
