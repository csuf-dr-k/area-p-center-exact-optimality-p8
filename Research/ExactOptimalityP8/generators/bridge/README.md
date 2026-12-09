# Polynomial-bridge data pipeline (own code; untrusted until Lean)

Run with the conda `py311` interpreter (sympy 1.13.3, mpmath, gmpy2), at `nice -n 19`, from this directory.

1. `elim1.py` — explicit elimination (d by g0, c by f2, a by f1): two polynomials S1, S2 in (b, r) of degree 20
   in b, both irreducible apart from r^2.  Exploration only.
2. `modshape.py` — shape polynomials a(r), b(r), c(r), d(r) modulo P28: Euclid over GF(p)[r]/(P28) for
   primes below 2^62, CRT and rational reconstruction (stable after a 262-digit modulus) -> `shape_rec.pkl`.
3. `verify_shape.py` — exact check over Q: f1..f4, g0 at the shape point vanish modulo P28; numeric values at
   the real root match the frozen seed midpoint to 45 digits.
4. `mk_data.py` — integer numerators (common denominator, 109 digits), exact quotients by P28 (integer
   coefficients), literature-coefficient comparison -> `bridge_data.pkl` (also writes a scratch timing test).
5. `plan_check.py` — root interval of width 1e-60 (`root_iv.pkl`), exact emulation of the kernel interval
   checks, sign of the divided difference on the literature interval.
6. `../gen_bridge.py bridge/bridge_data.pkl bridge/root_iv.pkl parts/J_bridge.lean` — the Lean part.

Every claim is re-checked by Lean: identities by `ring`, enclosures by `decide +kernel` on `PE.posB`,
the sign change of P28 by `norm_num`.
