#!/usr/bin/env python3
"""Source transcription/rational-root-bracket diagnostic, NOT a Lean proof.

Usage:
  python scripts/check_candidate_polynomial.py
"""
import json
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "reference" / "p8_radius_polynomial.json"


def horner(cs, x):
    y = Fraction(0, 1)
    for c in reversed(cs):
        y = y * x + c
    return y


def horner_interval(cs, xlo, xhi):
    """Outward exact-rational interval Horner evaluation."""
    a = b = Fraction(0, 1)
    for c in reversed(cs):
        products = (a * xlo, a * xhi, b * xlo, b * xhi)
        a, b = min(products) + c, max(products) + c
    return a, b


def main():
    d = json.loads(SRC.read_text(encoding="utf-8"))
    cs = d["coefficients"]
    assert len(cs) == 29 and cs[-1] != 0 and d["degree"] == 28
    qlo = d["bracket"]["lower"]
    qhi = d["bracket"]["upper"]
    lo = Fraction(qlo["numerator"], qlo["denominator"])
    hi = Fraction(qhi["numerator"], qhi["denominator"])
    assert 0 < lo < hi
    flo, fhi = horner(cs, lo), horner(cs, hi)
    print("Polynomial degree:", len(cs) - 1)
    print("Lower endpoint:", lo, "P(lower) sign:", 1 if flo > 0 else -1 if flo < 0 else 0)
    print("Upper endpoint:", hi, "P(upper) sign:", 1 if fhi > 0 else -1 if fhi < 0 else 0)
    assert flo > 0 and fhi < 0
    deriv = [k * cs[k] for k in range(1, len(cs))]
    dbound_lo, dbound_hi = horner_interval(deriv, lo, hi)
    # Proves P'(x) < 0 throughout this narrow rational interval,
    # assuming the usual mean value theorem and exact interval semantics.
    assert Fraction(-33) < dbound_lo <= dbound_hi < Fraction(-32)
    print("Exact rational derivative enclosure: -33 < P'(x) < -32 on bracket")
    print("Hence exactly one polynomial root in the rational bracket.")
    # Bisection with exact rational arithmetic gives reproducible digits;
    # this does not establish that no other root lies inside the bracket.
    for _ in range(80):
        mid = (lo + hi) / 2
        if horner(cs, mid) > 0:
            lo = mid
        else:
            hi = mid
    from decimal import Decimal, localcontext
    with localcontext() as ctx:
        ctx.prec = 60
        val = Decimal(lo.numerator) / Decimal(lo.denominator)
        print("Root by exact-sign bisection (approx.):", val)
    print("PASS: exact rational sign change and root uniqueness in bracket; NOT a Lean proof, nor geometric optimality.")


if __name__ == "__main__":
    main()
