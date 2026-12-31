"""Charge jumps toward equal odds to the instantaneous cost of the price."""

from testing522 import certify
from fractions import Fraction as F

PEAKS = (
    ("6.90570575", "0.54886968", "0.42356196", "0.60959303", "0.37321028"),
    ("8.52676804", "0.61332202", "0.54412994", "0.63764064", "0.52168318"),
    ("9.43231143", "0.56167106", "0.53692667", "0.56919353", "0.52962125"),
)


def sharp(p, values):
    old = certify(p, values)
    l, a, b, c, d = map(F, values)
    assert c <= 2 * d
    prior = F(old["weight"])
    C = prior * (1 - l * a / (10 * b))
    R = F(old["ratio"])
    v = F(int(old["numerator"]), int(old["denominator"])) + C * R * R * (R - 1) / 6
    return dict(
        knots=values,
        weight=str(prior),
        variation=old["variation"],
        cost=str(C),
        gaussian=old["gaussian"],
        numerator=str(v.numerator),
        denominator=str(v.denominator),
        lower=(v.numerator * 10**13 // v.denominator) / 10**13,
    )
