"""Feasibility of a fixed offer and exact TOTE scoring with a bound oracle."""
import hashlib
import io
import json
import math
import os
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

CASES = {"small_03": ("small", "I003"), "medium_04": ("medium", "I004")}


def load_utilities(d, solution_path):
    # check_input.py copies a verified --oracle-file to the private scratch directory.
    path = solution_path.with_name("design-oracle.npz")
    if not path.is_file():
        root = os.environ.get("ORTOPIA_P0469_ORACLE_DIR")
        if not root:
            return None
        tier, case = CASES[d["instance_id"]]
        path = Path(root) / tier / case / "design-oracle.npz"
    if path.is_symlink() or path.stat().st_size > 1024 * 1024:
        raise ValueError("Invalid private archive")
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != d["oracle_sha256"]:
        raise ValueError("Oracle fingerprint differs from this instance")
    import numpy as np
    with np.load(io.BytesIO(raw), allow_pickle=False) as archive:
        v = archive["private_v"]
        if v.shape != (d["N"],) or v.dtype.kind not in "iu" or not np.all((0 <= v) & (v <= 1000)):
            raise ValueError("Invalid private utilities")
        return tuple(F(int(x), 1000) for x in v)


def assortment(d, s):
    policy = s.get("policy", s)
    if "policy" in s and policy.get("uses_public_fields") != ["revenue_thousandths", "K"]:
        raise ValueError("Only public revenues and capacity are allowed")
    if any(k in doc for doc in (s, policy) for k in ("private_v", "utility_thousandths_private")):
        raise ValueError("Utilities must never be supplied by a candidate")
    choices = policy["offers_all_periods_zero_based"]
    if not isinstance(choices, list):
        raise ValueError("Expected an assortment list")
    if any(isinstance(x, list) for x in choices):
        if len(choices) != d["T"] or not all(line == choices[0] for line in choices):
            raise ValueError("Use one fixed assortment throughout")
        choices = choices[0]
    if (len(choices) > d["K"] or any(type(j) is not int or not 0 <= j < d["N"] for j in choices)
            or len(set(choices)) != len(choices)):
        raise ValueError("Assortment capacity, index or uniqueness violation")
    return tuple(sorted(choices))


def regret(d, offer, utility):
    """For a fixed offer all periods, including outlier periods, have the same TOTE term."""
    revenues = [F(x, 1000) for x in d["revenue_thousandths"]]

    def revenue(group):
        return sum((revenues[j] * utility[j] for j in group), F(0)) / (1 + sum(utility[j] for j in group))

    best = max(revenue(group) for count in range(d["K"] + 1)
               for group in combinations(range(d["N"]), count))
    return d["T"] * (best - revenue(offer))


def check(instance_path, solution_path):
    try:
        d = json.loads(Path(instance_path).read_bytes())
        packet = json.loads(Path(solution_path).read_bytes())
        s = packet.get("decisions", packet.get("decision_variables", packet.get("solution", packet)))
        if not (d["policy_model"] == "fixed_assortment_all_periods"
                and 0 < d["K"] < d["N"] == len(d["revenue_thousandths"]) and d["T"] > 0
                and 0 <= d["epsilon_hundredths"] <= d["epsilon_upper_hundredths"] < 100):
            raise ValueError("Invalid instance")
        chosen = assortment(d, s)
    except (KeyError, TypeError, IndexError, ValueError, AttributeError, OSError) as exc:
        return dict(passed=False, feasibility_passed=False, reason=str(exc)[:180])
    try:
        utility = load_utilities(d, Path(solution_path))
    except (OSError, KeyError, ValueError) as exc:
        return dict(passed=None, feasibility_passed=True, objective_verified=False,
                    category="private_input_error", reason=str(exc)[:180])
    claims = [s[field] for field in ("objective", "objective_value", "value", "objective_exact")
              if field in s]
    if utility is None:
        return dict(passed=None if claims else True, feasibility_passed=True, objective_verified=False,
                    optimality_passed=None, optimality_checked=False, category="private_input_required",
                    reason="Feasible offer. Exact TOTE scoring requires the bound private archive.")
    value = regret(d, chosen, utility)
    try:
        valid = all(math.isclose(float(F(str(x))), float(value), rel_tol=1e-12, abs_tol=1e-12) for x in claims)
    except (ValueError, ArithmeticError, TypeError):
        valid = False
    result = dict(passed=valid, feasibility_passed=True, value=float(value), objective_exact=str(value),
                  optimality_passed=value == 0, optimality_checked=True, oracle_checked=True,
                  optimality_scope="registered_private_environment")
    if not valid:
        result.update(objective_verified=False, reason="Reported regret differs from the recomputed value")
    return result
