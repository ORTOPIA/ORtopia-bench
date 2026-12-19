"""Independently check the ten primary certificates and optionally rebuild them through the public CLIs."""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import NamedTemporaryFile

from pricing_support import independent

ROOT = Path(__file__).resolve().parent
TIERS = (("small",3), ("medium",4), ("large",3))


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def need(condition, message):
    if not condition:
        raise ValueError(message)


def validate(instance_path, solution_path, model_hash):
    instance, result = read(instance_path), read(solution_path)
    need(instance["instance_id"] == result["instance_id"] , "Instance ID mismatch")
    need(result["instance_sha256"] == digest(instance_path) and result["model_sha256"] == model_hash, "Input/model binding")
    need(result["status"] == "CERTIFIED_BOUNDS" and result["claim"] == "certified_bounds", "Unverified claim")
    need(result["value"] is None and result["objective_value"] is None and result["global_optimality_proved"] is False, "Unsupported exact claim")
    _, _, _, _, p, construction = independent._family(instance)
    a, b, T, x, _, _, _, _, = independent._scalars(p)
    hard = construction["hard_curve"]
    A, B = hard["A"], hard["B"]
    _, benchmark, rate_at_b = independent._curve(p, hard)
    independent._curve(p, construction["second_curve"])
    need(x.denominator == 1 and rate_at_b*T == x and A >= 2*B*b and benchmark == b*x,
         "Hard-curve revenue comparison hypotheses failed")
    low, high, _ = independent._independent_mass(int(x))
    certificate = result["certificate"]
    quoted = list(map(Fraction,certificate["modal_mass_enclosure"]))
    displayed = Fraction(result["lower_bound"])
    need(certificate["method"] == "poisson_comparison" and certificate["hard_curve"] == hard and
         Fraction(certificate["hard_benchmark"]) == benchmark, "Hard-curve certificate mismatch")
    witness = certificate["class_nonempty_witness"]
    need(witness["formula"] == "max(0,A-B*p)" and Fraction(witness["A"]) == A and Fraction(witness["B"]) == B,
         "Class witness mismatch")
    need(Fraction(witness["peak_price"]) == min(b,max(a,Fraction(A,2*B))), "Incorrect witness peak price")
    need(0 < displayed == quoted[0] <= low <= high <= quoted[1] < 1 and quoted[1]-quoted[0] < Fraction(1,10**8),
         "Poisson modal probability fails the independent rational enclosure")
    alt = certificate["algorithm_1_comparison"]
    paper = independent._paper(p,instance["scale"],float(quoted[1]))
    need(alt["included_in_primary_interval"] is False and alt["simulation_replications"] == 0 and
         alt["conditional_full_class_regret_upper"] == paper["uniform_regret_upper_transaction_convention"] and
         alt["conditional_hard_curve_regret_upper"] == paper["hard_curve_regret_upper_transaction_convention"],
         "Conditional comparison result mismatch")
    policy = result["reference_policy"]
    need(policy["rule"] == "constant_shutoff" and policy["action"] == p["shutoff_price"] and
         policy["sale_count"] == policy["expected_revenue"] == 0 and policy["worst_case_regret"] == result["upper_bound"] == 1,
         "Reference strategy or upper bound mismatch")
    fixed = certificate["conditional_low_price_policy"]
    mu = T*Fraction(str(p["minimum_peak_revenue_rate"]))/b
    k = int(x)
    floor = a*k*mu/(k+mu)
    ceiling = b*min(x,T*p["demand_rate_bound"])
    need(fixed["included_in_primary_interval"] is False and fixed["max_units_sold"] == k and
         Fraction(fixed["assured_expected_revenue"]) == floor and
         Fraction(fixed["deterministic_benchmark_ceiling"]) == ceiling and
         Fraction(fixed["minimax_regret_upper"]) == 1-floor/ceiling, "Fixed-price conditional certificate mismatch")
    return dict(instance_id=instance["instance_id"], lower_bound=result["lower_bound"], upper_bound=result["upper_bound"],
                minimax_value=None, global_optimality_proved=False, reference_policy_regret=1,
                conditional_algorithm_1_upper=alt["conditional_full_class_regret_upper"],
                conditional_low_price_upper_exact=fixed["minimax_regret_upper"],
                runtime_seconds=result["runtime_seconds"], instance_sha256=digest(instance_path), solution_sha256=digest(solution_path))
