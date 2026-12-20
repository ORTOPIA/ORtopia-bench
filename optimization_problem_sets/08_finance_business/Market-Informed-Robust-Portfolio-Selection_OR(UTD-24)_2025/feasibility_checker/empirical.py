"""Exact, implicit assignment certificates for the registered I012 SOCP."""
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
from fractions import Fraction as Q

HEADER_SHA = 'd0a447bc28f704f57fb3d2a08bab102e679959991932a1a23411e3b2eb44d082'


def rational(x):
    if type(x) not in (int, str) or len(str(x)) > 180:
        raise ValueError("Expected a bounded integer or a rational string")
    if isinstance(x, str) and any(c not in "-0123456789/" for c in x):
        raise ValueError("Use p/q for nonintegral quantities")
    return Q(x)


def verify(header, packet):
    if packet.get("instance_id", "I012") != "I012":
        raise ValueError("Wrong empirical case")
    d = packet["decisions"]
    if type(d) != dict or set(d) != {"alpha", "beta", "lambda1", "lambda2", "w", "theta", "z"}:
        raise ValueError("Incomplete or ambiguous implicit assignment")
    if type(d["alpha"]) != list or len(d["alpha"]) != 2 or d["z"] != "row_equality":
        raise ValueError("Use two weights and z defined by the registered equality")
    a, b = map(rational, d["alpha"])
    beta, lam, mu, w = (rational(d[x]) for x in ("beta", "lambda1", "lambda2", "w"))
    p = header["parameters"]
    eps, eta, rho = (Q(p[x]) for x in ("epsilon", "eta", "rho"))
    if min(a,b,lam,w,1-w) < 0 or a+b != 1 or a*a+b*b > (1-w)*eps*lam:
        raise ValueError("Simplex, scalar domain or first cone violated")
    if w == 0:
        return dict(passed=None, category="unsupported_input", reason="The zero-w face requires the individual observations")
    # z_i = base_i + eps*theta_i, base_i = c + eps*lam*distance_i^2.
    # For w>0 cone 2 is equivalent to w*z_i >= (y_i'alpha-beta-eta/2)^2.
    # The solution names the actual functions theta_i, z_i; no samples are fitted.
    c = eps*mu + eta**2/4 + eta*beta
    details = {}
    if d["theta"] == "soc_hinge":
        # theta_i := max(0, ((y_i'alpha-beta-eta/2)^2/w-base_i)/eps).
        # This proves the local domains and cone for all possible finite samples.
        mode = "implicit SOC hinge"
    else:
        theta = rational(d["theta"])
        if theta < 0:
            raise ValueError("Negative uniform theta")
        # The registered rational returns have signed int64 numerators and positive
        # integer denominators. Convex averaging therefore gives |y'alpha| <= 2**63.
        if header["sample_encoding"] != "<20q raw little-endian signed64;160bytes per row":
            raise ValueError("Unexpected observation schema")
        if (2**63 + abs(beta+eta/2))**2 > w*(c+eps*theta):
            return dict(passed=None, category="unsupported_input",
                        reason="Uniform certificate inconclusive without individual observations")
        mode = "uniform rational bound"
        details["objective_exact"] = str(rho*lam+eps*mu+theta)
    return dict(passed=True, category="verified", scope="I012 exact algebraic feasibility, "+mode,
                sample_count=header["sample_count"], individual_rows_read=False,
                optimality_checked=False, objective_checked=bool(details), **details)


def hinge_objective(header, decisions, directory):
    """Stream the registered <20q rows. Use only the submitted portfolio parameters."""
    from concurrent.futures import ThreadPoolExecutor
    import numpy as np

    directory = Path(directory)
    if (directory / "native").is_dir():
        directory = directory / "native"
    scale = np.longdouble(header["feature_transform"]["common_denominator"])
    weights = np.array(header["feature_transform"]["integer_multipliers"], dtype=np.longdouble)
    query = np.array(header["query"]["x0_coordinate_numerators"], dtype=np.longdouble)
    if (header["feature_transform"]["raw_columns"] != list(range(8, 14))
            or header["query"]["x0_common_denominator"] != scale):
        raise ValueError("Unexpected query encoding")

    def number(x):
        r = Q(x)
        return np.longdouble(str(r.numerator)) / np.longdouble(str(r.denominator))

    eps, eta, rho = (number(header["parameters"][k]) for k in ("epsilon", "eta", "rho"))
    a, b = map(number, decisions["alpha"])
    beta, lam, mu, w = (number(decisions[k]) for k in ("beta", "lambda1", "lambda2", "w"))
    constant = eps * mu + eta**2 / 4 + eta * beta

    def block(chunk):
        item = chunk["samples"]
        path = item["path"]
        if path != f"samples_{chunk['chunk']:06d}.bin.gz":
            raise ValueError("Unexpected sample path")
        payload = (directory / path).read_bytes()
        if hashlib.sha256(payload).hexdigest() != item["sha256"]:
            raise ValueError("The sample archive does not match this case")
        rows = np.frombuffer(gzip.decompress(payload), dtype="<i8").reshape(chunk["rows"], 20)
        distance = np.zeros(len(rows), dtype=np.longdouble)
        for j in range(6):
            distance += ((rows[:, 8+j] * weights[j] - query[j]) / scale) ** 2
        y = a * rows[:, 16] / rows[:, 17] + b * rows[:, 18] / rows[:, 19]
        excess = ((y - beta - eta/2)**2 / w - constant) / eps - lam * distance
        return np.maximum(excess, 0).sum(dtype=np.longdouble)

    if sum(c["rows"] for c in header["chunks"]) != header["sample_count"]:
        raise ValueError("Unexpected number of samples")
    with ThreadPoolExecutor(max_workers=min(12, os.cpu_count() or 1)) as pool:
        total = sum(pool.map(block, header["chunks"]), np.longdouble(0))
    objective = float(rho * lam + eps * mu + total / header["sample_count"])
    if not math.isfinite(objective):
        raise ArithmeticError("Nonfinite portfolio cost")
    return objective


def check(pid, instance, solution, scratch):
    header = json.loads(instance.read_bytes())
    try:
        packet = json.loads(solution.read_bytes())
        report = verify(header, packet)
    except (KeyError, TypeError, ValueError, ZeroDivisionError, OverflowError) as exc:
        return dict(passed=False,category="format_error",reason=str(exc))

    if report.get("passed") is not True:
        return report
    if report["objective_checked"]:
        report.update(verified_objective=report["objective_exact"], objective_verified=True)
        return report
    directory = os.environ.get("ORTOPIA_EMPIRICAL_DIR")
    if not directory:
        report["scoring_requires_private_input"] = True
        return report
    # Only the registered header can select the sample shards to read.
    if hashlib.sha256(instance.read_bytes()).hexdigest() != HEADER_SHA:
        return dict(passed=None, category="input_mismatch", reason="Expected registered I012")
    try:
        value = hinge_objective(header, packet["decisions"], directory)
    except (ValueError, OSError, ArithmeticError, ImportError, EOFError) as exc:
        return dict(passed=None, category="check_error", reason=str(exc)[:240])
    report.update(verified_objective=value, objective_verified=True, objective_checked=True,
                  individual_rows_read=True)
    return report
