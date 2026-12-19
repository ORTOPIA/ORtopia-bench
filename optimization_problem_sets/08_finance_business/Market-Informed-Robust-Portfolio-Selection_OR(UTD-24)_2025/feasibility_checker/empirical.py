"""Exact, implicit assignment certificates for the registered I012 SOCP."""
import json
from fractions import Fraction as Q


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


def check(pid, instance, solution, scratch):
    header = json.loads(instance.read_bytes())
    try:
        return verify(header, json.loads(solution.read_bytes()))
    except (KeyError, TypeError, ValueError, ZeroDivisionError, OverflowError) as exc:
        return dict(passed=False,category="format_error",reason=str(exc))
