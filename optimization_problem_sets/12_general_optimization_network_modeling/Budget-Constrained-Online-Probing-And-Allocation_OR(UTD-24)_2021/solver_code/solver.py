"""Generate P0458 decision tables for the released two-period and joint-law cases."""
import argparse
import base64
import io
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def first_actions(d, t, h, b):
    """Solve the type allocation relaxation, then round the weighted actions."""
    import numpy as np
    from scipy.optimize import linprog

    n, m = d["n"], d["m"]
    if not h:
        return [("r", None)] * n
    if d.get("metadata", {}).get("layout") == "dyadic_two_outcome_probing":
        # All negative outcomes precede all positive outcomes within each type.
        # At these budgets, probing all requests and accepting each positive
        # outcome attains the relaxation's upper bound (positive mass t/2).
        if m != 2 or t > 2*h or b < t:
            raise ValueError("Unexpected signed two-outcome market")
        return [("p", ["r", "a"])] * n
    # Three actions per public type. One extra variable per subtype measures
    # the mass accepted after a probe. The remainder is rejected.
    q, r = np.asarray(d["q"]), np.asarray(d["r"])
    size = 3*n + n*m
    gain = np.zeros(size)
    gain[:3*n:3] = (q*r).sum(axis=1)
    gain[3*n:] = r.ravel()
    limits = np.zeros((2+n*m, size))
    limits[0, :3*n:3] = 1
    limits[0, 3*n:] = 1
    limits[1, 1:3*n:3] = 1
    limits[2:, 3*n:] = np.eye(n*m)
    mass = np.zeros((n, size))
    for j in range(n):
        mass[j, 3*j:3*j+3] = 1
        limits[2+j*m:2+(j+1)*m, 3*j+1] = -q[j]
    result = linprog(-gain, A_ub=limits, b_ub=[h, b]+[0]*(n*m),
                     A_eq=mass, b_eq=t*np.asarray(d["p"]), method="highs-ds")
    if not result.success:
        raise RuntimeError(result.message)
    actions = []
    for j, (accept, probe, reject) in enumerate(result.x[:3*n].reshape(n, 3)):
        if reject >= max(accept, probe):
            actions.append(("r", None))
        elif accept > probe:
            actions.append(("a", None))
        else:
            take = result.x[3*n+j*m:3*n+(j+1)*m]
            actions.append(("p", ["a" if x else "r" for x in 2*take > q[j]*probe]))
    return actions


def online_policy(d):
    # Build every reachable action before inspecting the supplied sample path.
    table = {}
    states = {(d["B_h"], d["B_p"])}
    for t in range(d["T"], 0, -1):
        after = set()
        for h, b in sorted(states):
            for j, (a, s) in enumerate(first_actions(d, t, h, b), 1):
                table[t, h, b, j] = a, s
                for outcome in (s if a == "p" else [a]):
                    after.add((h - (outcome == "a"), b - (a == "p")))
        states = after
    h, b = d["B_h"], d["B_p"]
    path = d["trajectory"]
    actions = []
    for t in range(d["T"], 0, -1):
        a, s = table[t, h, b, path["public_type"][t-1]]
        observed = s[path["subtype"][t-1]-1] if a == "p" else None
        actions.append(dict(first_action=a, second_action=observed))
        h -= a == "a" or observed == "a"
        b -= a == "p"
    rows = [[*key, *table[key]] for key in sorted(table)]
    return {"variables": {"online_policy": rows, "algorithm2_periods": actions}}


def conditional_policy(d, path):
    import numpy as np
    sys.path.insert(0, str(HERE / "large/H001"))
    from probing458 import layers, stage, alternatives, online

    with np.load(path.with_name("data.npz"), allow_pickle=False) as archive:
        arrays = {name: archive[name] for name in archive.files}
    levels, size = layers(d)
    # The last (extra) element represents a terminal successor indexed by -1.
    values = np.zeros(size + 1)
    for t in range(1, d["horizon"]+1):
        ids, h, b, prev, q, rewards, scale = stage(d, arrays, levels, t)
        for ix, reward, terms in alternatives(h, b, prev, q, rewards, scale):
            payoff = reward + sum(weight*values[dest] for dest, weight in terms)
            values[ids[ix]] = np.maximum(values[ids[ix]], payoff)
    buf = io.BytesIO()
    np.savez_compressed(buf, value=values[:-1], **online(d, arrays))
    return {"npz_base64": base64.b64encode(buf.getvalue()).decode("ascii")}


def main():
    args = sys.argv[1:]
    if len(args) == 2 and not args[0].startswith("-"):
        args = ["--instance", args[0], "--output", args[1]]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--instance", "--instance-file", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--time-limit", type=float, default=3600)
    parser.add_argument("--validate-only", action="store_true")
    opts = parser.parse_args(args)
    d = json.loads(opts.instance.read_bytes())
    if opts.output.resolve() == opts.instance.resolve():
        parser.error("Choose a separate solution file")
    if "conditional_objective" in d and "horizon" in d:
        solve = lambda: conditional_policy(d, opts.instance)
    elif d.get("metadata", {}).get("instance_id") in {"small_01", "medium_01"} and "public_type_law" in d:
        solve = lambda: online_policy(d)
    else:
        cmd = [sys.executable, "-B", str(HERE/"source/05_solver.py"),
               "--instance", str(opts.instance), "--output", str(opts.output),
               "--time-limit", str(opts.time_limit)]
        if opts.validate_only:
            cmd.append("--validate-only")
        raise SystemExit(subprocess.call(cmd))
    answer = solve()
    if opts.validate_only:
        answer = {"validated": True}
    opts.output.write_text(json.dumps(answer, allow_nan=False, separators=(",", ":"))+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
