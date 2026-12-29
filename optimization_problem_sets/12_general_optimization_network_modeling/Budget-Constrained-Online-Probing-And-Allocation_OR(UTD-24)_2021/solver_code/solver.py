"""Generate P0458 decision tables for the released two-period and joint-law cases."""
import argparse
import base64
import io
import heapq
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def medium(d):
    """Optimize the two-period independent market by backward induction."""
    n = d["n"]
    D = 1 << (2 * n - 1).bit_length()
    assert (
        d["T"] == d["B_p"] == 2
        and d["B_h"] == 1
        and d["m"] == 2
        and d["metadata"]["layout"] == "dyadic_two_outcome_probing"
    )
    vals = {}
    p = []
    for j in range(n):
        u = (j + d["metadata"]["seed"]) % n
        p.append((F(D // n + (u < D % n), D), [-2 - F(u, D), 4 + F(3 * u, D)]))
    assert sum(x for x, _ in p) == 1

    # Full Bellman maximization. The subtype is known only after spending a probe.
    @lru_cache(None)
    def V(t, h, b):
        if t == 0:
            return F(0)
        yes = V(t - 1, h - 1, b) if h else None
        no = V(t - 1, h, b)
        if b and h:
            yn, nn = V(t - 1, h - 1, b - 1), V(t - 1, h, b - 1)
        total = F(0)
        for j, (mass, w) in enumerate(p):
            opts = [(no, "r", None)]
            if h:
                opts.append((yes + sum(w) / 2, "a", None))
            if h and b:
                opts.append(
                    (
                        sum(max(nn, yn + r) for r in w) / 2,
                        "p",
                        ["a" if yn + r >= nn else "r" for r in w],
                    )
                )
            cost, first, sub = max(opts, key=lambda x: x[0])
            vals[t, h, b, j] = first, sub
            total += cost * mass
        return total

    value = V(2, 1, 2)
    return value, value, vals, 1


def small(d):
    """Branch on conflicting actions in a relaxation with public history."""
    n, m, T = d["n"], d["m"], d["T"]
    assert d["w"] == [1] * n and d["public_type_law"]["kind"] == "joint"
    masses = {}
    for seq, mass in zip(product(range(n), repeat=T), d["public_type_law"]["probabilities"]):
        for i in range(1, T + 1):
            masses[seq[:i]] = masses.get(seq[:i], 0) + F(str(mass))
    # State values are weighted by unconditional public-prefix probability.
    # A probe rule has only m+1 relevant cutoffs. In any fixed state its
    # continuation-value difference does not depend on the fresh subtype.
    order = []
    opts = []
    for j in range(n):
        q = list(map(lambda a: F(str(a)), d["q"][j]))
        r = list(map(lambda a: F(str(a)), d["r"][j]))
        perm = sorted(range(m), key=lambda k: -r[k])
        order.append(perm)
        assert min(q) > 0 and sum(q) == 1
        a = [(0, 0, F(0))]
        pr = F(0)
        val = F(0)
        for k in perm:
            pr += q[k]
            val += q[k] * r[k]
            a.append((1, pr, val))
        # Probing to reject all could encode history through the budget.
        # Keep both the always-reject and always-accept probe actions.
        a.append((1, F(0), F(0)))
        a.append((0, 1, val))
        opts.append(a)
    # If h == 0, all remaining revenue is identically zero.
    start = (T, d["B_h"], d["B_p"])

    def tree(fixed):
        choices = {}

        @lru_cache(None)
        def V(prefix, h, b):
            t = T - len(prefix)
            if not t or not h:
                return F(0)
            total = F(0)
            for j in range(n):
                nxt = prefix + (j,)
                k = t, h, b, j
                domain = fixed.get(k, range(m + 3) if b else [0, m + 2])
                best = None
                chosen = None
                for a in domain:
                    spend, pr, gain = opts[j][a]
                    val = masses[nxt] * gain
                    if pr:
                        val += pr * V(nxt, h - 1, b - spend)
                    if pr < 1:
                        val += (1 - pr) * V(nxt, h, b - spend)
                    if best is None or val > best:
                        best = val
                        chosen = a
                total += best
                choices[nxt, h, b] = chosen
            return total

        ub = V((), *start[1:])
        seen = {}

        def trace(prefix, h, b):
            if len(prefix) == T or not h:
                return
            for j in range(n):
                nxt = prefix + (j,)
                key = (T - len(prefix), h, b, j)
                a = choices[nxt, h, b]
                seen.setdefault(key, set()).add(a)
                spend, pr, _ = opts[j][a]
                if pr:
                    trace(nxt, h - 1, b - spend)
                if pr < 1:
                    trace(nxt, h, b - spend)

        trace((), *start[1:])
        return ub, seen

    def realize(acts):
        out = {}
        states = {start[1:]}
        for t in range(T, 0, -1):
            after = set()
            for h, b in states:
                for j in range(n):
                    k = t, h, b, j
                    a = acts.get(k, 0)
                    cost, pr, _ = opts[j][a]
                    if cost:
                        picks = set(order[j][:a] if a <= m else [])
                        out[k] = "p", ["a" if z in picks else "r" for z in range(m)]
                    else:
                        out[k] = ("a" if a else "r"), None
                    if pr:
                        after.add((h - 1, b - cost))
                    if pr < 1:
                        after.add((h, b - cost))
            states = after
        return out

    # Relax memory by letting the controller also see past public types.
    # Enforce common actions at every conflicting reachable state by branching.
    it = 0
    queue = []
    answer = F(-1)
    best = {}

    def explore(fixed):
        nonlocal it, answer, best
        ub, sets = tree(fixed)
        it += 1
        if ub <= answer:
            return
        inconsistent = [k for k in sets if len(sets[k]) > 1]
        trial = {k: [min(a)] for k, a in sets.items()}
        # Complete all unvisited states as rejection for a nonanticipating lower bound.
        if inconsistent:
            comp = {
                (t, h, b, j): trial.get((t, h, b, j), [0])
                for t in range(1, T + 1)
                for h in range(1, start[1] + 1)
                for b in range(start[2] + 1)
                for j in range(n)
            }
            val, _ = tree(comp)
        else:
            val = ub
        if val > answer:
            answer = val
            best = {k: a[0] for k, a in trial.items()}
        if inconsistent and ub > answer:
            state = max(inconsistent, key=lambda x: x[0])
            domain = list(fixed.get(state, range(m + 3) if state[2] else [0, m + 2]))
            cut = sorted(sets[state])
            i = domain.index(cut[len(cut) // 2])
            assert i > 0
            heapq.heappush(queue, (-ub, it, fixed, state, [domain[:i], domain[i:]]))

    explore({})
    while queue and -queue[0][0] > answer:
        _, _, fix, k, domains = heapq.heappop(queue)
        for sub in domains:
            explore({**fix, k: sub})
    return answer, max(answer, -queue[0][0]) if queue else answer, realize(best), it


def online_policy(d):
    # Optimize all reachable states before using the trajectory for replay.
    lower, upper, policy, _ = (small if d["public_type_law"]["kind"] == "joint" else medium)(d)
    if lower != upper:
        raise RuntimeError("The online policy search did not close the bounds")
    h, b = d["B_h"], d["B_p"]
    rows = []
    states = {(h, b)}
    for t in range(d["T"], 0, -1):
        after = set()
        for hh, bb in sorted(states):
            for j in range(d["n"]):
                a, sec = policy[t, hh, bb, j]
                rows.append([t, hh, bb, j + 1, a, sec])
                for u in (set(sec) if a == "p" else [a]):
                    after.add((hh - int(u == "a"), bb - int(a == "p")))
        states = after
    trajectory = d["trajectory"]
    actions = []
    for t in range(d["T"], 0, -1):
        j = trajectory["public_type"][t - 1] - 1
        first, sub = policy[t, h, b, j]
        second = sub[trajectory["subtype"][t - 1] - 1] if sub else None
        actions.append(dict(first_action=first, second_action=second))
        h -= int(first == "a" or second == "a")
        b -= int(first == "p")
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
