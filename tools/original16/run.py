"""Solve the 16 paper-domain problems using the published input bytes.

From the repository root with Python 3.12 and requirements.txt installed, run
    python -B tools/original16/run.py --verify
    python -B tools/original16/run.py --ids P0532 --out results
Add --tiers small medium or omit both filters to include all cases. For the
P0530 medium and large spline search use --fit with Gurobi 13.0.0. The default
rechecks the supplied rational spline witnesses with Arb. Other problems
recompute their policies and endpoints. Large cases may take considerable
time and disk space. Use a new output directory. To reproduce the reference
environment use 10 Numba threads and a single BLAS thread.

The index distinguishes exact minima, equilibria, interval certificates,
numerical comparisons, confidence bounds and open intervals. The P0514 large
row combines the analytic and sampling lower endpoints. Its extra columns
give the standalone sampling result. P0522 transaction timing and P0527
unobserved service times are separate assumptions. Training estimates never
replace the main intervals. Comparisons of statistical or floating-point
bounds require the stated assumptions. Generated samples, coefficients and
the P0540 large proof are saved only in the requested output directory.
"""

import argparse
import csv
import os

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

os.environ.setdefault("OMP_NUM_THREADS", "1")

os.environ.setdefault("NUMBA_NUM_THREADS", "10")

from common import HERE, ROOT, TIERS, blob, sha, json, Path, folder


def write_new(path, data):
    with path.open("xb") as stream:
        stream.write(data)


def price(d, i):
    from contact522 import train
    from coupled522 import cover
    from posterior522 import sharp, PEAKS

    p = d["parameters"]
    points = ([9.5, 8.1, 5.7], [9.5, 8.1, 5.7], [9.4, 7.8, 5.65])[i]
    n = ([39, 26, 16], [143, 100, 62], [591, 449, 305])[i]
    bins = [(8, 7, 6), (9, 8, 7), (10, 9, 7)][i]
    rule = train(p, points, n, bins=bins, seed=11323 + int(i == 2), many=31000)
    U, count = cover(p, rule, [0.0941, 0.0673, 0.053][i], 4000000 if i == 2 else 4300000)
    proof = sharp(p, PEAKS[i])
    L = proof["lower"]
    return dict(
        method="adaptive prices and coupled cover",
        score=[L, 1.0],
        policy=dict(rule="constant_shutoff", action=p["shutoff_price"]),
        dual=proof,
        transaction=dict(
            score=[L, U],
            policy=rule,
            boxes=count,
            convention="last sale at outstanding price, then shut off",
        ),
        literal=dict(
            score=[1, 1],
            policy="always shut off",
            witness="lambda(p) = x * max(0, 2 - p/10)",
            assumptions="Predictable path functional, right continuous, uncompensated excess demand forbidden",
        ),
    )


def solve(k, i, d, raw, dist, reference, out, fit):
    if k in (474, 496, 532, 533):
        import analytic

        return getattr(analytic, "solve" + str(k))(d, i)
    if k == 514:
        from martingale514 import run

        a = run(d, i, out)
        if i == 2:
            from warehouse514 import unweighted

            a["sampling_score"] = list(a["score"])
            a["score"][0] = max(a["score"][0], unweighted(d)["score"][0])
        return a
    if k == 522:
        return price(d, i)
    if k == 526:
        from dispatch import solve526

        return solve526(d, i)
    if k == 527:
        from route import solve527

        return solve527(d, i, out)
    if k == 528:
        from spatial import solve528

        return solve528(d, i)
    if k == 529:
        from loop_bound import solve529

        return solve529(d, i)
    if k == 530:
        if i == 0:
            from hjb import solve530

            return solve530(d, i)
        from check530 import report

        if fit:
            from spline530 import generate

            proof = blob(generate(d, i))
        else:
            proof = reference.with_name("proof.json").read_bytes()
        result = report(raw, proof)
        write_new(out / "proof.json", proof)
        return result
    if k == 531:
        if i == 1:
            from delay531 import delayed

            return delayed(d)
        from strengthen import inventory

        return inventory(d, i)
    if k == 534:
        from audit534 import solve as put

        return put(json.loads(raw), out, "fit")
    if k == 540 and i == 2:
        from preserve import solve540

        write_new(out / "data.npz", dist.read_bytes())
        return solve540(d, out)
    if k in (538, 540):
        import belief

        return getattr(belief, "solve" + str(k))(d, i)
    if k == 541:
        from history import solve541

        return solve541(d, i)
    raise ValueError(k)


def verify(r, k, i, d, raw, reference):
    answer = reference.read_bytes()
    assert sha(answer) == r["solution_sha256"]
    a = json.loads(answer)
    assert a["instance_sha256"] == sha(raw)
    assert (a["problem"], a["tier"]) == (r["problem"], r["tier"])
    if k == 496:
        assert a["score"] == float(r["max_unilateral_gain"]) == 0 and r["status"] == "equilibrium"
        return
    lo, hi = float(r["lower"]), float(r["upper"])
    s = a["score"]
    if k == 532:
        from distortion532 import validate

        validate(d, i, a)
        assert lo == s == hi
    elif k == 514 and i == 2:
        from warehouse514 import unweighted

        assert abs(lo - max(s[0], unweighted(d)["score"][0])) < 1.0e-7 and hi == s[1]
    else:
        assert [lo, hi] == s
    if k == 530 and i:
        from check530 import report

        assert blob(report(raw, reference.with_name("proof.json").read_bytes())) == answer
    if r["extra"]:
        pair = (
            a["transaction"]["score"]
            if k == 522
            else a["hidden_duration"]["score"] if k == 527 else s
        )
        assert pair == [float(r["extra_lower"]), float(r["extra_upper"])]
    assert lo <= hi


def main():
    with (HERE / "transport_index.csv").open(encoding="utf-8") as f:
        rows = list(csv.DictReader(f))
    ids = sorted({r["problem"] for r in rows})
    assert (
        len(ids) == 16
        and len(rows) == 48
        and {(r["problem"], r["tier"]) for r in rows} == {(p, t) for p in ids for t in TIERS}
    )
    p = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    p.add_argument("--ids", choices=ids, nargs="+", default=ids)
    p.add_argument("--tiers", choices=TIERS, nargs="+", default=TIERS)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--verify",
        action="store_true",
        help="Check bindings, reported values and available transport and spline certificates.",
    )
    mode.add_argument("--out", type=Path)
    p.add_argument("--fit", action="store_true", help="Fit new P0530 witnesses with Gurobi.")
    args = p.parse_args()
    for r in rows:
        pid, tier = r["problem"], r["tier"]
        if pid not in args.ids or tier not in args.tiers:
            continue
        k, i = int(pid[1:]), TIERS.index(tier)
        raw = (ROOT / r["instance"]).read_bytes()
        assert sha(raw) == r["input_sha256"], (pid, tier)
        dist = ROOT / r["data"] if r["data"] else None
        if dist:
            assert sha(dist.read_bytes()) == r["data_sha256"]
        case = json.loads(raw)
        d = case
        if "model_sha256" in case:
            assert case["model_sha256"] == sha((folder(k) / "mathematical_model.tex").read_bytes())
            assert case["problem"] == pid and case["tier"] == tier
            d = case["parameters"]
        ref = ROOT / r["solution"]
        if args.verify:
            verify(r, k, i, d, raw, ref)
            print(pid, tier, "checked", r["status"], flush=True)
            continue
        out = args.out / pid / tier
        out.mkdir(parents=True, exist_ok=False)
        ans = solve(k, i, d, raw, dist, ref, out, args.fit)
        ans.update(problem=pid, tier=tier, instance_sha256=sha(raw))
        write_new(out / "solution.json", blob(ans))
        print(pid, tier, ans["score"], flush=True)


if __name__ == "__main__":
    main()
