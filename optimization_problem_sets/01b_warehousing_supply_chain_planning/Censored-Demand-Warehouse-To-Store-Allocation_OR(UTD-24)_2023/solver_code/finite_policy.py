"""Two-period allocation with a persistent store type and observable stockouts."""
import numpy as np


def policy(d):
    n, stock = d["stores"], d["warehouse_units"]
    labels = np.array(d["demand_labels"])
    laws = np.array([[low, *[(1-low)*w for w in weights]]
                     for low, weights in zip(d["low_mass_by_type"], d["high_weights"])])
    # No need to ship beyond both periods' maximum consumption at these costs.
    cap = int(labels.max())
    choices = np.arange(min(stock, 2*cap)+1)
    units = np.arange(min(stock, cap)+1)
    prob = np.zeros((n,len(choices),2))
    cost = np.zeros((*prob.shape,len(units)))
    for i, prior in enumerate(d["prior_probability_type1"]):
        joint = (laws.T * [1-prior,prior]) @ laws
        def penalty(x):
            return d["holding"][i]*np.maximum(0,x) + d["shortage"][i]*np.maximum(0,-x)
        for a in choices:
            left = a-labels
            terms = (penalty(left[:,None,None]) + d["shipping"][i]*(a+units)
                     + penalty(np.maximum(0,left)[:,None,None] - labels[None,:,None] + units)
                     - d["disposal"]*(a+units))
            for flag in (0,1):
                mask = (left <= 0) == flag
                mass = prob[i,a,flag] = joint[mask].sum()
                if mass:
                    cost[i,a,flag] = (joint[mask,:,None]*terms[mask]).sum(axis=(0,1))/mass
    # Price the shared stock to select an initial allocation. This relaxation
    # only guides the search. The final decisions obey every history's budget.
    firsts = {tuple(x) for x in d.get("first_delivery_menu",[])}
    lo,hi = 0, 2*max(d["shortage"])+1
    stores = np.arange(n)
    for _ in range(42):
        price = (lo+hi)/2
        obj = cost + price*units
        a = ((prob*obj.min(axis=3)).sum(axis=2)+price*choices).argmin(axis=1)
        if a.sum() <= stock:
            firsts.add(tuple(a))
        requested = a.sum() + (prob[stores,a]*obj[stores,a].argmin(axis=2)).sum()
        if requested > stock:
            lo = price
        else:
            hi = price
    flags = (np.arange(1<<n)[:,None] >> np.arange(n-1,-1,-1)) & 1
    def plan(first, emit=False):
        # For fixed first deliveries, conditional costs are convex in each
        # second delivery. Select the most valuable units across stores.
        mass = prob[stores,first,flags].prod(axis=1)
        keep = np.flatnonzero(mass)
        history = flags[keep]
        initial = cost[stores,first,history,0].sum(axis=1)
        slopes = np.diff(cost[stores,first],axis=-1)
        ranked = slopes[stores,history].reshape(len(keep),-1)
        count = stock-sum(first)
        if not emit:
            if count > 0:
                if count < ranked.shape[1]:
                    ranked.partition(count-1,axis=1)
                initial += np.minimum(ranked[:,:count],0).sum(axis=1)
            return float(mass[keep] @ initial) + d["disposal"]*stock
        order = ranked.argsort(axis=1,kind="stable")[:,:count]
        savings = np.minimum(np.take_along_axis(ranked,order,axis=1),0)
        recourse = np.zeros_like(flags)
        nonzero = savings < 0
        np.add.at(recourse, (np.broadcast_to(keep[:,None],order.shape)[nonzero],
                             order[nonzero]//(len(units)-1)), 1)
        return {"first_delivery": list(map(int,first)),
                "second_delivery_by_stockout": {format(i,"0%db"%n):x
                                               for i,x in enumerate(recourse.tolist())}}
    best = min(sorted(firsts),key=plan)
    score = plan(best)
    for _ in range(4):
        old = best
        for i in range(n):
            for shift in (-1,1):
                a = list(best)
                a[i] += shift
                if 0 <= a[i] < len(choices) and sum(a) <= stock:
                    trial = plan(tuple(a))
                    if trial < score-1e-9:
                        best, score = tuple(a),trial
        if best == old:
            break
    # Move one unit between two stores. This can improve the first allocation
    # even when changing either component alone makes total cost worse.
    origin = best
    for i in range(n):
        if not origin[i]:
            continue
        for j in range(n):
            if i == j or origin[j]+1 >= len(choices):
                continue
            a = list(origin)
            a[i] -= 1
            a[j] += 1
            trial = plan(tuple(a))
            if trial < score-1e-9:
                best, score = tuple(a), trial
    return plan(best,True)


if __name__ == "__main__":
    import hashlib
    import json
    from pathlib import Path
    import sys

    source, target = map(Path, sys.argv[1:])
    raw = source.read_bytes()
    data = json.loads(raw)
    if source.resolve() == target.resolve():
        raise ValueError("Use a separate file for the solution")
    result = {"instance_id": data["case"], "instance_sha256": hashlib.sha256(raw).hexdigest(),
              "variables": policy(data)}
    target.write_text(json.dumps(result, allow_nan=False), encoding="utf8")
