"""Feedback prices under a prior on three product catalogs."""
import numpy as np
from scipy.special import expit


def policy(d):
    n = d["products"]
    rng = np.random.default_rng(d["seed"])
    for _ in range(1000):
        base = rng.permutation(n)%3
        sign = rng.choice([-1,1],size=n)
        groups = np.stack([base,(base+sign)%3,(base-sign)%3])
        partitions = [frozenset(tuple(np.flatnonzero(row==j)) for j in range(3)) for row in groups]
        if all(len(set(row))==3 for row in groups) and len(set(partitions))==3:
            break
    else:
        raise ValueError("Catalog reconstruction failed")
    x = rng.uniform(-1,1,(2,n))
    q = rng.uniform(.75,1.25,n)
    q /= q.sum()
    prior = np.asarray(d["latent_prior"])[:,None]
    lo,hi = d["price_interval"]
    a,b,c = np.asarray(d["cluster_parameters"])[groups].transpose(2,0,1)
    def fit(intercept, weights, correction=0):
        # Marginal revenue of a mixture of logits, with a continuation term.
        # This is a feasible policy search, not a global optimality certificate.
        slope = c[:,None,:] if weights.ndim == 3 else c
        if weights.ndim == 3:
            intercept = intercept[:,None,:]
        left, right = lo,hi
        for _ in range(30):
            p = (left+right)*0.5
            prob = expit(intercept + slope*p)
            derivative = (weights*prob*(1+slope*(p+correction)*(1-prob))).sum(axis=0)
            left,right = np.where(derivative>0,p,left),np.where(derivative>0,right,p)
        return (left+right)*.5
    initial = a+b*x[0]
    terminal = a+b*x[1]
    first = fit(initial,prior)
    prices = np.empty((n,2,n))
    for _ in range(8):
        # A second decision can use the first item and bit, never the catalog.
        prob = expit(initial+c*first)
        continuation = []
        for bit,likelihood in enumerate((1-prob,prob)):
            prices[:,bit] = fit(terminal,(prior*likelihood)[:,:,None])
            continuation.append((prices[:,bit]*expit(terminal[:,None,:]+c[:,None,:]*prices[:,bit])) @ q)
        update = fit(initial,prior,continuation[1]-continuation[0])
        if np.max(np.abs(first-update)) < 1e-8:
            break
        first = update
    return {"first_prices":first.tolist(),"second_prices":prices.tolist()}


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
