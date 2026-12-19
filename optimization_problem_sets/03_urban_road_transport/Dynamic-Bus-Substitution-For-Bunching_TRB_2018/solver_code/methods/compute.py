import json
from fractions import Fraction
from pathlib import Path
from hashlib import sha256


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def compute(path, data, case, output):
    import numpy as np
    import adp
    import physical
    from bus_stats import encode, content_hash, moments, TEST_PATHS
    config = physical.configuration(data)
    key = content_hash(encode(config))
    fitted = adp.fit_policy(config)
    target = output / "fitted_policy.json"
    target.write_bytes(encode(fitted) + b"\n")
    seed = 308410000 + int(key, 16) % 1000000
    noise = physical.make_noise(config, seed, TEST_PATHS)
    noise.setflags(write=False)
    run = physical.simulate(config, noise, adp.make_policy(config, fitted), trace=False)
    costs = np.asarray(run["costs"])
    actions = np.asarray(run["actions"])
    if costs.shape != (TEST_PATHS, 5) or np.min(costs) < 0 or actions.shape != (60, TEST_PATHS) or not np.isin(actions, [-1,0,1]).all():
        raise ValueError("Invalid four-hour policy outcomes")
    totals = moments(costs.sum(axis=1))
    policy = {"fit_sha256":sha(target), "action_encoding":"-1 do nothing, 0 or 1 replace that operating service using the single available standby"}
    return {"mean":totals["mean"],"ci95":totals["ci95"]}, {"policy":policy}, {target.name:sha(target)}
