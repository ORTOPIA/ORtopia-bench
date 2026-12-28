"""Check archived small and medium policy submissions against their exact input identities."""
import hashlib
import json
import math
from fractions import Fraction as F
from pathlib import Path
import sys

PID = "P0503"
ARCHIVED = ('c41624ad26f468a65e4c05242098f0da602817dc82b550fc63076e165abae259', '5a8a96293937d8277e2b59d036554dc6ae87735dd8ea5e22b0e6323baa9df470')


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def unique(pairs):
    result = dict(pairs)
    need(len(pairs)==len(result), "Duplicate JSON fields")
    return result


def invalid(value):
    raise ValueError("Invalid number " + value)


def check(pid, instance, solution, scratch):
    digest = hashlib.sha256(instance.read_bytes()).hexdigest()
    if digest not in ARCHIVED or pid != PID:
        return dict(passed=None, state="unsupported_input", reason="Expected an archived small or medium instance")
    if not __debug__:
        return dict(passed=None, state="check_error", reason="Enable Python assertions")
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"solver_code"/"methods"))
    try:
        d = json.loads(instance.read_bytes())
        row = json.loads(solution.read_bytes(), object_pairs_hook=unique, parse_constant=invalid)
        need(type(row) is dict and row.get("instance_sha256",digest)==digest and row.get("problem_id",PID)==PID,
             "Incorrect submission identity")
        if "schema_version" in row:
            need(row.get("schema_version")=="benchmark.template.v1" and "template" not in row and
                 row["instance_sha256"]==digest and row["problem_id"]==PID, "Incorrect template")
            row = row["decisions"]
        need(type(row) is dict and row.get("instance_id",d.get("id",d.get("case")))==d.get("id",d.get("case")),
             "Incorrect instance ID")
        v = row["variables"]
        need(type(v) is dict and v, "Missing decisions")
        probability, scope = evaluate(d,v)
        objective = float(probability)
        e = row.get("reference_evaluation")
        if isinstance(e,dict) and ("numerator" in e or "denominator" in e):
            if not (set(e) == {"numerator", "denominator"} and all(type(t) is int for t in e.values())
                    and e["denominator"] > 0 and F(e["numerator"],e["denominator"]) == probability):
                return dict(passed=False, feasible=True, objective_verified=False, objective_value=objective,
                            reason="Incorrect exact on-time probability", verification_scope=scope)
        if row.get("objective_value") is not None:
            if objective is None:
                return dict(passed=None, feasible=True, state="evaluation_unavailable",
                            reason="No scalar objective certificate for this input")
            if not (type(row["objective_value"]) in (int,float) and
                    math.isclose(row["objective_value"],objective,rel_tol=1e-10,abs_tol=1e-10)):
                return dict(passed=False, feasible=True, objective_verified=False, objective_value=objective,
                            reason="Objective mismatch", verification_scope=scope)
        return dict(passed=True,feasible=True,objective_value=objective,verification_scope=scope,problem_id=pid)
    except (ValueError,TypeError,KeyError,AttributeError,IndexError,ArithmeticError,AssertionError) as exc:
        return dict(passed=False,problem_id=pid,error=f"{type(exc).__name__}: {exc}")


def evaluate(d,v):
    import base64
    import zlib
    import numpy as np
    from model import dimensions, increments, forward_reach
    legs, deadline, widths = dimensions(d)
    masks = forward_reach(d)
    if set(v) == {"actions", "default_action"}:
        # Station and time coordinates are zero based. The explicit choices
        # are numbered 1 and 2, while the native bit stream uses 0 and 1.
        default = v["default_action"]
        need(type(default) is int and default in (1, 2) and type(v["actions"]) is list,
             "Expected an explicit default choice in {1, 2} and an action list")
        grids = [np.full(mask.shape, default-1, dtype=np.uint8) for mask in masks]
        seen = set()
        for idx, row in enumerate(v["actions"]):
            need(type(row) is dict and set(row) == {"k", "j", "e", "action"}
                 and all(type(t) is int for t in row.values()), f"Malformed action row {idx}")
            k, j, e, action = (row[n] for n in ("k", "j", "e", "action"))
            need(0 <= k < legs and 0 <= j < widths[k] and 0 <= e <= deadline and action in (1, 2),
                 f"Invalid leg, station, elapsed time or action at row {idx}")
            need((k,j,e) not in seen, f"Duplicate action at {(k,j,e)}")
            seen.add((k,j,e))
            grids[k][j,e] = action - 1
        v = {"policy_bits_by_layer": [
            base64.b64encode(zlib.compress(np.packbits(grid[mask], bitorder="little").tobytes())).decode("ascii")
            for grid,mask in zip(grids,masks)]}
    need(set(v)=={"policy_bits_by_layer"} and len(v["policy_bits_by_layer"])==legs,"Wrong layer count")
    times = increments(d)
    elapsed = np.arange(deadline+1)
    scale = 1
    values = np.zeros((1,deadline+11),dtype=object)
    values[0,:deadline+1] = 1
    for k in reversed(range(legs)):
        mask = masks[k]
        count = int(mask.sum())
        try:
            decoder = zlib.decompressobj()
            raw = decoder.decompress(base64.b64decode(v["policy_bits_by_layer"][k],validate=True), (count+7)//8+1)
        except zlib.error as exc:
            raise ValueError("Invalid compressed layer") from exc
        need(decoder.eof and not decoder.unused_data and len(raw)==(count+7)//8, "Invalid layer dimensions")
        bits = np.unpackbits(np.frombuffer(raw,dtype=np.uint8),bitorder="little")
        need(not np.any(bits[count:]), "Nonzero padding")
        layer = d["stations"][k]
        selected = np.zeros(mask.shape,dtype=np.uint8)
        selected[mask] = bits[:count]
        result = np.zeros((len(layer),deadline+11),dtype=object)
        for option, ds in enumerate(times):
            nxt = np.array([lines[option]["next"] for lines in layer])
            numer = np.array([lines[option]["probability_numerators"] for lines in layer])
            for i,dt in enumerate(ds):
                result[:,:deadline+1] += (selected==option)*numer[:,i,None]*values[nxt,dt:dt+deadline+1]
        scale *= d["probability_denominator"]
        result[:,np.nonzero(elapsed+7*(legs-k)<=deadline)[0]] = scale
        result[:,np.nonzero(elapsed+2*(legs-k)>deadline)[0]] = 0
        values = result
    return F(int(values[0,0]),scale), "Reachable boarding choices and exact on-time probability"
