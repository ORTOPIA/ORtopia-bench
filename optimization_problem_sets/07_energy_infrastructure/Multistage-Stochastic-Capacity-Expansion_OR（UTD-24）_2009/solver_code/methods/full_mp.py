"""Solve the full multiple-expansion MP. A compact family uses exact path-capacity states."""
import argparse
import base64
import hashlib
import json
import math
from pathlib import Path
import runpy
import time
import numpy as np

SCHEMA = "complete-branching-multiple-expansion-MP-v1"
FIELDS = ("demand", "productive_cost", "fallback_cost", "expansion_cost")


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def validate(data):
    depth = data["stages"]
    if type(depth) is not int or depth < 1 or len(data["levels"]) != depth:
        raise ValueError("invalid horizon or stage arrays")
    budget = 0
    for t, level in enumerate(data["levels"], 1):
        if set(level) != set(FIELDS):
            raise ValueError(f"unknown or missing primitive table at stage {t}")
        for field in FIELDS:
            a = level[field]
            if len(a) != 1 << (t-1) or any(type(v) is not int or v < 0 for v in a):
                raise ValueError(f"invalid integer primitive {field} at stage {t}")
        if any(a >= b for a, b in zip(level["productive_cost"], level["fallback_cost"])):
            raise ValueError(f"productive service must be cheaper at stage {t}")
        budget += (1 << (depth-1)) * (max(level["demand"]) * max(level["fallback_cost"])
                                      + max(level["expansion_cost"]))
    if budget >= 2**62:
        raise ValueError("scaled objective exceeds the exact int64 certificate range")
    nodes = 2**depth - 1
    cols = 2*(4**depth-1)//3
    links = (depth-1)*2**depth+1
    expected = dict(grants=nodes, selectors=cols, binary_variables=nodes+cols,
                    ancestor_link_rows=links, selection_rows=nodes, structural_constraints=links+nodes)
    if data["size_counts"] != expected:
        raise ValueError("incorrect structural counts")
    return expected


def conditional_cost(demand, cheap, expensive, capacity):
    return demand*cheap + np.maximum(demand-capacity, 0)*(expensive-cheap)


def exact_policy(data):
    depth = data["stages"]
    potentials = {}
    decisions = {}
    for t in range(depth, 0, -1):
        day = data["levels"][t-1]
        d, a, b, c = (np.asarray(day[k], dtype=np.int64)[:, None] for k in FIELDS)
        inherited = np.arange(t, dtype=np.int64)[None, :]
        mass = 1 << (depth-t)
        skip = conditional_cost(d, a, b, inherited) * mass
        grant = (conditional_cost(d, a, b, inherited+1) + c) * mass
        if t < depth:
            child = potentials[t+1]
            future = child[0::2] + child[1::2]
            skip += future[:, :-1]
            grant += future[:, 1:]
        decisions[t] = grant < skip
        potentials[t] = np.minimum(skip, grant)
    prior = np.zeros(1, dtype=np.int64)
    bits = []
    for t in range(1, depth+1):
        grants = decisions[t][np.arange(prior.size), prior]
        bits.append(grants)
        if t < depth:
            prior = np.repeat(prior+grants, 2)
    result = np.concatenate(bits)
    return potentials, result


def full_native(data, seconds):
    """Materialize every grant, selector, ancestor link and convexity row."""
    import gurobipy as gp
    depth = data["stages"]
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag", 0)
        env.start()
        with gp.Model("full_general_MP", env=env) as m:
            m.Params.TimeLimit = seconds
            m.Params.Threads = 2
            m.Params.MIPGap = 0
            m.Params.MIPGapAbs = 0
            grants = {}
            groups = {}
            for t, level in enumerate(data["levels"], 1):
                width = 2**(t-1)
                for i in range(width):
                    n = width+i
                    d, a, b, c = (level[k][i] for k in FIELDS)
                    grants[n] = m.addVar(vtype=gp.GRB.BINARY, obj=c/width, name=f"x[{n}]")
                    words = groups[n] = []
                    for word in range(2**t):
                        productive = min(d, word.bit_count())
                        cost = a*productive+b*(d-productive)
                        words.append(m.addVar(vtype=gp.GRB.BINARY, obj=cost/width,
                                              name=f"w[{n},{word+1}]"))
                    m.addConstr(gp.quicksum(words) == 1, name=f"select[{n}]")
                    for offset in range(t):
                        h = n >> offset
                        m.addConstr(gp.quicksum(v for word, v in enumerate(words) if (word >> offset) & 1)
                                    <= grants[h], name=f"link[{n},{h}]")
            m.optimize()
            if m.Status != gp.GRB.OPTIMAL:
                raise RuntimeError(f"full Gurobi solve returned status {m.Status}")
            return dict(status="OPTIMAL", raw_status=m.Status, runtime_seconds=m.Runtime,
                        native_variables=m.NumVars, native_binary_variables=m.NumBinVars,
                        native_structural_constraints=m.NumConstrs, objective=m.ObjVal, bound=m.ObjBound,
                        mip_gap=m.MIPGap, grants=[round(grants[n].X) for n in grants],
                        selected_column_indices_1based=[next(i+1 for i,w in enumerate(ws) if w.X>.5)
                                                       for ws in groups.values()])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--instance", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--time-limit", type=float, default=3600)
    parser.add_argument("--validate-only", action="store_true")
    args = parser.parse_args()
    data = json.loads(args.instance.read_text(encoding="utf-8-sig"))
    if data.get("schema") != SCHEMA:
        runpy.run_path(str(Path(__file__).with_name("explicit_mp.py")), run_name="__main__")
        return
    if not math.isfinite(args.time_limit) or args.time_limit <= 0:
        raise ValueError("time limit must be finite and positive")
    start = time.perf_counter()
    counts = validate(data)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    result = dict(instance_id=data["instance_id"], instance_sha256=digest(args.instance), original_mp=counts)
    if args.validate_only:
        result["status"] = "VALIDATED"
    else:
        table, grants = exact_policy(data)
        n, den = int(table[1][0,0]), 2**(data["stages"]-1)
        cert = args.output.with_suffix(".potentials.npz")
        temp_cert = cert.with_suffix(".partial")
        with temp_cert.open("wb") as handle:
            np.savez_compressed(handle, **{f"stage_{k}": v for k,v in table.items()})
        temp_cert.replace(cert)
        size = sum(mat.size for mat in table.values())
        packed = np.packbits(grants, bitorder="little").tobytes()
        result.update(status="OPTIMAL", method="exact_original_model_dynamic_program",
                      objective_value=n/den, objective_numerator=n, objective_denominator=den, mip_gap=0,
                      dp_states=int(size), dp_actions=int(2*size), full_mp_materialized=False,
                      witness=dict(grant_bits_base64=base64.b64encode(packed).decode(), bitorder="little",
                                   order="heap nodes 1..N; first grant is low bit of byte zero",
                                   column="Use the grant word along the root-to-current path, interpreting its first bit as most significant. Its selector has source index word+1. All remaining selectors are zero.",
                                   operation="At each node produce min(demand, number of requested grants) and satisfy the residual using fallback service."),
                      certificate=dict(file=cert.name, sha256=digest(cert)))
        if counts["binary_variables"] <= 10000:
            native = full_native(data, max(.001, args.time_limit-(time.perf_counter()-start)))
            if native["objective"] != n/den or native["bound"] != n/den:
                raise ValueError("full Gurobi model disagrees with exact bound")
            result.update(full_mp_materialized=True, method="full_native_gurobi_and_exact_original_model_dynamic_program",
                          native=native)
        result["wall_seconds"] = time.perf_counter()-start
        if result["wall_seconds"] > args.time_limit:
            raise TimeoutError("time budget exceeded before producing a complete certificate")
    temp = args.output.with_suffix(".tmp")
    temp.write_text(json.dumps(result, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")
    temp.replace(args.output)


if __name__ == "__main__":
    main()
