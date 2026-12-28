"""Extract a finite table from a trusted deterministic solver, in a separate process.

This is an adapter, not a sandbox. A solver may expose online_decision(static,
t, hires, probes, public_type) returning (first, seconds), using one-based
public types. We also support countdown loops with explicit budget variables.
No unobserved entry is supplied to the policy. Only the resulting decisions
are passed back to the mathematical verifier.
"""
import ast
import contextlib
import copy
import json
import runpy
import sys
from functools import lru_cache
from pathlib import Path


class Current:
    def __init__(self, index, value):
        self.index, self.value = index, value

    def __getitem__(self, index):
        if index != self.index:
            raise ValueError("The state adapter cannot expose another observation")
        return self.value


def step_adapter(script, namespace, static):
    """Replay a single iteration, with fresh locals except for the two budgets."""
    tree = ast.parse(script.read_bytes())
    solve, = [f for f in tree.body if isinstance(f, ast.FunctionDef) and f.name == "solve"]
    arg, = solve.args.args
    name = arg.arg
    loop, = [s for s in solve.body if isinstance(s, ast.For)]
    init = solve.body[:solve.body.index(loop)]
    end, = solve.body[solve.body.index(loop)+1:]
    if not isinstance(end, ast.Return) or loop.orelse or not isinstance(loop.target, ast.Name):
        raise ValueError("Expected a single countdown loop")
    if ast.unparse(loop.iter) != f"range({name}['T'], 0, -1)":
        raise ValueError("Unsupported time convention")
    # Identify state from the input fields, not the solver's local variable names.
    budgets = {}
    for stmt in init:
        if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant):
            continue
        if not isinstance(stmt, ast.Assign) or len(stmt.targets) != 1:
            raise ValueError("Unsupported state initialization")
        target = stmt.targets[0]
        bindings = [(target, stmt.value)]
        if isinstance(target, ast.Tuple) and isinstance(stmt.value, ast.Tuple):
            bindings = list(zip(target.elts, stmt.value.elts, strict=True))
        for var, source in bindings:
            for field in ("B_h", "B_p"):
                if ast.unparse(source) == f"{name}['{field}']":
                    budgets[field] = var.id
    hire, probe = budgets["B_h"], budgets["B_p"]
    # Do not silently discard a decision history or a running reward used
    # as state. Only simple Markov loops can use this adapter.
    body = ast.Module(body=loop.body, type_ignores=[])
    nodes = list(ast.walk(body))
    updates = {n.id for n in nodes if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
    initial = {n.id for s in init for n in ast.walk(s) if isinstance(n, ast.Name)
               and isinstance(n.ctx, ast.Store)}
    loads = [n.id for n in nodes if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)]
    if (updates & initial & set(loads)) - {hire, probe}:
        raise ValueError("Additional state requires an explicit policy")
    append, = [n for n in nodes if isinstance(n, ast.Attribute) and n.attr == "append"]
    log = append.value.id
    if loads.count(log) != 1 or not any(isinstance(n, ast.Name) and n.id == log
                                      for n in ast.walk(end)):
        raise ValueError("Unsupported action history")
    code = compile(body, str(script), "exec")
    env = dict(namespace)
    signals = {}
    env[name] = dict(static, trajectory=signals)
    exec(compile(ast.Module(body=init, type_ignores=[]), str(script), "exec"), env)
    # A pure state planner may solve a costly LP. Reuse its scores for all
    # subtypes at the same time and budgets, without giving it observations.
    for var in initial:
        if callable(env.get(var)):
            env[var] = lru_cache(None)(env[var])

    def decide(t, h, b, j):
        first, seconds = None, []
        for k in range(static["m"]):
            # Empty the planner's view of the realization. Only the period
            # body sees the current observation through the restricted arrays.
            obs = dict(public_type=Current(t-1, j+1), subtype=Current(t-1, k+1))
            row = {key: (obs if val is signals else val) for key, val in env.items()}
            row[name] = dict(static, trajectory=obs)
            row.update({loop.target.id: t, hire: h, probe: b, log: []})
            exec(code, row)
            action, = row[log]
            a, s = action["first_action"], action["second_action"]
            if k and a != first:
                raise ValueError("First action depends on the unrevealed subtype")
            first = a
            if (row[hire], row[probe]) != (h-int(a == "a" or s == "a"), b-int(a == "p")):
                raise ValueError("Solver budget update differs from its decisions")
            if a != "p" and s is not None:
                raise ValueError("Unexpected second action")
            seconds.append(s)
        return first, seconds if first == "p" else None
    return decide


def extract(script, data):
    static = copy.deepcopy(data)
    static.pop("trajectory")
    static.get("derived", {}).pop("Z", None)
    module = runpy.run_path(str(script))
    if callable(module.get("online_decision")):
        def decide(t, h, b, j):
            return module["online_decision"](static, t, h, b, j+1)
    else:
        decide = step_adapter(script, module, static)

    states = {(data["B_h"], data["B_p"])}
    table = []
    for t in range(data["T"], 0, -1):
        following = set()
        for h, b in sorted(states):
            for j in range(data["n"]):
                a, seconds = decide(t, h, b, j)
                table.append([t, h, b, j+1, a, seconds])
                if a != "p":
                    following.add((h-int(a == "a"), b))
                elif seconds is not None:
                    for s in set(seconds):
                        following.add((h-int(s == "a"), b-1))
        states = {(h, b) for h, b in following if h >= 0 and b >= 0}
    return table


if __name__ == "__main__":
    with contextlib.redirect_stdout(sys.stderr):
        rows = extract(Path(sys.argv[1]), json.loads(Path(sys.argv[2]).read_bytes()))
    print(json.dumps(rows, allow_nan=False))
