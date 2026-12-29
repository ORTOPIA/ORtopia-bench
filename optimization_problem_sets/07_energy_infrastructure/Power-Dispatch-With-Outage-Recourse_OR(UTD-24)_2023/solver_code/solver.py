"""Self-contained P0210 solver for the CLI and evaluate_solution.py --solver."""
import argparse
import json
from pathlib import Path

import numpy as np


def solve(d, time_limit=3600):
    """Eliminate unchanged generation and delta. Restore all responses for replay."""
    import gurobipy as gp
    upper, q, c = (np.asarray(d[key], dtype=float) for key in ('upper', 'quadratic', 'linear'))
    out = np.asarray(d['outages'], dtype=int)
    n, s, r, D = len(upper), len(out), d['responder'], d['demand']
    with gp.Model('single_bus') as model:
        model.Params.OutputFlag = 0
        model.Params.Threads = 1
        model.Params.TimeLimit = float(time_limit)
        model.Params.FeasibilityTol = 1e-9
        model.Params.OptimalityTol = 1e-9
        model.Params.BarConvTol = 1e-12
        base = model.addMVar(n, ub=upper, name='base')
        lost = model.addMVar(s, name='shortage')
        model.addConstr(base.sum() == D)
        response = base[r] + base[out] - lost
        model.addConstr(response >= 0)
        model.addConstr(response <= upper[r])
        model.setObjective((q*base) @ base + c @ base +
                           (d['shortage_quadratic']*(lost @ lost) + d['shortage_linear']*lost.sum()) / s)
        model.optimize()
        if not model.SolCount:
            raise RuntimeError(f'No incumbent, Gurobi status {model.Status}')
        x, short = base.X, lost.X
        block = dict(base=x.tolist(), delta=(x[out]-short).tolist(), shortage=short.tolist())
        result = dict(status='optimal' if model.Status == gp.GRB.OPTIMAL else 'feasible',
                      decisions=block, objective=float(model.ObjVal))
        return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input_file', nargs='?', type=Path)
    parser.add_argument('answer_file', nargs='?', type=Path)
    parser.add_argument('--instance', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--time-limit', type=float, default=3600)
    args = parser.parse_args()
    if args.instance is None and args.output is None:
        args.instance, args.output = args.input_file, args.answer_file
    elif args.input_file or args.answer_file:
        parser.error('Choose either positional paths or --instance and --output')
    if not args.instance or not args.output:
        parser.error('Both the instance and output paths are required')
    result = solve(json.loads(args.instance.read_bytes()), args.time_limit)
    args.output.write_text(json.dumps(result, allow_nan=False) + '\n', encoding='utf-8')
