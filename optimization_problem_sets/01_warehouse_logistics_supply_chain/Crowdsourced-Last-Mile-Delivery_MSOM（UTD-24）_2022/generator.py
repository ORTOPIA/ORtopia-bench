#!/usr/bin/env python3
"""P0004: generate instances, solve them, and check feasibility.

All generation, optimization and validation functions are defined in this file.
Run ``python generator.py --help`` for scale, seed and output options.
Instance construction data and reference results are embedded below.
Install the third-party libraries imported by the model and configure Gurobi.
"""
from __future__ import annotations

import builtins as _builtins
import copy as _copy
import importlib.machinery as _machinery
import importlib.util as _import_util
from pathlib import Path as _Path
import subprocess as _subprocess
import sys as _sys
import types as _types

_SCRIPT = _Path(__file__).resolve()
_ROOT = _SCRIPT.parent
_PROBLEM_ID = 'P0004'
_SOURCE_MANIFEST = {'id': 'P0004', 'solver': 'solver_code/solver.py'}
_MODULES = {}


# Embedded instance and reference-solution data are decoded on demand in memory.
def embedded_data_keys():
    """Return the available instance and reference-result keys."""
    return tuple(_EMBEDDED_DATA)


def embedded_data_bytes(key):
    """Read the original bytes of one embedded data record."""
    import base64
    import zlib
    key = str(key).replace('\\', '/')
    if key not in _EMBEDDED_DATA:
        raise KeyError(f'Unknown embedded data key: {key}')
    return zlib.decompress(base64.b85decode(_EMBEDDED_DATA[key]))


def embedded_data_json(key):
    """Return a fresh JSON object for instance construction or reference checks."""
    import gzip
    import json
    raw = embedded_data_bytes(key)
    if str(key).endswith('.gz'):
        raw = gzip.decompress(raw)
    return json.loads(raw.decode('utf-8-sig'))


def _template_files(directory, pattern='*.json'):
    from fnmatch import fnmatchcase
    prefix = str(directory).strip('/') + '/'
    return sorted(key for key in _EMBEDDED_DATA
                  if key.startswith(prefix) and '/' not in key[len(prefix):]
                  and fnmatchcase(key[len(prefix):], pattern))




def _source_manifest():
    return _copy.deepcopy(_SOURCE_MANIFEST)


def _component_key(path):
    """Resolve an in-file component by its logical source name."""
    path = _Path(path)
    try:
        key = path.resolve().relative_to(_ROOT).as_posix()
    except ValueError:
        key = path.as_posix()
    if key in _COMPONENTS:
        return key
    candidates = [key for key in _COMPONENTS if _Path(key).name == path.name]
    if len(candidates) == 1:
        return candidates[0]
    raise ImportError(f'Unknown in-file component: {path}')


def _local_import(name, globals=None, locals=None, fromlist=(), level=0):
    """Resolve project functions here; use installed packages for external imports."""
    current = (globals or {}).get('_component_key_value', 'generator.py')
    filename = name.replace('.', '/') + '.py'
    candidates = [str(_Path(current).parent / filename).replace('\\', '/'),
                  'solver_code/' + filename, 'solver_code/generator_support/' + filename,
                  '_shared/' + filename]
    for key in candidates:
        if key in _COMPONENTS:
            if key not in _MODULES:
                _load_component(key, name)
            module = _MODULES[key]
            _sys.modules[name] = module
            return module
    return _builtins.__import__(name, globals, locals, fromlist, level)


def _initialize_component(module, key):
    """Initialize the ordinary Python definitions below in a separate namespace."""
    module.__file__ = str(_SCRIPT if key == 'generator.py' else _ROOT / key)
    module.__dict__.update(
        _component_key_value=key, _inline_spec=_inline_spec,
        _source_manifest=_source_manifest, _ROOT=_ROOT, _SCRIPT=_SCRIPT,
        _PROBLEM_ID=_PROBLEM_ID, _inline_subprocess_run=_inline_subprocess_run,
        _inline_subprocess_popen=_inline_subprocess_popen,
        _template_json=embedded_data_json, _template_files=_template_files)
    module.__dict__['__builtins__'] = dict(vars(_builtins), __import__=_local_import)
    _MODULES[key] = module
    _sys.modules[module.__name__] = module
    body = _COMPONENTS[key]
    _types.FunctionType(body.__code__, module.__dict__)()
    return module


class _InlineLoader:
    def __init__(self, key):
        self.key = key

    def create_module(self, spec):
        return None

    def exec_module(self, module):
        _initialize_component(module, self.key)


def _inline_spec(name, path, *args, **kwargs):
    return _machinery.ModuleSpec(name, _InlineLoader(_component_key(path)), origin=str(_SCRIPT))


def _load_component(key, name=None):
    name = name or '_inline_' + key.replace('/', '_').replace('.', '_')
    spec = _inline_spec(name, _ROOT / key)
    module = _import_util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _same_file_command(command):
    """Run solver workers through this same file, preserving process time limits."""
    if isinstance(command, (list, tuple)):
        command = list(command)
        for i, value in enumerate(command[1:], 1):
            if str(value).endswith('.py'):
                key = _component_key(value)
                return command[:i] + [str(_SCRIPT), '--_component', key] + command[i+1:]
    return command


def _inline_subprocess_run(command, *args, **kwargs):
    return _subprocess.run(_same_file_command(command), *args, **kwargs)


def _inline_subprocess_popen(command, *args, **kwargs):
    return _subprocess.Popen(_same_file_command(command), *args, **kwargs)


# ========================================================================
# generator.py: complete in-file implementation
# ========================================================================
def _define_generator():
    global HERE, Path, SCALES, __doc__, argparse, generate, hashlib, importlib, json, load_model
    global main, math, problem_id, problem_root, random, solver_path, sys, write_json
    from pathlib import Path
    import sys
    pass
    from source_paths import problem_root, problem_id, solver_path
    __doc__ = """Generate, optimize and verify the P0004 robust crowdsourcing model.

    Examples:
      python generator.py --suite
      python generator.py --scale large --drivers 20 --rounds 6 --batch-size 8 --seed 19 --out custom
    """
    import argparse
    import hashlib
    import importlib.util
    import json
    import math
    from pathlib import Path
    import random
    import sys

    HERE = Path(__file__).resolve().parent
    SCALES = {"small": (3, 2, 3), "medium": (8, 4, 5), "large": (18, 7, 8)}

    def load_model(source):
        manifest = _source_manifest()
        solver_file = source / manifest["solver"]
        sys.dont_write_bytecode = True
        pass
        spec = _inline_spec("crowdsourcing_model", solver_file)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        return module

    def generate(model, seed, drivers, rounds, batch_size):
        if min(drivers, rounds, batch_size) < 2:
            raise ValueError("This nondegenerate benchmark requires at least two drivers, rounds and orders per batch.")
        rng = random.Random(seed)
        m = drivers * rounds
        orders = m * batch_size
        for attempt in range(50):
            # Primitive inputs, before setting any service deadline or utilization margin.
            data = {
                "q": batch_size, "N": drivers, "tau_m": rounds, "m": m,
                "beta": rng.uniform(.35, .65), "gamma_a": rng.uniform(.15, .45),
                "gamma_s": rng.uniform(.2, .48), "gamma_k": rng.uniform(.18, .38),
                "sigma_k": rng.uniform(.08, .13), "c_T": rng.uniform(2.2, 4.7),
                "v_j": [rng.uniform(1.5, 2.6) for _ in range(m)],
                "mu_i_s": [rng.uniform(.17, .26) for _ in range(orders)],
                "mu_k_top_N": sorted(rng.uniform(.4, .72) for _ in range(drivers)),
                "j_i": {str(h): [] for h in range(1, drivers + 1)},
                "a_j": {str(j): (j - 1) // drivers for j in range(drivers + 1, m + 1)},
            }
            data["sigma_i_s"] = [rng.uniform(.07, .16) * s for s in data["mu_i_s"]]
            for r in range(rounds):
                batches = list(range(r * drivers + 1, (r + 1) * drivers + 1))
                rng.shuffle(batches)
                for h, j in enumerate(batches, 1):
                    data["j_i"][str(h)].append(j)
            # Select the witness share, then choose arrival rates in an operationally
            # relevant utilization band. Positive opportunity costs guarantee w > 0.
            share = rng.uniform(.61, .79)
            upper_share = share + rng.uniform(.015, .045)
            lower_share = share - rng.uniform(.015, .045)
            work = sum(data["mu_i_s"]) + sum(data["beta"] * math.sqrt(batch_size + 1) / v for v in data["v_j"])
            average_arrival = work * upper_share / (drivers * orders * rng.uniform(.74, .86))
            data["mu_i_a"] = [average_arrival * rng.uniform(.94, 1.06) for _ in range(orders)]
            data["sigma_i_a"] = [rng.uniform(.06, .18) * a for a in data["mu_i_a"]]
            # Temporary placeholders are only used to extract alpha/epsilon-independent
            # model coefficients; they are never written to an instance.
            C, R, K, _, _, ct, rows = model._coefficients(dict(data, alpha=1., epsilon=.1))
            wage = K / (R * share) * rng.uniform(1.025, 1.075)
            data["epsilon"] = 1 - R * upper_share
            data["alpha"] = max(a / lower_share + b for _, a, b in rows)
            witness = {"P": share, "w": wage, "objective_value": C * share * wage + (1 - share) * ct}
            check = model.check_solution(data, witness)
            if not check["passed"]:
                continue
            solution = model.solve(data)
            if solution["status"] != "Optimal":
                continue
            lo, hi = solution["feasible_P_interval"]
            if not (abs(lo - lower_share) < 1e-7 and abs(hi - upper_share) < 1e-7):
                continue
            # For each principal family, exhibit a point satisfying the other two
            # families, but excluded by this one. This is stronger than slack alone.
            probes = {}
            for kind, test_share, pay_factor in (
                ("deadline", lo - .01, 1.02),
                ("utilization", hi + .01, 1.02),
                ("driver_participation", share, .95),
            ):
                test_wage = pay_factor * K / (R * test_share)
                service = max(a / test_share + b - data["alpha"] for _, a, b in rows)
                violations = {
                    "deadline": max(0., service),
                    "utilization": max(0., R * test_share + data["epsilon"] - 1),
                    "driver_participation": max(0., K - R * test_share * test_wage),
                }
                probes[kind] = {"P": test_share, "w": test_wage, "violations": violations}
            if not all(probe["violations"][family] > 1e-7 and
                       all(value <= 1e-7 for other, value in probe["violations"].items() if other != family)
                       for family, probe in probes.items()):
                continue
            audit = {"seed": seed, "generation_attempt": attempt + 1, "orders": orders,
                     "service_rows": len(rows), "witness": witness, "witness_check": check,
                     "certified_share_interval": [lo, hi], "exclusion_probes": probes,
                     "active_deadline_at_lower_share": max(rows, key=lambda row: row[1] / lo + row[2])[0]}
            return data, solution, audit
        raise ValueError("Unable to certify all three constraint families for the requested dimensions and seed.")

    def write_json(path, value):
        contents = (json.dumps(value, ensure_ascii=False, allow_nan=False, indent=2) + "\n").encode("utf-8")
        path.write_bytes(contents)
        return hashlib.sha256(contents).hexdigest()

    def main():
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("--suite", action="store_true")
        parser.add_argument("--scale", choices=SCALES, default="small")
        parser.add_argument("--drivers", type=int)
        parser.add_argument("--rounds", type=int)
        parser.add_argument("--batch-size", type=int)
        parser.add_argument("--seed", type=int, default=40401)
        parser.add_argument("--source", type=Path, default=problem_root("P0004"))
        parser.add_argument("--out", type=Path)
        args = parser.parse_args()
        if args.suite and any(v is not None for v in (args.drivers, args.rounds, args.batch_size)):
            parser.error("Use dimension overrides for a single case; --suite uses its three scale presets.")
        model = load_model(args.source)
        scales = ["small"] * 3 + ["medium"] * 4 + ["large"] * 3 if args.suite else [args.scale]
        out = args.out or (HERE / "data_instances/generated" if args.suite else HERE / "generated")
        for index, scale in enumerate(scales, 1):
            d, r, q = SCALES[scale]
            dims = [default if override is None else override for default, override in
                    zip((d, r, q), (args.drivers, args.rounds, args.batch_size))]
            seed = args.seed + index - 1
            data, solution, audit = generate(model, seed, *dims)
            target = out / f"I{index:03d}" if args.suite else out
            target.mkdir(parents=True, exist_ok=True)
            digest = write_json(target / "instance.json", data)
            solution["input_sha256"] = digest
            manifest = _source_manifest()
            audit.update(scale=scale, input_sha256=digest, problem_id="P0004", solver_path=manifest["solver"],
                         generator_sha256=hashlib.sha256(_SCRIPT.read_bytes()).hexdigest())
            write_json(target / "solution.json", solution)
            write_json(target / "audit.json", audit)
            print(target, scale, audit["orders"], solution["status"])

    if __name__ == "__main__":
        main()


# ========================================================================
# _shared/source_paths.py: complete in-file implementation
# ========================================================================
def _define__shared_source_paths():
    global Path, ROOT, problem_id, problem_root, solver_path
    from pathlib import Path
    ROOT = _ROOT / "_shared"
    def problem_root(problem):
        return _ROOT
    def problem_id(folder):
        return _PROBLEM_ID
    def solver_path(problem):
        return _ROOT / _source_manifest()["solver"]


# ========================================================================
# solver_code/solver.py: complete in-file implementation
# ========================================================================
def _define_solver_code_solver():
    global _coefficients, check_solution, cli, math, number, solve

    import math
    from solver_support import cli, number

    def _coefficients(data):
        q,m,N,tau = [number(data[k],k,1,integer=True) for k in ("q","m","N","tau_m")]
        if m != N*tau: raise ValueError("m must equal N*tau_m")
        alpha = number(data["alpha"],"alpha",0,strict=True)
        eps = number(data["epsilon"],"epsilon",0,strict=True)
        if eps >= 1: raise ValueError("epsilon must be smaller than 1")
        ct,beta,gk,ga,gs,sk = [number(data[k],k,0) for k in ("c_T","beta","gamma_k","gamma_a","gamma_s","sigma_k")]
        def values(key,size,positive=False):
            a = data[key]
            if len(a)!=size: raise ValueError(f"{key} must contain {size} values")
            return [number(v,key,0,strict=positive) for v in a]
        speed=values("v_j",m,True)
        ma=values("mu_i_a",m*q,True); sa=values("sigma_i_a",m*q)
        ms=values("mu_i_s",m*q); ss=values("sigma_i_s",m*q)
        means=values("mu_k_top_N",N)
        groups=[]
        for j in range(1,N+1):
            group=[number(v,"j_i",1,integer=True) for v in data["j_i"][str(j)]]
            if len(group)!=tau or len(set(group))!=tau or sorted((v-1)//N for v in group)!=list(range(tau)):
                raise ValueError("Each driver must have one batch in every round")
            if any(v>m for v in group):raise ValueError("Batch index out of range")
            groups.append(group)
        if sorted(v for group in groups for v in group)!=list(range(1,m+1)):
            raise ValueError("Driver groups must partition all batches")
        for j in range(N+1,m+1):
            if number(data["a_j"][str(j)],"a_j",0,integer=True)!=(j-1)//N:
                raise ValueError("a_j must be floor((j-1)/N)")
        travel=[beta*math.sqrt(q+1)/v for v in speed]
        C=(sum(travel)+sum(sum(ms[r] for j in g for r in range((j-1)*q,j*q))+
            gs*math.sqrt(sum(ss[r]**2 for j in g for r in range((j-1)*q,j*q))) for g in groups))/(m*q)
        R=(sum(ms)+sum(travel))/(N*sum(ma))
        K=(sum(means)+gk*math.sqrt(N)*sk)/N
        # Every service restriction is A/P+B <= alpha; P>0 permits exact multiplication.
        rows=[]
        for j in range(1,m+1):
            ix=range((j-1)*q+1,j*q); sx=range((j-1)*q,j*q)
            A=sum(ma[r] for r in ix)+ga*math.sqrt(sum(sa[r]**2 for r in ix))
            B=sum(ms[r] for r in sx)+gs*math.sqrt(sum(ss[r]**2 for r in sx))+travel[j-1]
            rows.append((f"G_{j}",A,B))
        for j in range(N+1,m+1):
            for i in range(1,(j-1)//N+1):
                ix=range((j-i*N)*q,(j-1)*q+1)
                sx=[r for ell in range(i+1) for r in range((j-ell*N-1)*q,(j-ell*N)*q)]
                A=-sum(ma[r] for r in ix)+ga*math.sqrt(sum(sa[r]**2 for r in ix))
                B=sum(ms[r] for r in sx)+gs*math.sqrt(sum(ss[r]**2 for r in sx))+sum(travel[j-ell*N-1] for ell in range(i+1))
                rows.append((f"F_{j}_{i}",A,B))
        return C,R,K,alpha,eps,ct,rows

    def check_solution(data, candidate, tolerance=1e-7):
        """Direct substitution in (14b)-(14f), including the strict domains."""
        try:
            C,R,K,alpha,eps,ct,rows=_coefficients(data)
            P=number(candidate['P'],'candidate.P',0,strict=True)
            w=number(candidate['w'],'candidate.w',0,strict=True)
            residuals={name:max(0.0,A/P+B-alpha) for name,A,B in rows}
            residuals.update({'14d':max(0.0,R*P-(1-eps)),
                             '14e':max(0.0,K-R*P*w),'14f_P_upper':max(0.0,P-1)})
            objective=C*P*w+(1-P)*ct
            error=abs(number(candidate['objective_value'],'objective')-objective)
            maximum=max(residuals.values(),default=0.0)
            return {'passed':maximum<=tolerance and error<=tolerance,
                    'complete_for_tex_model':True,'checked_service_rows':len(rows),
                    'residuals':residuals,'max_violation':maximum,'objective_error':error,
                    'strict_P_and_w_positive':True,'tolerance':tolerance}
        except (KeyError,ValueError,TypeError,OverflowError,ZeroDivisionError) as exc:
            return {'passed':False,'complete_for_tex_model':False,'reason':str(exc)}

    def solve(data):
        C,R,K,alpha,eps,ct,rows=_coefficients(data)
        lo,hi=0.0,1.0
        if R>0: hi=min(hi,(1-eps)/R)
        if R==0 and K>0:
            return {"status":"Infeasible","objective_value":None,"reason":"positive participation threshold with R=0"}
        for name,A,B in rows:
            rhs=alpha-B
            if rhs>0: lo=max(lo,A/rhs)
            elif rhs<0: hi=min(hi,A/rhs)
            elif A>0:
                return {"status":"Infeasible","objective_value":None,"reason":name}
        if hi<=0 or lo>hi+1e-12:
            return {"status":"Infeasible","objective_value":None,"feasible_P_interval":[lo,hi]}
        P=hi
        if K==0 and C>0:
            # The selected mathematical model requires strictly positive w.
            return {"status":"InfimumNotAttained","objective_value":None,
                    "infimum_value":(1-P)*ct,"P":P,"w_limit":0,
                    "reason":"K_N=0 and C>0: w approaches zero but w=0 is excluded"}
        w=K/(R*P) if K>0 else 1.0
        objective=C*P*w+(1-P)*ct
        violations={name:max(0,A/P+B-alpha) for name,A,B in rows}
        violations["utilization"]=max(0,R*P-(1-eps))
        violations["participation"]=max(0,K-R*P*w)
        maximum=max(violations.values(),default=0)
        result={"status":"Optimal","objective_value":objective,"P":P,"w":w,
                "coefficients":{"C":C,"R":R,"K_N":K},"feasible_P_interval":[max(0,lo),hi],
                "method":"exact elimination of w and intersection of affine inequalities in P",
                "verification":{"max_constraint_violation":maximum,"passed":maximum<=1e-7,
                    "proof":"At fixed P, minimal CPw equals C*K_N/R; the remaining objective (1-P)*c_T is nonincreasing in P."}}

        result['validation']=check_solution(data,result)
        if not result['validation']['passed']:raise ValueError('Full model feasibility check failed')
        return result

    if __name__ == "__main__":
        cli(solve)


# ========================================================================
# solver_code/solver_support.py: complete in-file implementation
# ========================================================================
def _define_solver_code_solver_support():
    global CHECKS, Path, checked_optimize, cli, json, math, number, sys, unique

    import json
    import math
    import sys
    from pathlib import Path

    CHECKS = []

    def number(value, label, minimum=None, strict=False, integer=False):
        if isinstance(value, bool):
            raise ValueError(f"{label} must be numeric, not boolean")
        x = float(value)
        if not math.isfinite(x):
            raise ValueError(f"{label} must be finite")
        if minimum is not None and (x <= minimum if strict else x < minimum):
            raise ValueError(f"{label} outside domain")
        if integer and x != int(x):
            raise ValueError(f"{label} must be an integer")
        return int(x) if integer else x

    def unique(values, label, nonempty=True):
        if not isinstance(values, list) or (nonempty and not values):
            raise ValueError(f"{label} must be a {'nonempty ' if nonempty else ''}list")
        names = list(map(str, values))
        if len(names) != len(set(names)):
            raise ValueError(f"{label} contains duplicate identifiers")
        return names

    def checked_optimize(model, data):
        import gurobipy as gp
        limit = number(data.get("time_limit_seconds", 60), "time_limit_seconds", 0, strict=True)
        model.Params.TimeLimit = limit
        model.Params.Threads = number(data.get("threads", 2), "threads", 1, integer=True)
        model.Params.OutputFlag = int(bool(data.get("solver_log", False)))
        model.optimize()
        info = {"status_code": model.Status, "variables": model.NumVars,
                "linear_constraints": model.NumConstrs, "quadratic_constraints": model.NumQConstrs,
                "general_constraints": model.NumGenConstrs, "runtime": model.Runtime,
                "has_incumbent": model.SolCount > 0}
        if model.IsMIP:
            for attr in ("ObjBound", "MIPGap"):
                try:
                    v = float(getattr(model, attr))
                    info[attr] = v if math.isfinite(v) else None
                except (AttributeError, gp.GurobiError):
                    pass
        if model.SolCount:
            variables = model.getVars()
            x = [v.X for v in variables]
            residual = 0.0
            for con in model.getConstrs():
                row = model.getRow(con)
                lhs = sum(row.getCoeff(i)*row.getVar(i).X for i in range(row.size()))
                violation = abs(lhs-con.RHS) if con.Sense == "=" else (
                    lhs-con.RHS if con.Sense == "<" else con.RHS-lhs)
                residual = max(residual, violation)
            bounds = max([0.0]+[max(v.LB-v.X, v.X-v.UB, 0) for v in variables])
            integrality = max([0.0]+[abs(v.X-round(v.X)) for v in variables if v.VType in ("B", "I")])
            obj = model.getObjective().getValue()
            info.update(objective_value=model.ObjVal, objective_recomputed=obj,
                        objective_error=abs(obj-model.ObjVal), max_linear_violation=residual,
                        max_bound_violation=bounds, max_integrality_violation=integrality,
                        solver_constraint_violation=float(model.ConstrVio),
                        primal_values={v.VarName: v.X for v in variables})
            info["passed"] = max(residual,bounds,integrality,abs(obj-model.ObjVal),
                                 model.ConstrVio) <= 1e-4
        else:
            info["passed"] = None
        CHECKS.append(info)

    def cli(solve):
        import argparse
        parser = argparse.ArgumentParser()
        parser.add_argument("input")
        parser.add_argument("--output")
        parser.add_argument("--time-limit", type=float)
        args = parser.parse_args()
        try:
            data = json.loads(Path(args.input).read_text("utf-8-sig"))
            if args.time_limit is not None:
                data["time_limit_seconds"] = args.time_limit
                for key in ("generation_time_limit", "route_generation_time_limit", "path_generation_time_limit"):
                    data[key] = min(data.get(key, args.time_limit), args.time_limit)
            CHECKS.clear()
            result = solve(data)
            result.setdefault("verification", {})["model_checks"] = CHECKS.copy()
            result["input_file"] = str(Path(args.input).resolve())
        except KeyError as exc:
            result = {"status": "Error", "error": "Missing required input field or identifier: " + str(exc), "objective_value": None}
        except Exception as exc:
            result = {"status": "Error", "error": str(exc), "objective_value": None}
        text = json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False)
        if args.output:
            target = Path(args.output)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text+"\n", "utf-8")
        print(text)
        if result.get("status", "").lower() == "error":
            raise SystemExit(2)



# Embedded data: zlib-compressed original JSON/GZip bytes, encoded with Base85.
_EMBEDDED_DATA = {
    'instances/I001/large_01.json': (
        'c-n<l*=pl36n!7)KL|gEqQ#Qs`G`IY^EMQtI%=ZUOD1*-L+QVdyu?0EBnp9?dwq15Bgwv>4?hS=T+{WYDQ(f1+9p3qQknC?7P%HI*^P|9-YX|qd#ES)<Y79&'
        '-du{|37<?;osPzv>@lAl_SCtmZM=&<(s_AV{PwnZq?7q#d$W0dFm-K;_t7UL`X-)0SBI{T;?0|X226$;__Uf3?t|wGW|}WpaJAqx%N8v4x>n`sg0;{Ce4a(Q'
        '6mBeG&PjdjYaWktwqP#6oq}7fehqHD3q|A{AOxoj=n$Pr@Mo(ZRw`fvgF`WpmE{78Ou;X~4;+SktQZ>1Auk0ic(6kh0qGRV(JCScw4zy15b!eC>dqbfal6@V'
        '3bjz!5Xu$c6!5y26l9`YM*O%o0}ena0d|B6_I+u{+3+>sa4M{Zv+vVlY1r+ibBxa;<?x7_5v3w@9uZlv+v{yM*E@p)1eYs?<D9|SlgJTaz6QU7@CyAZ_&#7+'
        '2DvaM<dw*Q7lp)nSU9GR^s?b#t~Amw#)tY-;Hx~`Zw7rS8NAm_qHYkLhcQ&Ibl{S2_M9>uxjnluB@821kmccXE+R{1<P3)+Mou})!nY!}l!ZIRFt{|viM+u!'
        '5~v84k&yEHJH35nZ14Ab(YL4K3HMuqA`(6a5<WIkiMwMnO)PYtSl$Zf?aygJ!qx<SGTB{`oWS$!NI25?LQ^+1fi$tuvKv~8v~;2AnKt}=&2!s0I9-dC!vuE?'
        'qR`0D(1U?NDtBmV+w?{4N4mWk$GU6G_UsO>F;(H3vTZuo^#k$6^yRU5b++1fD;eg>RjRF^_o9x%uEz5Yi2RnwBSdja6cJ*2OH6@yg<os&8-edcz7zUR?5*Hq'
        '@CjUVBxidv?mSHKziipor%P|i-k#lu-IMZPS-FyoYLiKA@_KG-a%sw=X%3!J6VvR;6ES7kp7*XfkiI4T(UQ(qw(JK+ySG&`?)SqF|N9TT%mu3'
    ),
    'instances/I002/large_02.json': (
        'c-oCt+iK%56nroAAB3Mnkae-_encOZeOroA9W_zwOEz{2OX<I_Z?Q*-L<)h-IUbFUMmj=Yj}L@Iwr)FJ7bdTDWuhk%mHM<dd8X1N+Ki09eO6Ae>R~#;=N^g)'
        'cKVzTU)U7t@_5jF7;m#FVUDdWo4QZYEuDuK`R_jFTRMfWrqj;%y{;;qe~dXUF*orzrdmvW=I?#@XTW5rK}}T>!nQO?7R)GHFpt%Og^&xDGFz~kD;sc1)c{{+'
        'Q_i^^OPJ@RTNYn5=r&H%1v3_}`HVw8SuvzJ13F^im5;M^D218Q6|-1?yz*BG(=smoB{<Ux?+O`J-qpq#td`+YpneARIBrVsTAaLBG0v3V1t^%KQD_c>?QZS9'
        'KXO+)PGQ?9lN)cIBPRt66dcMncjcjC%0)n)`!%sLoGKvcOcmfeQzbtboB5X>bSe(;(KfU}`8Az&F+ZPW*FCOr$72B<px`7X86F(qU`Hl^VXO*iu24cVsKh@s'
        '0S>A|H6qZ<2%!TM_ZOVReo292mG6df`~XH0XkT1Y3e_asD<iQ;;kCn25uOfr_M5^cI2g}ctnT+kochndGgkdTGYMQ3GBB3iy#}1tVS$px{iQq82HMfNBm)<w'
        'Gd6Iwz>x~xbk24mKXqIDBk!7H{*2o$;d+pAwO@j!<Tr<BdbrT};qso_KK`2cQM~H+50uRX$qBs7iHISMEwto{#*xMsn!2J1q=|)=&a~n0dw#x+@25+#a(KvH'
        'L=p@X2I&x>NNM+VW$G@k`j_2KkFUFnW^=N8TkA5nb<xzVZM%W^s=MNlzgbi6+La8?%hf8^&|6bSW7pti14MRBWC0?-Ch`DLToVNlFYtRU-ZA*b<Qt=J%ytbQ'
        '#V2r?BRZL*wx{7S|H~9jbv$>5?99o2njI<r6{Ri6=r)<$CU2*vBImj|=z8B%Dx&Khc_z9jn$ynKd(t(eI~dZM(iGjmXm+NI#{GVL=zsqKD7gnP'
    ),
    'instances/I003/large_03.json': (
        'c-oCt+iK%56ntOkKL|gEVBPKgh(0X)wiKf}YNFPcZ0r=4(tlrH5_^<Lv=GRglhHY&kx#6ThaZF_uIYNyl(uM0ZIhoQsmy6_i#$ttvY8lvhpe1oJ-}>+j{_7l'
        '?9I6te_?ZIs^h^7A>HP4!X7(Uwat)9x9MehS^OSizD?)w+4jc!eQ)a86mL_GOU%tYj;Rh)@5Sp7{uwbDHHbM+2-~JwESRblvpiq0petYIYQZXF3(mM2;nT&G'
        'bKxclm!9dCQN3AkN*7FXw&E;<yaue+wXih9GWkm3Ye~ig@Bu=_6cpqcl)<hX)=F3le3}QPF$!{09oh*?RTy*F6^-m1TY<`)1{Hhid9XUl1+rJ1!(n%BKRj?Z'
        '=bf_EnUn(*!8C&`VDQMt>gznGk*<K5ggna8ke6XT6A{gMq$c}D-#mgvL>rIj`GyS<j(2XD7q|0m@Vu#p$3wvLrf~oPOT;kiVm(5tU}81oHPn}whe^gVFqk+A'
        'IMaC;D;+MQV7inHE5@DR4kh%JGN@Saa4T<+v#=o^UxkeV?{yY&BnynV@kbmU5BPh>VfF?UF#H$$OIf%Kc2W_#j$jdylWo4<No;=eNF5ojLnD2?UXit)Z90M@'
        '8a!=4m*I5okN8{Bx5wfU&s@TLLc+^T!f;3}?;f4`)^d5BB(H@V;*WVjLe~bv?PPOBat2SAM8c597Mi-DaisBurf+BhX=0&e7uxvsdAYkym#3>(Io{%~MHB`a'
        'gKP}2NaglTZJWNRhil!=Ojo;W&GzK>t}#{NnzC&=*YzXu+4SY1cyYGcbt@U}maA31q4%av#;(EB28isI$Rb33OXLxvxFrf8Ug75|-ZS{l<U6D9%=QhRiqGKM'
        'BRSclai{Sn|I3zbeLVM;?Ci<C+Z`$Ym6a>W<TjbzCNHP9Cg-L+m}WmvYGRrlc_gMR+tbc9d(yY0KUmV)%9j1eXm_?srt^OIF?{|5!I=iB'
    ),
    'instances/I004/medium_01.json': (
        'c-n<l+iK%56nroAAB3Mn(AAfIL>`uXTY^w!HBoEJS=%WrrT@ONWk<(}O(Brccr-d1pGf(7enKd*uIrW4MmklS<OL<QDebkE1?Mc;jgr5f<^k3orU4#2WC8Z-'
        'Du*XD3{`bGD?cRrA`s@%*{X4#!h4(tPRrke!5)X<tLfF^`AOBak{=_-1muE_L8^n)r+oLrKLbWX4QVJCA?nT94b#bWz>M4=PoqRIHo)Vw_p7wyN|QC-(|Otg'
        'l01(z6%n(@lOl^e1~!ZW%M@S+G;G}m*kA!91;Aw0k`%z6a<CL%U23sK2Fk=42&}Uw|8DLw!!+7puv^Sx$x96fd=795Gz?%Mfw)+=r(zv1mfb3WY?J^o*(e$E'
        '*?pTS7#Ybx@*Ln4yqz52l&xa{x<UY-tXTJ4_(Pu!3HS|gV3`3vU3cVcwYNwPD~9@frOy_jVXzdYbiEPCR#R*=2oW1|H<|@%NcM9xZq>Y)%QqTa{Ja)PmyPxz'
        '`{p7KFgF2w1bB-=JR}|t=jo_P-lg^9ub@vz^z?`DZbm$S<3uDB%IHld?qm$g*iDvBvf=A{x_idMf3AWLx6o`N;2<3aa9(9kt~RchwZDl<HQq+EP1D+wb*hrq'
        '>Be=o>j&Yh>h)Q^SyPo=6ocz9ZhINdV?bj_ad6xLA-xyU4I#T1G9aAccdTg<)k9nlku75zy#kmmlh$06ZHNC5zl?6`%e6PCG_CzKCDQ+NWi=WzLm@Nt);2Y|'
        'I(=5|<Rvvyu0#i<v~Jqcx)bUf)SnINOl5RGD4Nn#$@tcupZw=Pu9Aky'
    ),
    'instances/I005/medium_02.json': (
        'c-oCtU2mf>5PYxH|6uWq5ZIWH`w@9K-P@_MTyTk7FgYNVPF4T=0fsOnSUM?EW;f&UGP~IMdVV6r)21J!DU>j>QQi;YHLBFtM&xl4dj3rLGp1t;n-L}!o<_(l'
        '9OP9@zfc>>`f`?I7zMdas7tTw){Lnz2s4{2#IH#p2yOVP2D$sal1(GU$DCsvbC$<2)nn>YypQ4U36rUY+}2JA4Z<Y5VR}O>+;E)UAWz~6zAR6E6?)!h5e|bW'
        'U&X?JQtrUHzwsd*`A0HQmI7ykQ3`ZWkDvlnj3JG5kYq9J>ZpJn(y@4i4BYB<HMZr>u#hJHhPPTm#sM=2j$ti#<Rie$p-=yVgE%_g*M(h@j`C@8KVxz?W65S&'
        '6a(havIM5X(N#_%4>AddrPP6e&LABfR};g;XSgl!GtfyKWnyW_kJE!W+nE+dFlX@A?fOljA@CaQ_&bcV3u*4aNY9VA+Lhoc^BAIfcDxf!Vfyw%_92G$B2MTT'
        'Pq+4P&Hz8!Z4c#eIh5ap9^)^&z>7A~@$mIm6kG7JBs_{VdZY0>8bcbp(UOHWeSI%?&V1;vRm9Wnvx;yGk}1G-wXRH~%pjWa1}f!z3#~G3rz>q_Ewm|G)9Zei'
        'h_7-e&f-n0y6iVHT!Y(V@6CBMXf|mJUVI?Zdm?oZ**%c~afRPoO*^X|?0T?lZ`-V8!7Ax>>LPVF{df4Oinh622SrNN=}%RX;%`ywg3O)~>lu0L+J;<Bah9eU'
        'DGiaPBqt(^qU}m;Dl)WWI4jbtS{1{@XiHUlbJw1q#?L=2(S;l'
    ),
    'instances/I006/medium_03.json': (
        'c-oCtU2Eeo5PUE6KL|gEU`dug?nmU|xVIw+)m9U=ww$w_!cqF)PqyNCoXT(z$n0h`J6bJLKA)cmiHz+BWlJrsYIO92M2)V@wUI@VWzlY;{Bh~T!^XkX!-Ip|'
        '!$Do;_zUx)sxN2dLb@+}LSK4Qx7MZNeVqGTDSwRu``CvsdQhw1PpWB@e4lb$V9xV6rg}_$$Tt`M9x)j`FmIR;wvP*T$28CHnB~bGCmFqC!IKdlZ=1hLGnKk&'
        '$9opf+OgA1c1ylkFk2v}3#J7u<*+o&M|#0vX$E-?Sb(GmxuH1?E@d2Lz;O&4<WM#T$CN?CdUJAz^U$-HEiy6KiCMm2*m%s5BOuQ=Fbn5VpA})es*8BbbGA_n'
        'ak}9lL(RuIQ`j?_!m)`ge1u7{fni2Pa9nAc1m`S6b)Y2RK!9Y5&O{g^M?kGK4_iypjXVzwnpzJU94v)qQ#b^QgFwTBwmR_t7=#tZS|VH*{cOzo%H~$tjUA#)'
        'x*oH4IkXpfz^;j9as^D02=v=u&bP}YdXvV*pMF6^7fp8w?`D*EaJ(fVhBS7ki3b`-8o$%h8*Tjhy1hNq<v+Vf##d+-5g4Rnfa_{=vW>QbY}`v!sp&PEW!lc1'
        'j8(NXwrp*0`e7u#sG&T|SEK8yU&!zrF56x==X-;uCN05n2SoNrWE({ONaR4A;n(76)v9mp`qr{_+a@g!X34127iGHfKg3U6w$0@_Xj19UeCUdlf6LmGWa=65'
        'JtMDO+mNd*&&r-0r6I~z<Umwewq0fHi3}|n&YJYP*5xoV+Dg~abZXB}?(+`-HHN?'
    ),
    'instances/I007/medium_04.json': (
        'c-n<l+is&U5Ph%If3SFtB7EbrACZUEzO5?D1vhaECJUs}s_MTl;1CXp(MpkWW;k<ZI2qabdVV4#vaaj3D~xiwHqj3f)uyzUTIC`a(Qcyr8PdYTdVq<ChXHaA'
        'dwo&k6Xru*olklQ=|1-fbM9=_xFHqq<ILv@^=lN^$3A>Dy<R;(>blnIW6E)fInU#m>M-@G-iPq_h{-rZ;uQ&Ddm5(;&XXHv8M|Q-(;JptjPT|9@)u>NR#)wK'
        '&tkrtG0oE5lFt{+77n9y!8{4qGT<-)e5{35K%p6w0tM9hG8xSUOn~|DFi^UBLC!!%f?=IK4nNMFXE9r*iJ1hP0H(VjA6kL+>(U&s0QyENuyrNRu$2h&S++46'
        '_6ol($MNr%Orv2`fWIkXSiTgNDdAzh$ig@c%cMvL8K6i=OQ2^oJmqQvXq(^$!BVDaaLO#OV|u+~;5t;sREGCwgPnydaXV@L|E)!x)vB_MTCst%jas=eGxn0}'
        'CHqi)b5;j*O~Tqr@Ig}kV7Nb+<LklvuIvzh`GSZpqQe2ao00I~<(h~X(%6kA?`Rxp{6<TzwDIfvdhbjJ|2%~lZ=hL3Vvvjh)>ZcCYU6rU54TXMr<-V&X<B=<'
        'PFKphqH&$=`jPmm`{JbDtf|UwA;VR;y!P6hM}sDlmf&RvM0QVP8$^Cj<UpL^_cGJUst3CsEL+<)X?ZY9My)w(+m8Pqeww1G&zIhi(zN!|l%)7uRJI_KXT*C('
        '-rA-n7gwCLI}VhZXjhU0(M8d;rFBQrH>5uq(wWK>{m5uaQ$^FS_WU$_{sDv!g~9'
    ),
    'instances/I008/small_01.json': (
        'c-nPT!EU246uejJKUkbmgl!<ukH}%Qw^d}h#wBiT!-7+3RrTN3V2B?Hl_F){WIXXq^7wjwLMTyobleKbEH^TFLCI*i)~v=ynxwPhuV-n1#=|_olZPZg$FI!9'
        'k?a1#{fG~BAY?x(-C0j%hpY;mV818ZLl(wY>G<aJmK(#_$IQ_JazRHSHA3o>z5DUcgwb?|<upRXo7Xo?vWRIxCwN{$UYVLL7mw_KE1KSLeS?HzKo{x0oJ2h?'
        'BPJEllRbM}mq1d18;+{=sqZeCk?4|<c!P{WzS!50dS3$)ZqMcbAK`c17s)q8=AfApHUMw|T7{(^!BNmm3HSoqfKrPb_~4x;`L;=z6z?~Ne`pL>fG+|5f#3Lm'
        'U+V53`N3S*vlF~#0oo~!^+T$#JlV25?@ammD;!90H1bQ5u80P3UWkN18M(>wMK-;CFH1jf-D*##^<Pc$X@F9#T5F_r%=oQu_`Lb+$!<`svRpG|MQ2Afx=HxT'
        'ow%?!C3Q1KF?jUE2-~2KVdubcIHy2J?u7&hSNI*jY7_b)_%{4}G=SA18D!7ZFg<jCNzs}9>LhC9pgv`T#6O{xKyz{wlB2hwGw5o?h1=Fk4C1yyC&Y#5hDO;I'
        'xemFDM5EMFxJl79QYUlw&rkmKAImNvX8'
    ),
    'instances/I009/small_02.json': (
        'c-nQ8-EN~W5QXn6^&Kp(QRE+>(1*yyYVTH&<r<f`#fAl^(yHpaufY%x36Uc4&B>WzW~AZ!`3a#!+tCRt6}Q5u<P{~O5pByWQsE?>9e=&b0veB5z@tYR(1{B-'
        'F%)fo7Ct10DhR3{b=z4l;R7y%Ci(BF>;Z@HO*ygozY)d={yA$bhg$G4D2-71;vYWzGclTa2r@$SfQ!hKk}ESd(P<g+!u4Emselip%+r-ADIzm^Wm1u-(=sxK'
        '{(Lu=l4@V4AQxw#$5A(a>YFw(&C<vOFa=!g>kQ<AHZgmUyU`io@^+PCv&uZahh%`EUH~q^igUW3yYUpD4gosglI^T=(<UZh1#r>=@XG_e+}{`}ANT<isFUp`'
        'Ke_9AeuQo2vCI6WxEm@Q4_=PvgKHmuhlGU0I{rw~l~{n&A|w>r=+%}jw(0S+9Q}NCYk4-E|5_xQ0%&b@V~w(o8-Mk+m@j|L>;~OvD_X9t?ChvVHyPiAlV|>}'
        'Ra=kI3_d+^gzcdB!_EW8;FJO*y){x`T=6HqYBTiR;M?Kn)BtORWKg}(!}QVprDSLNi&LmpgZ@%AlK*6@C7LHkVRH07bOv3lJPX@+i$TKH=!k@r-B4@WAlD&x'
        'R%leMl5TQzwQ7@j_s>uM_aB_vAR+'
    ),
    'instances/I010/small_03.json': (
        'c-nQ8(Q4x`5Jle${RiP^6D%pN<9<XQmcErBR9SV@O0w5h3QOs~uVmTLIB_A6J2z)0z60a$#|MNmWk<)Ykj!!;vuBizhHK4gQdC(!5r4f)qcmRbqda;^qICSi'
        'Oe(qV&)k=IS4Ttkqtc!AR<SD%(G%<?jNKKne3Oo^es8%koPACnEuj}V3at@ZU+lw|uR){m46zv@vcni(HNo_%DXD@y%^5FDO%vx4#SS0xMG~NK{gix4H~kfZ'
        'Yry|92SZJgCN+4(QMEqx%~KX6jVwrNEhx~00v|}ajYFSc;O~K7!rt3O^3@`rK<W}~sjTviWv>uO6JP_sf_S;jl!uKy^7S6+_P$899U3kM`uOk*vn^}bxnAQZ'
        'b6wAl@F~k8@nu!rg^HI`%$M`Ql&`;ILx$5Je<AszXcVW}$Oy#972D5P`1+YIemc2jJPo(M4B3YQqFS}qNb8vKC*Sbt?3d1NP_43DGi60*M>V<tzHukc>|IIS'
        'j0pzsofKgm^giqqI2ETHfaDe=09@ox`m0swyWs2aQ)?8<glv#KS3`K?{*j_H{l!Vt$U%L{28n+{D}kouC?-emLub&%iZi#ZM-1Y&K}W=e=!Qnw7P$_&vqYoR'
        'Qn)~Ljnvt+`^N|W`48glAF='
    ),
    'solutions/I001/large_01.json': (
        'c-pO2%Z}Vc6x~P4KUlqjXfmny16C+fSRg?wVwaAra@DO&1-ISU?wJWu79kQF5Ml=s63Sx%D-b&*7Wo<S`U|e@>2A;T?4YL?<5RcqtIj>w53gRyvRT`?Zr#p4'
        '$Y!6dy0moV>|ns_;y(B;9YcQX$~B+?IpmURCL}YQawEAOE$4Vf56Sp&GCW90rJ=?uA+=OWj%U7x7?V#>b$!5xJ&5ql!8c<{8Lh0gN>QSXIXFAMJ%$#75U!=P'
        'jA+J~*c^Y7e>xaQj;Cb%q5birF>VCcrlN#=o~NpV1`EQU+!-B^LyMUz#Vsd_8Y4D=v84W=yQ7aKbVqgQ+XSc1cNvsvnJU+%y2|R9on)>G+2FnH+cu&O%dG%m'
        '_;T&a)Fo)~A)BAI_!ydm{TQ4~`muDUxv#6XYaBYvk5gT4Ovt9{m1|q*)9IQuY{90kW1r$jT^7?RglvA0VV3=^W;f?2*^ow?-MofPyK(!&tUH3NfhC4X)xB(c'
        '<Jo)k`uzQCKL0#RZC2HI>YKiYXw;{FIGZ#Vo0-DJ5-v^8*UME29ptfY@(xb(WgVcrXmkYr3kZ3O*OWZuO?}dHg|dx718oX@8M|<Zew@>R1)By95Zj0NJ|y-b'
        'xeuv*Nbf`DB6KU4`<dO!)n%Z*3^e;76=5HOeJCQ|*Q*sY<I#BX=wQOKbJW`YcryCXG<9?S5NVlwhpv(E`ANR2+tiz0xW=w7p>dV(aSGRoo-k&@?K4VX26?ld'
        '5-3%xb(gnCj>*3BGvR5WjHgP|=q;C^yip=*CxlW#NkIe3f^pnS)E?9(r}2+PLA<oV@!2*p<lWA#RW=f$IV}nim>_}a0G<;jqT!J%55|jva-dck#ih29x@b`*'
        'oHd@1t=qOPahfNdL!lyPRC?nB&}e0Jj(JRo0}xset_l=V5u)*)DI2t6&R{6XqJ-dg2{&+@;AG<26auhRg{o#<AOW~w3K$WT6kd8^wc!Pk*dy&+Ff0_o^aU0|'
        'Fdt(v+s$Kuo!{Loz5es-x4*vl=kFJ9o<3eI-oE_d?X&OReE-L*=T8=k*H8a?_43K<-=4kt<=e&L-H*S&d;ZhApTAiw=BT-1u^=)ZTXDF0@PD@9Kc=<09vp|d'
        '>CSSKkp(7&EdYZ#ML3N{0+V0`?-QX^Q!k^BRxl$(AQCqPakwo)VPsLvE=-gQZq=P50aKxnV7N4_0I8_3gh^tHKpgUv;_WzXtn|T{C>(^sY94~nL|e+F2|E(3'
        'E8NYHkLoxL;Y9>3BSE5)2!&#dN31ANCNyqThvW_*h|vYk0|DZMmw+j0sx`Ar?*^my-!C;BJHQbQy})uswu9dt;SLzktrk~E%({PTNM8*ylB2M@%9Rhg<a0O$'
        'zdjR}sWilOSq}2=YrGS84>f+Ecwf!*j&GdPiP7}%evAHg1l}3+jma-vJ5ah+J8YCqRj6hfUtos!1g;fP+jot7>!vQ!xR^$tz5SiLQ}vicUAol@mtsCH@@?cn'
        '>#knG@4uzJtHS'
    ),
    'solutions/I002/large_02.json': (
        'c-pO2OOG2x5WYvse;D}$(Pq={2b@r(a6kep;uc4vp6=@Ggz=1-8Sie0atM*QfDkv3kWd~6IDxn!amb$`uYW=H%-Wt^?+q+V_IzEg`l|Y?DnGn>CCg@A@A`E&'
        '`yiWrw(85Jt7ZoS-W2!2_vJC<$F5of8jwS-3FFF2CJ9qgF*Tab@sJ*p@!@26P(oNrwNO%0YB?Xzd;>9-zJ$6@5g#TH;hTeVhF%S!oGQ(T)Mw7|`1Tl^8DlwN'
        '0zV8fQf!Vt$v+(oq@W3TG=_@cy0WMspXX)WLyJkE)t&J-<j_i`F%c_}9+%plIm0Z{m%F2nCG<y4NTq>O=lcw*a#_}{FPl1RVs?_bI%I?QE|qFT9cEYq!tmwV'
        'Rb^j7hY#8OtgOe-mRN$p$)p5JcbfaA?)uiD!~D2xs*MTRB)W242Z>JKu3-zdO%oHvkNPZ@rx3FFL53{TO=dUeC)q%w%Whu7I^DSaVb&i(*1{6Ql=Z!Ad&}8-'
        '^!oh$Yd-%xE4!?2@YJ`dhG>-NAI>Jl#bTD>VhWei^UZQqK@WLs+PsI;eAxu3E*c$y{{lkZ;Wd>W^0qli@}O*E&_Y*+l*TR`q95mUxcE(h28iuLd><0~klcsV'
        'KBV^{a}m0g%YA0Ia&;M~F9Xd!NJZF(U>}O8_w{N8?RYevJUW=D?3}c=Kc2KZv~AO#KSWuUzDL(6`1~YaHC>rZFI;2aRM5KGC!E4{q9=-(X!}eO$RKamQvsFr'
        'YTf7Ekz+Ddex`%s#uE~?Cqi2llw)3LOQZBgTdt`P-UX>~)Ib1AtRoPt)PYOMIG=5aq3(8Wt+J62&1q4Hzyt|Q2k>dKM8hLj9*h?S<v^`8Dh-E7U9{8~XA_;R'
        '+pejwn<t(_p(1A#*?FWBt&9#CvnV(Kp#|Zp5R!=yjrUC1pcQilLrE4T1ivHP!f^>F6VIj)pqWuP)vOC702fRFBZ88`OE0W8ydaWG(9Q+JLJ>?#un>az7>n7i'
        '9|P?C?t1C<pI^WI^~FDbzj*WX@nZ4z<qvP4efQ@3KVCh5vRJ%+`q!(MPhS7_?A0&dE*9^8{QceYpWgla&0;Ypgowq0$b2lt;p)NvS%&{eYjZu=4o%yiag&h+'
        'CWS2kgE>VwjYa~KU<FS^aA#33qmNcFBSaw58cLj@CKN^%#q2^yx!_j)IT0`w3JHcw!wQg!3QKUY*&-0<aT((6IBl%-!I&r<gu-ebg3tto&7=uC5v*(6$B>WH'
        'aT>yl2wFyhLM0Ij#Tbv6QJ_rV+Efn39Y7GH3#YLqh!b7{QqojwW|`hKM)IGQ8nzu^i-t5{xgy)f?~iZ?4Cr<i*C@;;{ZlBv8pcSDgWc7xdeE0Xhg0zDv*9uw'
        '4RKvn!}#|N-if=1Gk%bG%4T}UH_pw8(e&_shyHc~-WjCA<d?1;sNAX>Hp(U|oMu`G!iY^T%DLRw-dnd#QI3mg^qK7M+?`I3Nz|oVt#B#k<09Wi9%kLuEBO8w'
        'Y9pyu'
    ),
    'solutions/I003/large_03.json': (
        'c-pO2OK;p%6y8_rf3Ri+Rhr)S16HU~Ss=lvV%Mpx`#868@z{gyNm8mVN+mWR#114R)W-r=Aa+PB`e#Vm{tJ%nWX8#42U4VozjJ(^-#N#RuV2fuS=+g8-OfJ9'
        'W}mIPV(H4+-hkKsA%w0tg#6HzYd{6E&oxm*QpPQ}f>5SL)j103J{cd5h6kkxp_UoSDKkXLQ5I@QsR#vBUGMR64<dYfFwPifl1m~L<;qyD_s+z3N8g+nWtAjG'
        'FvX17h(F0c9TcRnO!nB5(OCl57QTdho)=XI4W@y5_r|x#zO}?Ms{}I`AlK~79OlvgbAPn4gzlh@eR1H}g)W1#SQeG*in_|`lpSTRirHYj?Ta;{4s)ykVfb?G'
        '%AzZv#fNNuR@g&m3M|54WKx8sJI+I0wO!-TV18KC<+%zuPj%(m7W#0yW(^y#sq55-_)(Xo;uvB!-^(z{zL(kU`B656(Pp=AV5M%|{V?keAZuWWZi?zbw&`>B'
        '9=$n#|3=6^&x$syYLteiuOTY+;qT8T#l>P4@p1}Rh8ODPs)P>mR5y7C$N933P+nF#fba#xyu~&Z0rI9k>Ip*6yE1E_En=U>)*YfB=X7ZOd4UFq?LvGP61$Mx'
        'h14#jcOi2bx|7S@$nNCoDo|eqnq82JxC_B9l#uW1)e4$XG)kWAO;~n;TAP<A0}oA8Hy4FS%OZ4W8VR2t<*T|adeuv9?CKI4SA`y@aFgf>V<y}_qXb5fH|r^Z'
        'ifXm)^7g<n*;jt%If$U7)y@+z!UkYC{E{WAgC#l%nm7x@xEP72#0zPiQZ9fe_><yn6BzPtYt|~82+^E+FCr5pG94js!bCDWaTUM>;VB1drBPgJo2W~c8sn@9'
        'glx>Vb&1nFu^hd^h^P!EM4-va<Qxku2@XK0CtP8SOvGeDV9G|Vm^0`KQ<4w^pKbYmSisT5vhe~mGYYqwb&*8iSP5W6VA??jVYT6&;Qj>dTr@2DX!-=b5G<tR'
        'XWMy<u(i9LrPDvZe*5dIfBt^;=K0gb;_d4n-oE(m&G&ztynMD;oId~S<n^=D-(H;j^6g^r?#JKXz5MCj&)+N-b3%w%EQrj<QtYoD{hwv{k71p+2gjjqy0h41'
        'Vv*sk@PN*oBAg~8fl07}_kmEVX^<%-i>E<|NTfBCI73bJMtVQHG*K?PRd;~|OhqrjaA}wayk^1@CW-ZtxF99P?l^6%4AGb*97Jz5k5Oo%EoIVdS&PGg7a8(#'
        'J5F5$kwD9YLlH;<ukdyz%qUVOG(+kmxg!W-w0GJOAWj4c7?P%1Gt2aLFnas_QNytV9MRY>SdPbgqi}#XU_dv!xI$vq{kKB#)v!i#T<orL<)f|$IUGY+pDmZ^'
        'YDnv{9M*rRu_x{U?)ZV?eKyk`-@33TM%Dd?E!x`>c&pGCCcpCRK<QTPa8b^)!fmDreq9J82QwDGAT}92SU0sV#>+Gs?O(Wef4V*<ZkKMg!mF5%mwe-TSa#R1'
        ';orZn_NxQ'
    ),
    'solutions/I004/medium_01.json': (
        'c-pO1JC7Vi5Y8?6Ka4g4>wNBa_dtX!nE(k^7Ma%?^`qK1W_D(onY}w>IWU$;K!^+^B;-c`5r_<lz<&lm?q5(nbGtit>kOm~cD|~v=T}t^uU^TrS=ZZs-OWD8'
        'W}mJ4a%rpC!GJgJKKQ;ohT_;(Yd{5Z$h201bHX$chHxcD)j103AsIhTh7W2C6;w0AIVD=tQRW+nvGgU>ee(D)fe7CmjdQNFQA7))CCfQKI2Yd@#6k&5HC0rb'
        '+;F*-eo}lo$fcx$t6Xs+1eMez@uSgg1lyIaf?{5jbq_5jgir2_2GUFP%#_fIQzNB0w~QI3KX*qPOX!c9kjez7*7q4y<+7}8Up95t#Ox%qb;t(mT`Jp%TFkZv'
        'gyGAzt;)WH4nMN_d5MpqEwLPfkx4n0_O$R#-Sw?SgT-;#R2vnt$$DkG4pKOMyM`^;Hcd<+e$;2NJcW?W4>F80bv3&=KgotLy6omPEZU9RA7=d#WGyVwO<CW|'
        'wjIyjqu1x}U-QN1S=nWEgHqq78lqAP|8O=bE*7&4ms5CWc)nS#D(InzO<VMES}dCY)n%n4@LxbEI&4$vp=g_vM3sCaZ=owg%3|jY(T@u{kYH1v0b=_Q--pCL'
        'B=;e88M;-7eV?}q`7TiHgH(il2=<|foL#S0(2k-}^5|f~lneCOKAwy(v~AN~6e6`s-=k?HZE;epnyyT$ms-&`6|}bY38!$K=t<Wn{5)?fMo_ftDGADYweE}V'
        '$TFGAH_N3V;G$%fE6#`rmT_lI%mo7>KpE=2m4QXZ1obKk7JW1hco330V`kgHkUJBzDvyL{PMs5h2@;qN;BiTbXn5qxgYm*q4ip1WT<Sbh8*|)HHaDJ-t=X=r'
        'a3Uv`gHw?+D!uUmXv}4_mU$Kh2O!kp0(3$$5u)*)sXS=KtU*_jMG3+4*^acwC7etw8z(?Bqi{3jHjn^ZFa=l>N}QKo<l1mYB$uGA4Tc35OiIuR!F-HvwwtK{'
        'JG;Aqc>U+sZ-0I9&)+ZJJbk=aynXq@+h^as`Tmbr&z~$7ub=+)>gAKyzdd{P%eRZg*^j@UJ^$(K=WiB^IUz(W7DN_fDGpZ;{?9V}$FMf-!EtEX{ya7rSzuD+'
        '4$zrZgwtpwFbTQfDUftByhI)$$&3(z$lOq34K=|T>D=tnMA=|h{RI**6`TaTIEFcpii(^tNpcs6^>}lzI~FgJ^ud@YECiQp9)i$B=afkkb|hHWcweCyH{8^P'
        '7ZJ3K1c^!_IK>!`m{FiiXr`1!at9E^XlJ!0K&<c*FeFX2W;xTl!ASPgVZyNk9MO=rBv)iR`27*?@d0HUs77Ko>GGFf4Qr&p<!ozPJ?Kkcz$y6k`Er@AhPbY('
        'VTJn!dt&e5o*pQkvYGby#)UmGsvh3&(B6)~JB3u3;+>}hD!b~2tFXxmx0xn6L%!v?$u)LlbGK*r)@|d;@w$vg(}O#Ar|V<lc4=2DyllmIjkm6cWq0)o{{984'
        'd!r)'
    ),
    'solutions/I005/medium_02.json': (
        'c-pO1NsruA5WYvsf3W%l(PZ-W1x_eZI3PhQ;+BrAx75oxxb4Pv&rFDN2$8se5I2yJP?iInK-`cx<j;_0{sm=wy4y3I8?=0Ae^svatEz`ruVmS*?OeBRXCGv<'
        '&sJTrbmi<|z-xaWLRTC^e(cIMpaMB$+A?VbV@fNogdH{KD5HmDd^s6js4-L!Y82;2b1g?%s3D~y6i{`&!-qYH@XgUSmxLRpQC$e4tvEOr-yX!m5K1iN)*2x>'
        'rCaeQ`KN<|)I@M)6(>SaNlh<)H2O{8+QOHR&-0?{puvRjlRKjU{8D0!h6$?BvR3DYF{A#^-O<Dnx}!SwRf1C&x(v!<SyZko>ME;Kc9OX&W`pszuiA(@%(eoA'
        ';mfrvi>`ncU$Xgmg^!^rupEPtNjaA8G!J#vc8x=W`EgN~8x^uidga;{`f$2t4O_6O>(qz%QJ1CS6k;|%$S}&jsoBl>Nj8MhW;d^4&2HTOFzb#WYha0Pit1jr'
        'ZFu$`y*_{cTF5`oiZ-iil!m4+Au9FZAI>JV#ab5eatiMZFVxFb2_59AZt@OJ^JN{OysUHt;R}d)i(M)L<V}6jQ^juN4YWn<v)Fk<^y8ck9N5%nfY?67_aU(l'
        '$$dy&hHm9z-{-Adz6(_QAQf>Rf_*3<W!I|}G^1#gJUW;#<pMpnA5W$inx<|p3Xxhx=+HEhHb2Q%bzAhRms-))B{Z%IJx<{|(UY!E_<7z|j395;QxX)_YTf1S'
        'kz=wi-z+L^yq88&#kezETIV?6q^l6P2udgBqp>6e;x!=}RXqp6H5ZYC=Cf^J$eo>8t87ATPQ4eA2@;u(5IA8X8J@TbV1n?J1GN(Ok<>O(mn?25XH6hvYqqUR'
        'oXBawUM0?`3?@XN$;#v$3oHo^K&U5Nc_EpI$%Md^jao5h(3NCKLJYfr8#pfDWMbKP0h$?wi^;l3B5=VJFd``NK?Y&9;hsn?K|2=>i&&UGK`#UgDf!uMrXuX@'
        '?grxZpI^WI^~FDbzj*WX@nZ4z<qvP4efQ@3KVCh5vRJ%+`q!(MPhS7_?A0&dE*57${(koSr?a2GSuEy+5V2SgnUAG7Ts`<d%kUq=+O!A9p>DeK*kodnNnt&p'
        'Gp7ir$w*)ltl)hhlxiAe3dss)gos31Ly0rgL~o?`vr7}@qFZ$rNWfI|5|FKid60?<OPD0qN8*B%6uaZJu`)zsl5h~c)jUR_k=GP&W!#ZqUEz6!eB5wT7eOS@'
        'G7%&yN#GS@JYhzWGNGAL4#^!s5Tm`*jsS5YNWhRZ)tXtRcZ1Q}?++7>9pH$@eoJyiwu9dt;T|7Qwt*@nX5AnD;;Uhe<hYz&<;n+L5pp<%us&Zd)76mHWjU<y'
        'P-9QrJ>1g+#rtfgJ-%^aPmHRE_gl2LBk)e4FHHW<(*dPhwZm1|WQE&IOTnbH_+wg-?S;6vZfakQ$7QtH>)*LM-5wLKOSf9#Vavy3y!AZnx~o_4`4`-4q89'
    ),
    'solutions/I006/medium_03.json': (
        'c-pO2ON$&;6y68&ABtXSm`v{b-qMu>;zH0SxJ!rPKF-ZltgdRSs%IvKEMmZoBJLCf$z!1_#hu_Hf5trKUwCfSba%~kb_xSC^__Fi^E>Cv!>d=aY}WO*Uw5+)'
        've{>=zFgXBb}-<LyAQrEkD)lW)f!NN95O95%atI6YawzrYR*wc56Sp(GJG&%3^7~?&Wz-ojxygsjHNH3?vulZ2}JnjXq#!KIi<=Fr4&9qI2Yd@#6n8Ni8hL9'
        'N{JR5=_kdfgIr3YHNoJx*1|}d#E(X|5o}kw3W|AA);+YC4?ejw8o-x~QK^JdCMQw|d2SgqN`KrPZ7iWbYC@_KoLb*!P?gKFwtd;uSrfC9%+?_rtaqtuBWf|*'
        '8W4sr*S0GA5<2|I=I0eYhPK3V3`Qp9SlZLVH+9#y77Z51Wm9cb$R_KR?K()|^z9n9VB0h?h4@jQ#qtzFHb2NP%GA{C=KLfZ!sxP_*RW_eZhx5dN07C!L^ox9'
        'FWWXedyih9zkkgapJ!#4)eTC0n`($kDg49Pq_|kjGF(pKo#FXrxvHRtA~tQ&!)dW>0#uikj=+Bbq3EzprH7(zP7+n}jl6}f3@MA9H$*=!=s<!^eFli_Lwp|+'
        '`;gp+)Me;aA@+UVD&)IBwGUDe_957ZB64=UT0uLCM#-at2~#f6WBYhAz0kHzdr^qgDt(Wpk+j80v1+<9sa|SD-&D}r+9#aCb)qL-pYZd%tr$VkuBRj@>(#n1'
        'x+BYED&LF?FD2lVDQ;B+K`0N=GVUVBU&2x?B-I`lh6b%8&9!l!QYoF*x#e=U4Gg)nGn=bC5`vq<IT4s3f$0FA6DFeJkt+|z3r9K7TpGot&Lg!kr^eXactW;j'
        'yQad4oLCM{MUK0{8y|qiTt;h|XHjqfLLK4C3CTo=#(SpnpcS(QT}c)t1kYzX(jJ#^GO=u&0L=_m!R9uQ09-Hyj0j4cmtJ7%+!4toXlsLE!3C2NbV4v6qnqt!'
        'D!|U}ZXjO&`SsghU;Oj;i#JanFBWfK{_ytMcW=J`<JI#gi^c1wf4zG7<n?dQUj6dzVsZB4?`O|{I{W#X#bQnf5sL+p#aN2N)r0@D4F55#O?z-0nzlcWO-2@&'
        '6uAR*W)<Ny8VO87E_e!rQcb;#KIVcMAp()Pp~M<$f-};&*`<lH!LIrXBw#8y35H9<97sh)PM9RQ3&bLwDR#$dlS?0riNZo~x#l4VO>|C~G+{@Ab&cm0igCkD'
        'U3d{e%Se!@B!W|n@rW4(%JAAMWs%$g$Hi!8wIx6-4iaEUnrghpOz#FG*-wWF#}05rL)wyDk?r93N4UoabbDQEBxaKifBDt0MhaZcwzk!SzVrp0f?uC6m+5MV'
        '>#7=7xNop0_8#u(f#NBfX^(GQ*b}4b;r$Nn?FhV6NQEihc{-r7t8Taoo2+n~Y5Z3qrzEjMbEfD<`QEy1TsdBs(P(;b=k9cUOx!N*YK51r7_afx^|0)&UcsM#'
        '0mAd4<N'
    ),
    'solutions/I007/medium_04.json': (
        'c-pO2NsruA5WYvsf3W%l(PZ-W1x_eZI3PhQ;+BrAx75oxxb4Pv&rFDN2$8se5I2yJP?iInK-`cx<j;_0{sm>br`t1~8?^e+{;FK-S5^J+>Xj^;wVmtM?d*eW'
        '_Svc{mad!~40!GDL+FZQ$d6sQ22>!2Oevy`utZABxn`s09A)&7j1MQn17+G+ONgbKQYzIb3pJ!vgaWFrclfXe5xzOv=F$?yiIz&B7r_rU;@g8*XeyM|+8D~I'
        '+_*;RC;6v?Tym;4VODXig^{!uKN{U8aBbmB$me-cb<kiw_{yEp0KVBLrH$r98AXKMSjLR{A9qI^OX!a3*jEWoUFb3>i)B%{uBfZ5PT5K3s+bMd+rDZe>M+|1'
        '5QZ<;t}MC&T71ann+hL8Q(!p;Ba?D0-Dw``s_hzw2J_>hF3(lSdDbh}w$O*uHEY;{O<kux#E-fx6{irh`9X$J_D#)h&QG!-j5fP@4U2Z;_J>(_1X%-1bW>FK'
        'vTeh&_vrQc``1GLc~-PpRiiXCeGO5m5C3pBDJ~YXh?i4%XLzAru1e@2Pj!=baGEdc2<2s^BM4tW%v)?z5g>2slb$N)O_?>&7O~G_=MB-1b2^aVygmcO_94Cx'
        'iG4`!L+UbgD;N7dZ{_k`pxOtii2D%iLkT&%Uag=RMWf`=!GtLn=&^lyGQH3=b#qaO)G9)UrjfMyNxrJvqF24timoo9aaHJX3fGCAbbZ3lO<OU7yjf34P*kgR'
        'm$yfb$-aCuN4>L_Gv!p|#xW8cRY5wIbYL<BADA&Z1}&`<+ABd_P$tUAsNyvF*)}lb&d#h=HW8vZ^<G3KNMt%f;Dm`}c;YI63Bpqj)Jmhc)HYF<EH%bi6A0Ow'
        'ZR-*za$-4pl{lj^m=J*`E0c39up~GDp`LK%g=8Wo69Q8<YQ>yESCS<OG4R=rw8sUUOe`BOKr^FoGg%i&1TL5YMg%23$RMmX+!M(qXy>9~(MQuK=!IY*O-d1P'
        'gm!j!1M&LLuiyUq;-9}?ym|U~v3UFPhquqZd-MGtubw|yEM7nT>($FAuYY^?>X&a9i?bhpKYRYu+0WlB7IQ*~SS*Ol$5I@w9{itW_>W<ow+F|eZn{luGO@^{'
        'upZEvQv`WpBrpk9@IDZV_b12{k`>Gd5s9>h5@)E1-bn9fmnO<Zx9TpCfT`#u7%mO-AQi>q$0V^n5*MVT*d2$bPKIbq5)Pubn#U+K(Uvl4;*JFC3ePL#<A$5M'
        '2qJ-&i6Bu)0<Re32{Ve635^%mA-N+6VzhVK5g<+k2^f;bi^nX}yTRz~_lF6`4sb+cza_aM+rjUSaE}k@_I_4K%(_4P#aF``$#FTm%9RhgBIIxiVZB){)76mH'
        'WjU<yP-9QrJ>1g+#rtfgJ-%^aPmHRE_gl2LBk)e4FHHW<(*dPhwZm07&kDDhHk5LUA1#D1Z2N!V-nyxMF<zI^X#c{UyVLbCal3S@6<)S{yvAGC!?L@21;76S'
        'ujr#K'
    ),
    'solutions/I008/small_01.json': (
        'c-pO1ON$&;6y68&ABtXSm`v{bp(_c*g`iDvmkz~!oSUiGUDZ}q&y0pFG~h-NcM5{!vCx&`PH>SwV_yHlbE~GiYi6=jXqxVG&OOiXeCNT{D@8Hude?8d*?Yz8'
        'lXYLM+;Vm>$QyqjLSG$2dF+-OKm&3}jWk9H&6GA$Gdo(&QAZES_~&FWG>kE#j1-(vX*nHrp@EdDP(j`2fDf_|#W#m1j45ImS0;Z;WBI|E`u3nkIp@q+L5N`5'
        '%B}XJ^5a1-F^m@YTxp_}kXik344c4pm0v<RFRQwT7VE($cSZ-~kP{&(kwQs@4x~Brj1}b{cSj#9=#QG1y9B2$^aU)dRaLvbYU-j%#Yy4nSPb5~+_h2au-Y0>'
        '44-e@vg#}7@J}&6>+mtO6}Dq=GHJ)kotB}gyS{bkusp7s<<^93t6saVgPcy^ZeS;Dn<nKHKj@28okA?;2L)!Chg#g6pA<tHU2*doHtojk_ly1riWXKFrmF81'
        'yMY()(ChPeuZ8l{qUwseL2YPr578*6e>j^o7n@ndizU1@z0j=IOX#6YO<VSGTCSQ1%Zo-w5I%!gb~vUgK-o4Y87gY4Z=tJVu3{ezr5~1b0Kv9DgNR)g@yjA{'
        'QFN>1m%ZI8#bqHC@v;amixL8FvtC0xsz%MjgUPth&3N~CvVzdIO?zI6_^3jUt`T|VNx5#iDw|&DXWuNLb#=&c3fGCAjBWz5v)Nz<WxJV9vZ~jczU+=1lPW{Y'
        '#YB~-G&-%pIi{#&#9OOOijr9&v}Xzur+^O>N3x(PMen%d#wzb-yTlLxd$(5EM2P0pdl8u+k?9D56DE@3iK_r62v0dsD~;k(+eBTm)EH+?AY|vZYnHfH6VK7B'
        'lu0O<5P>Eu6J{M)5*&a~Pq^|zG7*yrfhilcV$NVF$&!Q^_-v27;|fkDo{blvnNdhD)<qJ53oM-xL5UAC2&)bEL~;q*xoBAQ(c}WX5G<tRXZyv7u=l%1^~*oM'
        'e*NpSfBt^<>hV{L#p~xkyngcCtMC7K@$}JR@$&IsFP=Yo`P-8hzkIt`y!r9>H&1_h^Yb^0#hf5PE*3<VV=E5VU;LkK_>XCA$Ajz8wEbCbGO@^{upTg&Q-srG'
        'B;p6G;5iXWH4QR_WCb%qL?W%B#2IR$H`4prg^hC2t^0EzU@CeE2FaaykctXRm?YLm;)0YEr{lD-GDKsNa1g!KJVt?+#8M_r+=F0K<Bf!Jq^W6$AQEVq2m+NP'
        '@QN{>u%bv=K9|ZNxFZN+w0GJOAWj4cn3AR%4=L08#mN5ib-}d*T+x`Rjw`ZT{Qd~Zc#yKKs77Em`FdAh4m46C!@Alnzv!z_!YPE!8M#cUA#Ik+frmqbGjaEj'
        'YzK(vYNj*3agHZO)5H56`r89|Z;%^PzLo!B>DJvq?c1u5%`A2YM{ljxxYf#Tjqh#R##iHs7@g(^ckWK<V-j}d)@wXZ<#<wep$D?NdIdlK0^Wd`Hv'
    ),
    'solutions/I009/small_02.json': (
        'c-pO1JCEE{6z(JCKUh;iwAtME11c0L6i6_N=rWOYALs5mc<jOU>~4rsgh(_XL<bTQ%A<e^M2AF?Kf@;3f5EZ6GvnP&2a=1KbIv`_?|kRc^=nx+YdhDi+t~-%'
        '?6Xx@EL}O<8|1Zr0HG_6AU|^D8qk33Q=<h@S_#U9wOWssbJWp&GX6Op47FlfX~6|!R4F#9LJcVup@6FE<2~wyD84<sU_vU(sj=1)t-0De*WMldNx_-W$`Yld'
        'VRWPYB>!~KOD#EuQ$}fm>B(OGc#N9BwS_MspXWu@L4(!clY65Bvd@Xp)-tLoH~49B?ivf~f7~CPETKEBW8Wk=aiPngES5#(x}vVKI%UV1t70~|Z~LZ=Qis)6'
        'fMWP^?aHDnpv6Dg{Jg<O&=lB?!O5f@OLvlox@x<|p~L*BsLPEB*_6F<Z3}%mU9*O*u&L|Rr}$BqrQ!r)Hs8xI%YLTW?fG#wq|s)#Z(!GM-Tg4@4k2q`iD8QB'
        'AluG6dyn3nzkeg-pJzpzRW)iu(>D=~`t<i_lkQ?Si+H(&ccvHW<*I}Z@>Dl@2PgTmj!<4UI)v~A#Jt5h6#??5KJKBiMMDE^5&J53(NOwvP6rfh`ZI{wRS~}`'
        '5|>4Ha(>m@om^ZMQW39;;HoGg^46;rG^1+NJl>m(`@)R3k0%=lO;a})m57fbbm$t9mmlY=x-ELsOa1KX5*k;9UQXdA(UZ|lKz2SG%ph;p(@7T9YTf1Sp<`0@'
        '&=OvQOA4qq2DJB-CSjv>#scNR&_F1+UK@zS8J9R^3>VT^A8|odVzX^x2!Neit85}fbLzc_OpwTQgun?C$?(Kg0273#9H^B>aj9*hE?H`fvnCL-b=%e@uGPeI'
        '^eS;iWiTNEO;#r7SYSzT075<C$_vRvOeO@TY((O6217}fB*egHJLDY|a6IvBya3INLVmF>k_bq43K$WT_#lI@+Hg-Km!O@ChD9GuU!WI)g_Qhkw-^z2es`#T'
        '{pZ(je|`DS-!I=hd$L%(ef7iJ=ij~g{*TiaPZx{V&;B}n_4M^`&rg5(cCk47@%OVAKb`&j&0;Ypgowq0$b4+Y{_5fX*@pj^)@D4o4t3L==Oz=2ObY7(gE>Vw'
        'O-2HfU<L0Jp~%farjV>)Mu<qHH5B1RP4q^3KfAP1F1l5B0R&7%FTrrU93G^i!V)G4f|9r(CB^AD#Hb9>m?RuTZ#9omAaX5b(!?DI))k&e$VZx*h6o~omWd!x'
        'Ndm7J;|VK@6t5Oj$|1NT2)s4kX-9xK5hP$rnrh7~)4Rp!{rA@e*A8$+V^4Klk?rDlhe*bQlx;*60<-Rqck$IgBRMjxt6cf8D?$z@5Z349GNp#JF3W+3Lya?W'
        '2S~O9#QSQdGro0!Cq~o#2QB*B0eEN7Hzt24|3m3k?Lh6Ds*ufayxd@MNE@8ua&L?e)=lk;@kESH`v>>#Pw8V4cIj3tJWu&}Qn#T8vb%l_zkdO4yqMG'
    ),
    'solutions/I010/small_03.json': (
        'c-pO1JC7Vi5Y8?6Ka4g4>wNC_10rO}1W2&5$h_95r@Q)Y%<RlEGkbT&a$qcxfDjo-NXU->A`lr8f&UC=`~C&hGq<~Qcg|q7!ERM`J-_<u(e-OtHtTxVue;d?'
        '+3d4bUoKrW+Z*If@c?{Z9zlNOsx_bi*{4QOrI;Z?C~X**qv;%#bf1iWjt5JvtdWcpVU!eTKk9q~F_ylBx=#@wB_WD$4^J4kj4`7*N7sVty>so|(IKOPphjbS'
        '#i`n8KgmBG^ioQ$1y@FCqLq+I{dkNT!F6R(K|asRx`!6)!6)}d2V|cUCWJPe5W*-i^4v2Plz!YFeJr6rY(nZ1oH*ZSP?gKFc755@SrfD4%+(<qymzT<qts!s'
        'HJ}*2T)V35OX%=VHb3w15ws<CV{kI*#?qbSzNx#ub?7iZDw}F!LN-;eT-QNLr*GG=6}C+iQ;Hw;Su9T=Wb?fYvrI$HZqJXiA&oA(eFK|z>+XkHe+XF%OAJ%i'
        '2ibPu*?aWn{QVm~|2!+ZtZq>2+tfoeO6l*<Ce6iWmf>;<?@Z4(%T)zE<gsb<9!~OQ6QH_mbO`<n2ziHNDm~<FbDWT}9d`>|8B!IyXej+SrvnH!{TW2;s)%0|'
        'iOZrpIlt=dPA;wrsR&m^a8(o$c<a>)+EF!X9`8-YePPDi$CDL=wr$#rO2kL$dvuM+%a8L_)0N5eQa}5qg4WeO$tm0<dNR5R$j)bj8RYGHI?1wLt^2$?bWExQ'
        'Eusvw(o@GHP^r9?KxEX8TB}1e-bO8nVbT!FxYAC!0E7o!*dT2ne6~#t0kCsxm5qdGPK!bWCP-j9fKQtl4Ub%TFkTdt1GUm9F13x+MN5rw)_6j;Zo8(!wVHSi'
        'g^HX}>5UISqm|J)=2;XRfY5?)RS3yM%H1<%gI3HL3?*5V5d1FT7LH0do_IEe0L_d-da*8$09-Hyj0j2!FTJqHDFu;Sf_5$#7K&g}frSvv$5_mEixFVwcZcfN'
        'e}4V;*O&kN{qoJTCyT|~S3kUc{@t7J|2Tc|bg_8-?61>TPhbD`{PdS^7mKqWe?NQi)7j78EEaR5F|k+>nUAg5Up@Rk+wdRL+KdO+p=tZ`++<{dNns1XU``QE'
        'qmjTQSiw^wlxpf_^wA1tga|}hLy0rggu=+8m|fZ^7u>4900O2$A;EBISOHQ|VF{DO7J)b~CB^ADZ4lPMm?#{C!fGCZz)NB&Vma(Uu&(h&LO#;eG=vusw2TCS'
        'N+J}BF&?p^K$*}?DTm+=Ac)b0(~baf!b`xEG}W3}rgw{x{HN=JYX`WZAyFMyWV`tNA(HVRWgAhAz--d>F25RRBu9pIwW}WXrO)96{Q8_+rqmGERW<OiZ*V5='
        '0LgZMc&cVP<69SaVl>@<(4oH_fOiI|G5I_BA1b%%25R3_g>0tqW65xOmB8D+F+NzgO;L^~Vsx4w+`B)ek4f02TdnXs<>N`+h91c7`ZfIi3)G{SOa'
    ),
}

_COMPONENTS = {
    'generator.py': _define_generator,
    '_shared/source_paths.py': _define__shared_source_paths,
    'solver_code/solver.py': _define_solver_code_solver,
    'solver_code/solver_support.py': _define_solver_code_solver_support,
}

"""Explicit G_j and F_ji deadline expressions in the original single-market model (14)."""
import argparse
import base64
import json
import math
import os
from pathlib import Path
import time
import zlib
import numpy as np


def service_coefficients(data):
    n=data["N"];T=data["tau_m"];q=data["q"];m=data["m"]
    if m!=n*T or min(n,q,T)<1:raise ValueError("Batch shape")
    ma=np.asarray(data["mu_i_a"]);sa=np.asarray(data["sigma_i_a"])
    ms=np.asarray(data["mu_i_s"]).reshape(m,q);ss=np.asarray(data["sigma_i_s"]).reshape(m,q)
    speed=np.asarray(data["v_j"]);g=np.asarray([data["j_i"][str(j+1)] for j in range(n)])-1
    if (ma.shape!=(m*q,) or sa.shape!=ma.shape or speed.shape!=(m,) or
        g.shape!=(n,T) or np.any(np.sort(g.ravel())!=np.arange(m)) or
        np.any(np.sort(g//n,axis=1)!=np.arange(T)) or any(data["a_j"][str(j+1)]!=j//n for j in range(n,m))):
        raise ValueError("Source index sets")
    costs=data["beta"]*math.sqrt(q+1)/speed
    v=ms.sum(axis=1);sq=(ss**2).sum(axis=1);gs=data["gamma_s"];ga=data["gamma_a"]
    C=float((costs.sum()+v.sum()+gs*np.sqrt(np.sum(sq[g],axis=1)).sum())/(m*q))
    R=float((v.sum()+costs.sum())/(n*ma.sum()))
    K=float((sum(data["mu_k_top_N"])+data["gamma_k"]*math.sqrt(n)*data["sigma_k"])/n)
    A=[ma.reshape(m,q)[:,1:].sum(axis=1)+ga*np.sqrt((sa.reshape(m,q)[:,1:]**2).sum(axis=1))]
    B=[v+gs*np.sqrt(sq)+costs]
    def cumulative(x):return np.concatenate((np.zeros((1,n)),np.cumsum(x.reshape(T,n),axis=0)),axis=0)
    service=cumulative(v+costs);variances=cumulative(sq)
    arrivals=np.r_[0.,np.cumsum(ma)];arrival_variance=np.r_[0.,np.cumsum(sa*sa)]
    for lag in range(1,T):
        j=np.arange(lag*n,m)
        lower=(j+1-lag*n)*q;upper=j*q+1
        A.append(-(arrivals[upper]-arrivals[lower])+ga*np.sqrt(np.maximum(0,arrival_variance[upper]-arrival_variance[lower])))
        B.append(((service[lag+1:]-service[:T-lag])+gs*np.sqrt(np.maximum(0,variances[lag+1:]-variances[:T-lag]))).ravel())
    return C,R,K,np.concatenate(A),np.concatenate(B)


def build_service_batches(t,seed):
    rng=np.random.default_rng(seed);n=2;q=3;m=t*n
    d=dict(batch_service_layout="source-deadlines-le64-v1",q=q,N=n,tau_m=t,m=m,beta=float(rng.uniform(.35,.65)),
         gamma_a=float(rng.uniform(.15,.45)),gamma_s=float(rng.uniform(.2,.48)),gamma_k=float(rng.uniform(.18,.38)),
         sigma_k=float(rng.uniform(.08,.13)),c_T=float(rng.uniform(2.2,4.7)),v_j=rng.uniform(1.5,2.6,m).tolist(),
         mu_i_s=rng.uniform(.9,1.1,m*q).tolist(),sigma_i_s=rng.uniform(.03,.09,m*q).tolist(),
         mu_k_top_N=rng.uniform(.45,.85,n).tolist(),a_j={str(j+1):j//n for j in range(n,m)},seed=seed)
    allocation=np.array([rng.permutation(n)+r*n+1 for r in range(t)])
    d["j_i"]={str(j+1):allocation[:,j].tolist() for j in range(n)}
    service=sum(d["mu_i_s"])+sum(d["beta"]*math.sqrt(q+1)/u for u in d["v_j"])
    ma=rng.uniform(.94,1.06,m*q)*service/(n*m*q)
    d["mu_i_a"]=ma.tolist();d["sigma_i_a"]=(ma*rng.uniform(.06,.18,m*q)).tolist()
    C,R,K,A,B=service_coefficients(d);lo,hi=.60,.80
    d["epsilon"]=1-R*hi
    # Both ends of the planned interval are certified when a service coefficient is negative.
    d["alpha"]=float(np.maximum(A/lo+B,A/hi+B).max())+.01
    if not 0<d["epsilon"]<1:raise ValueError("Utilization calibration")
    return d


def pack_service(values):
    return base64.b64encode(zlib.compress(np.asarray(values,dtype="<f8").tobytes(),6)).decode("ascii")


def unpack_service(text,n):
    z=zlib.decompressobj();raw=z.decompress(base64.b64decode(text,validate=True),8*n+1)
    if len(raw)!=8*n or not z.eof or z.unused_data or z.unconsumed_tail:raise ValueError("Service-time vector length")
    v=np.frombuffer(raw,dtype="<f8")
    if not np.isfinite(v).all():raise ValueError("Nonfinite deadline variable")
    return v


def check_batch_service(data,answer):
    try:
        C,R,K,A,B=service_coefficients(data)
        packed=unpack_service(answer["batch_service_primal"],2+len(A));p,w=packed[:2];z=packed[2:]
        if not(0<p<=1 and w>0):raise ValueError("Original policy domain")
        err=max(0.,float(np.max(np.abs(z-(A/p+B)))),float(np.max(z-data["alpha"])),R*p-1+data["epsilon"],K-R*p*w)
        val=C*p*w+(1-p)*data["c_T"]
        return dict(passed=bool(err<=1e-7 and abs(val-answer["objective"])<=1e-7),max_violation=float(err),
                    P=float(p),w=float(w),objective_recomputed=float(val),checked_G=data["m"],checked_F=len(A)-data["m"])
    except (KeyError,TypeError,ValueError,OverflowError,zlib.error) as exc:return dict(passed=False,errors=[str(exc)])


def solve_batch_service(d,end):
    import gurobipy as gp
    from scipy.sparse import coo_matrix
    C,R,K,A,B=service_coefficients(d);s=len(A);indices=np.arange(s,dtype=np.int32)
    # Column ordering is x=1/P, w, all G, then all F by increasing lag and batch number.
    matrix=coo_matrix((np.r_[-A,np.ones(s)],(np.tile(indices,2),np.r_[np.zeros(s,dtype=np.int32),indices+2])),
                      shape=(s,s+2)).tocsr()
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag",0);env.start()
        with gp.Model("source_P0004_explicit_batch_deadlines",env=env) as model:
            model.Params.Threads=2;model.Params.FeasibilityTol=1e-9
            v=model.addMVar(s+2,lb=np.r_[1.,0.,np.full(s,-gp.GRB.INFINITY)],ub=np.r_[gp.GRB.INFINITY,gp.GRB.INFINITY,np.full(s,d["alpha"])])
            model.addMConstr(matrix,v,"=",B)
            model.addConstr((1-d["epsilon"])*v[0]>=R);model.addConstr(v[1]>=K/R*v[0])
            # With K,C,c_T>0 the smallest admissible w at every x is Kx/R.
            # The original objective then strictly increases in x. Minimizing w has exactly the same optimizers.
            model.setObjective(v[1],gp.GRB.MINIMIZE);model.Params.TimeLimit=max(.001,end-time.monotonic());model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise ValueError("Explicit deadline LP status "+str(model.Status))
            point=v.X;point[0]=1/point[0];p,w=point[:2];obj=float(C*p*w+(1-p)*d["c_T"])
            native=dict(variables=model.NumVars,constraints=model.NumConstrs,nonzeros=model.NumNZs,
                        primary_decisions=2,batch_service_variables=s,deadline_upper_bounds=s,
                        scope="Full presolve-input LP. Each G and F is a separate column with one defining equality and its original deadline as an upper bound.")
            assert native["variables"]==s+2
            result=dict(status="optimal",objective=obj,best_bound=float(C*K/R+(1-(1-d["epsilon"])/R)*d["c_T"]),
                batch_service_primal=pack_service(point),solver_metadata=dict(source_variables=s+2,source_constraints=model.NumConstrs,
                    reduced_model=native,solver_seconds=model.Runtime,raw_status=model.Status))
    if abs(result["best_bound"]-obj)>1e-7:raise ValueError("Scalar participation and utilization bound")
    return result


def run_batch_service():
    parser=argparse.ArgumentParser();parser.add_argument("--batch-service",action="store_true");parser.add_argument("--scale",choices=["large"],default="large")
    parser.add_argument("--size",type=int,required=True);parser.add_argument("--time-limit",type=float,default=3600);parser.add_argument("--seed",type=int,required=True);parser.add_argument("--out",type=Path,required=True)
    a=parser.parse_args()
    if not 0<a.time_limit<=3600:raise ValueError("Invalid solve budget")
    end=min(time.monotonic()+a.time_limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    d=build_service_batches(a.size,a.seed);out=solve_batch_service(d,end);out["validation"]=check_batch_service(d,out)
    if not out["validation"]["passed"] or time.monotonic()>=end:raise ValueError(out["validation"])
    a.out.mkdir(parents=True,exist_ok=True)
    for name,res in (("instance",d),("solution",out)):
        (a.out/(name+".json")).write_text(json.dumps(res,separators=(",",":"),allow_nan=False),encoding="utf8")


if __name__ == '__main__' and '--batch-service' in _sys.argv:
    run_batch_service()
    raise SystemExit(0)

if __name__ == '__main__':
    _key = 'generator.py'
    if len(_sys.argv) > 2 and _sys.argv[1] == '--_component':
        _key = _sys.argv[2]
        _sys.argv = [str(_SCRIPT)] + _sys.argv[3:]
    _load_component(_key, '__main__')
