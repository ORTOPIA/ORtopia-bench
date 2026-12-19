#!/usr/bin/env python3
"""P0039: generate instances, solve them, and check feasibility.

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
_PROBLEM_ID = 'P0039'
_SOURCE_MANIFEST = {'id': 'P0039', 'solver': 'solver_code/solver.py'}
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
    global Path, __doc__, generate, math, problem_id, problem_root, run, solver_path, sys
    from pathlib import Path
    import sys
    pass
    from source_paths import problem_root, problem_id, solver_path
    __doc__ = """Zone-indexed drone retail network with a binding spatial coverage limit."""
    import math
    from pathlib import Path
    import sys
    sys.dont_write_bytecode = True
    from native_batch_runtime import run

    def generate(rng, size):
        if not 1 <= size <= 100000:
            raise ValueError("Zone count must be 1..100000")
        rate, margin = rng.uniform(.8,2.8),rng.uniform(1.5,4.5)
        speed = rng.uniform(.8,1.8)
        n = rng.uniform(3,14)
        beta = math.pi/n
        # Radius is fixed by the model. Calibrate the two marginal costs to the
        # chosen operating point instead of changing the physical coverage limit.
        h=sum(i**-.5 for i in range(1,size+1))
        hm=sum(i**.5 for i in range(1,size+1))
        a=2*rate*margin*h/math.sqrt(size)
        z=beta*speed**2
        alpha=a*size**1.5/(10*rate*(2*hm-h)*z)
        k=3*((4*a/5)*(math.pi*z)**.25)/(8*n**1.25)
        return {"M":size,"lambda":rate,"m":margin,"alpha":alpha,"k":k},dict(n=n,beta=beta,omega=speed),dict(
            coverage_product=n*beta, physical_limit=math.pi, increased_beta_violates=(n*(beta*1.02)>math.pi),
            model_structure="three continuous decisions; scale varies the actual number of delivery-time zones, not the number of decision variables")

    if __name__=="__main__":
        run("P0039",{"small":8,"medium":40,"large":200},generate,"number of delivery-time zones per service arc")


# ========================================================================
# _shared/native_batch_runtime.py: complete in-file implementation
# ========================================================================
def _define__shared_native_batch_runtime():
    global Path, __doc__, argparse, file_json, hashlib, importlib, json, os, problem_id, problem_root
    global random, run, solver_path, subprocess, sys, tempfile
    from source_paths import problem_root, problem_id, solver_path
    __doc__ = """CLI for the P0048, P0075 and P0164 generators using the checked native solver."""
    import argparse
    import hashlib
    import importlib.util
    import json
    import os
    from pathlib import Path
    import random
    import sys
    import tempfile
    import subprocess

    def file_json(path, value):
        with path.open("w", encoding="utf-8") as fh:
            json.dump(value, fh, ensure_ascii=False, indent=2, allow_nan=False)

    def run(pid, sizes, generate, size_name):
        parser = argparse.ArgumentParser(description=f"Generate and solve {pid} benchmark instances.")
        parser.add_argument("--scale", choices=list(sizes))
        parser.add_argument("--size", type=int, help=size_name)
        parser.add_argument("--seed", type=int, default=20261112)
        parser.add_argument("--out", type=Path, help="Fresh output directory for one case, or a batch parent")
        args = parser.parse_args()
        if args.size is not None and not args.scale:
            parser.error("--size requires --scale")
        destination = args.out or problem_root(pid) / "data_instances/generated"
        entry = solver_path(pid)
        pass
        spec = _inline_spec("native_solver", entry)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        levels = ["small"] * 3 + ["medium"] * 4 + ["large"] * 3
        if args.scale:
            levels = [args.scale]
        for i, scale in enumerate(levels):
            seed = args.seed if args.scale else args.seed + int(pid[1:]) * 100 + i
            size = args.size or sizes[scale]
            folder = destination if args.scale and args.out else destination / (f"{scale}-{seed}" if args.scale else f"I{i+1:03}")
            if folder.exists():
                raise FileExistsError(f"Choose a fresh output location: {folder}")
            args_for_generator = (random.Random(seed), size, module) if pid=="P0364" else (random.Random(seed), size)
            data, witness, audit = generate(*args_for_generator)
            if pid in ("P0209","P0197"):
                data["metadata"].update(seed=seed, size=scale, instance_id=f"{pid}-{scale}-{seed}")
            if pid in ("P0197","P0435"):
                model = module.build(data)[1 if pid=="P0197" else 0]
                model.Params.OutputFlag = 0
                module.checked_optimize(model)
                if not model.SolCount:
                    raise ValueError(f"Native solve returned no incumbent for {pid}")
                result = dict(status=module.status_name(model.Status),objective_value=model.ObjVal,
                              decision_values={v.VarName:v.X for v in model.getVars()},
                              validation=model._full_constraint_validation, best_bound=model.ObjBound)
                model.dispose()
            elif pid == "P0429":
                with tempfile.TemporaryDirectory() as invocation:
                    input_path = Path(invocation) / "instance.json"
                    output_path = Path(invocation) / "solution.json"
                    file_json(input_path, data)
                    _inline_subprocess_run([sys.executable, str(entry), "--instance", str(input_path), "--output", str(output_path), "--time-limit", "120"], check=True)
                    result = json.loads(output_path.read_text(encoding="utf-8"))
            elif pid in ("P0414","P0213","P0353","P0363","P0183"):
                result = module.solve(data,120)
            elif pid=="P0360":
                result = module.solve(data,1.5)
            elif pid=="P0364":
                result = module.solve(data,60)
                if len(result["scenarios"])==1 and result["validation"]["passed"]:
                    result["objective_value"] = result["scenarios"][0]["objective"]
                    result["status"] = "feasible_policy_evaluated"
            else:
                result = module.solve(data)
            if "objective_value" not in result and "objective" in result:
                result["objective_value"] = result["objective"]
            if result.get("objective_value") is None or not (result.get("verification") or result.get("validation") or {}).get("passed"):
                raise RuntimeError(f"Failed native solve: {str(result)[:1500]}")
            check = result.get("full_constraint_validation") or result.get("validation") or result.get("verification", {}).get("coded_model")
            if not check or not check.get("passed"):
                raise RuntimeError(f"Missing full constraint check: {str(check)[:500]}")
            audit.update(problem=pid, scale=scale, seed=seed, size=size, size_parameter=size_name,
                         generator_sha256=hashlib.sha256(_SCRIPT.read_bytes()).hexdigest(),
                         full_constraint_check_passed=True, solver_status=result["status"])
            folder.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=folder.parent) as temp:
                stage = Path(temp) / "case"
                stage.mkdir()
                for name, content in (("instance", data), ("witness", witness), ("audit", audit), ("solution", result)):
                    file_json(stage / f"{name}.json", content)
                os.rename(stage, folder)
            print(f"{pid} {folder.name} {scale} {result['status']} {result['objective_value']}", flush=True)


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
    global check_solution, cli, math, number, solve

    import math
    from solver_support import cli, number

    def check_solution(data, result, tolerance=1e-7):
        """Check every constraint of the continuous P^M, including n=0."""
        try:
            n, omega, beta = (float(result["solution"][key]) for key in ("n", "omega", "beta"))
            if not all(math.isfinite(v) for v in (n, omega, beta)):
                raise ValueError("All decision values must be finite")
            violations = {"coverage": max(0.0, n*beta-math.pi),
                          "n_nonnegative": max(0.0, -n),
                          "omega_nonnegative": max(0.0, -omega),
                          "beta_nonnegative": max(0.0, -beta)}
            if not all(math.isfinite(v) for v in violations.values()):
                raise ValueError("Nonfinite constraint residual")
            return {"passed": max(violations.values()) <= tolerance,
                    "scope": "all_P_M_constraints", "tolerance": tolerance,
                    "constraint_violations": violations, "maximum_violation": max(violations.values()),
                    "continuous_n": True, "zero_activity_boundary_checked": n == 0}
        except (KeyError, TypeError, ValueError, OverflowError) as exc:
            return {"passed": False, "scope": "all_P_M_constraints", "error": str(exc)}

    def solve(data):
        forbidden=[k for k in data if k=="varepsilon" or k.endswith("_lower_bound") or k.endswith("_upper_bound")]
        if forbidden:raise ValueError("Appendix parameters are not part of P^M: "+str(forbidden))
        M=number(data["M"],"M",1,integer=True)
        lam=number(data["lambda"],"lambda",0,strict=True)
        m,alpha,k=[number(data[name],name,0) for name in ("m","alpha","k")]
        if m==0:
            result = {"status":"Optimal","objective_value":0,"solution":{"n":0,"omega":0,"beta":0},
                      "verification":{"proof":"All objective terms are nonpositive and n=0 attains zero"}}
            result["validation"] = check_solution(data, result)
            result["verification"].update(result["validation"])
            return result
        if alpha==0 or k==0:
            return {"status":"Unbounded","objective_value":None,"reason":"Positive revenue with zero speed cost or zero network cost"}
        h=sum(i**-0.5 for i in range(1,M+1));hm=sum(i**0.5 for i in range(1,M+1))
        A=2*lam*m*h/math.sqrt(M)
        B=2*lam*alpha*(2*hm-h)/M**1.5
        z=A/(5*B)
        H=(4*A/5)*(math.pi*z)**0.25
        n=(3*H/(8*k))**0.8
        beta=math.pi/n
        omega=math.sqrt(z/beta)
        revenue=2*n*lam*m*h*math.sqrt(beta*omega/M)
        delivery=2*n*lam*alpha*math.sqrt(omega**5*beta**3/M**3)*(2*hm-h)
        profit=revenue-delivery-k*n*n
        reduced=H*n**0.75-k*n*n
        result = {"status":"Optimal","objective_value":profit,"solution":{"n":n,"omega":omega,"beta":beta},
            "promised_times":{str(i):i*beta/(M*omega) for i in range(1,M+1)},
            "method":"exact analytic optimization of the selected continuous P^M",
            "verification":{"passed":abs(profit-reduced)<=1e-7*max(1,abs(profit)),
                "objective_recomputed":reduced,"coverage_violation":max(0,n*beta-math.pi),
                "proof":"Set z=beta*omega^2. Optimize z^(1/4)(A-Bz), giving z=A/(5B); coverage is tight, leaving H*n^(3/4)-k*n^2 with a unique positive global maximum."}}
        result["validation"] = check_solution(data, result)
        result["verification"]["passed"] = result["verification"]["passed"] and result["validation"]["passed"]
        return result

    if __name__=="__main__":cli(solve)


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
        'c-m!<%WA_g5JmTa{DaWiHIj=T=|2Pt-B*mQsV%C9k(4wL^6!=HHqHaIxpVH^(ad?fA%rR$BG?Xv1%vdBPz}CE!CC#fquFfHU|I=@@w{ZarDl>Wa^4h+1U(Lu'
        'gXML@m(uqvd0j1XKQ$EW->!OV&_-b}f`mBro+p%`N8^qt1&kwFsZL@9pZ*rnht-vQNANfXrJbE8u_n7BE42GTFIso7a;C*CJf!3ma#rPR#m-<4PyMWXblitj'
        '<!wfrwt9}>4~F}MA}<$w$*zZhFfT_xP-7QS5(CP<L_9_E{<$Xu1Y%Le0X_LU1+mT(@KJrKPJt$KdZ1I{WxGl57h$`Jdj'
    ),
    'instances/I002/large_02.json': (
        'c-m!<%WA_g5JmTa{DaWiHIj+!wEqw&bYC&Hr;ex|MpDv1$iG*X+c*!<=FYiuM>FU3iV&)7h+sRE77WriLN)jSC1;J;(jr?ln6`(+cqy9ATr){lWyN1-33}X5'
        '4pufo%%$%v`KF%bZfdC5zg-R1ppDXCgdXD5d!A5&9*sL<FJT<f_Ua@@@ab<6eOO${cLa}PP}<o%iEWE3vQoPr^s;pa+h<zc!b3`4AZK;S7VHcT@YK)5qvJlL'
        '7PlE~+UhxiKN#*4s#47OQd|!KAumTiP-7RdCkB*#iFk_S{c}h55Qs$;_vp#rDTsBRfRE}+bqX}e>48p(m-Q;WUuCd~eE'
    ),
    'instances/I003/large_03.json': (
        'c-m!<%WA_g5JmTa{Dbg1HIj<$w*L?)bYC&HrjCdnMpDv1$iG*X+By%==FYiuM>FU3ijYd#5Wx;8EEufbNTtD#C>ZU!uG(aa2GdJOjMWWmOU)$7YfgEQpr_sJ'
        'pmo>2l+r#+_WE4pc5dMG&#p#m&_-b}f`mBto@bPxN8^qt1xyoKsZL@7pZ*rnhsBkANANfWrJc=_XqlUl7218H7ri@JnJK@9hm^cPM%$V$*clw*p`SMQj@yv7'
        'xz6a*R*w<v&TyN+>!#q#=Kl~7@^aM&Y8)a;VnErah^I*2KeuEDfml>=ho1bNf>`GX_^7_rpg@zH9;!L<vR<Y416-7ecm'
    ),
    'instances/I004/medium_01.json': (
        'c-m!<O>ToQ5QX=VatF(6iVOi#dWT4ry010hX|Q4&WScZnl)KlMG~`F}=FRu!jc3m56(Lj_=fSkd4QQkvglZIW)I4Lwrlv{sDA0|70JF5n>ba(a%u`lhC8(jB'
        '94y^#s=0KCGTWB3+)e#C`?t%z(P%u^=s|#=de0LI(4y{-C^!rQ8X-@702@B%(YnPId`GZ2IH`IQC$abBh74EzFIwL8qY;tj_izl!3#_V?EwtCThnIF%K06*W'
        '3U;5-gr#01vM0l1LY|g0z9hFhfQ!4)FI3oi6hwnGZyryce17jp2aXt&zC%l{mmsFM1gw`ovX!7nOm}ojysTH@{Q=g2iNO'
    ),
    'instances/I005/medium_02.json': (
        'c-m!<%WA_g5JmTa{DaWiHL|gskbejix~~{p(?nDcBgttX<ligHZJY;abLZT-qnXQkMF>?kM6f*y3kK<qP=iv9MpUffTUum~2GdDMuqqo~%{7x`U9z^FCFtQe'
        'Ias;jd@g-wS#6qG?x+5m{oB>S8njUuj36OSy_X3k=+U?nN&&-wR;sfYz^Bhe^kH!&-w8YpL1}06B(^PX$O`R#(2LHER%Tk?!!ac<ux(4WP-pM}FYSy!J03F{'
        'cAwFurCuYdC&ObxUGf=Ui`yL_<lX28YV0FQVnErqi04S&KlkJafml@Wh@Sjif>`GX_^7^AuRxQW9_W;KU9Zyn1;<T^xB'
    ),
    'instances/I006/medium_03.json': (
        'c-m!<-D<-y42ACteFx*~EI3)3jJ-o)u=^P$)><=L4z|-3O5c4>(lz}7-$>s%$C6I#6=Pgeh(H}m0*m~eaf?b1Ru-aa8lFuW1GZI=V3AjKJ@;%X%UqPrT!QKM'
        'qeA3O`8v0Lrm`$9hVAGt#lKwd$Rb5)F@l0PdQT%t(4%z+R1*3gN$I2P!KdLO`mm^y?f@S9ppB#HC-IhD5lQ2I(aY8iq~<wp;gFISSl78&sI$0(C%f1@D(*8X'
        'ahuVmrJf^-2f=+pnQvx%&aQWWFzv=a(O?%*F$<brA|50A_}a2P1V*Ui9zDBUf|2tKeAM5%(_q+?9{8AeUa!*o1Hs6Nv;'
    ),
    'instances/I007/medium_04.json': (
        'c-m!<%WA_g5JmTa{DaUsHL`2FasMGu=)PiXO=A%~j3lRlkbkc%r*$5n&7E`SYG%&s6(Lj_AHa0T4QQnAglZIW)I4WpQ`1fIDA28d2=nZ<+RindWV5Yj32Nvk'
        '2g}~dYw3_=-ZZn^O$`P6v&+5FXad(5KtPy!&l8H!p|(d99EJgnkS9KXi^BzUesM+L5gZO)Dr?eDY@RG3!<GF($6GrZk!W!X$C$jpy3W`_t;Rh(wX^Ecai3AL'
        '+l)3Y^&F8u8155_teWv<^M42MX*c?b3cG-UXprV5;3<%guN~>Z6N57J=*aaF#8^kb1^F#I35uk2Pp8DodKKR<@kEKy'
    ),
    'instances/I008/small_01.json': (
        'c-m!<(Q3mm3`O4y{RiXcEI4U1mi<Fvu=g1y)*4e=4z}ABO8<RM(luQQez`hV*OD&l6=Pgeh(Ik$0*m~e@nFFiS%{*lc{W-M*hWEOMPAm`RI{V3%VLsX`fhND'
        '{8enG(qWWkd284uxfOqIy(fzlrNsye;?Q~-P=X$<JE4-$_ee^gWe+}$7SV^<m3$}g*avMKjUS1(?2bqp_k&(G?nr7H;}ITH@(efIT+Gy2+{075sFsfZ8Krp4'
        'Xwp*85yir=NXV-RU$griAdI{5Pc+y@RLp{=mx$-cKE8IWgTM%N?9j8@B^Wu+z(@V9TMdSd>46W4*YzsBUy9C&5&'
    ),
    'instances/I009/small_02.json': (
        'c-m!<O>V+45QX<h+`;lXjhqw;?H!ORbzf@|Pl;7~9NC5<A?{wsp@as>o9FM%o1gP?!5G&RB2bHxz#@NRJXkPBR-)Q$d66v!Y@;Bts;tG!_-C_xtv90t(|3bI'
        'lvn<pMO}|-m()u9S@oVQQj``WD2PMdc|ZwzwC;#XLf<1PeUd%+G*?6)CRg$u!DAn^ag_UrZE-^+jr&0_8+RZzPH_(pDS3j=t5QtVS=_@zxmeE~|1)ZFpV6eH'
        '9wVxmVU|#?M|>%6cYu(0;~!|Sji{IfO-~U|k-dNJSO<X->e!)Y*Gn*Ro`H}0OSc*f%jtm+iI?Rfy<b$|h<N'
    ),
    'instances/I010/small_03.json': (
        'c-m!<%WA_g5JmTa{DaUsHInN*+J6WXx~~{p(^y0gBPnSh<liexZJj!x&DFVc=W$&w2%*Y`2)09E!61DlG#JoYaK>M@bd@a{Oe-NVUe&xQe<sUaT^9*@=tl>u'
        'HrrkKI%Zk(O_BQ~8}{o~2W!wqVK9P(IF?>Vl%PlB&L{;816rvrVgR2;i|E7TO1?9A9D>r$=0>cv&BzMvzR-)-ovbWl+{05!p5Sv+v57i^2Y4uF>$&59M$PUs'
        '+O*VT1fLmZ3Dvsb+v@KQ5b|#H9W{0lB{87vQ^ZRoZy$ToLm(Da?9r2-OAzZk0Uy<;>J(^_(*qq7Z_7n`-;x%I7X'
    ),
    'solutions/I001/large_01.json': (
        'c-pO+O^;;RQHJ-H{2x-anz4F%&i4n1g}q{9c_fyUCw24Y&F-|bGK<Qr_RLsb7)xxh5Ic~NkUti%0<lA4;XlKSXZ{6GWZk&uRN+QQAX%PPpU4yEyb<w6yyx~$'
        'zx}P%>gIeIE|2G%KU&@V;Qq3|8xA+Gu77{p{Ae04`*+j&-EerEFo@}OwXviUO!6_<^kjHG9Ud?H(-DiG%3ttT@@MN`S68DA-uqB<3i;K%db*q53}W%R6kmKU'
        '*?1o#o2tcTx`=^!?OcrV>tK9M)|M;=KYQ|f|8Tn7pQr7bQ%~p4yS@I@7!yOVB?aqp4jg;g-pvNqaDeOzPVnJVQUk9B$+K1+r*t8iP}CsI2F~V`Lrl?{T0{1W'
        'i>L<Knd%*PD>?XJ7lSk#c*l=z2|1-uv0YHgYEak!*QEv*OkR#q=JntOA?rCy#im`NszCw$oU@fX78`Wkn%Uq5OfD`Kie#)MnTVl@j!4<XK#@!l|31~|T`j@Z'
        '#XynFCWqiW7@O=}S#D_+$(%R?*UzPdV&ifPt4J1`TqX%B|HWB5q#{WgrCJ<e@->&bAZ-=N>OeYGW3$aJHxG(r&77Z9a1zSo7NqTrq$N!&d0zrib)kjI88vvG'
        'Ps<tI45YREv|55xWDCE<!Z|gl*;(1hnvkt=i@^+}<qjMzhw2LfPYcp+29iVof$S?WspNb!h-$z(VeqzkfH3VAGmth|vMnUy#7Sdrhs<h_$Vl&PAY=KzW-udZ'
        '$r7$nW6Y^0-;&-bk};Erq*az%+68H^Kt8X#1xK$qrjjI8$Ol8sw4C;eW2V$<ijJ(PIBS)yIP%w|8CY@_plU7@#}dhCiqBKFF)o4d3S$Mu=(v5hjv{S$P#9~h'
        'h7cBtr$*N@+RrdLLLs$DCZuc{NWSQL%GDH~3I!T!OK3l%=qxGZGKnjxP||Y7VAS9_J1y%ojQpH}Am0fWfm)WGE|(aKt5mI=AT5~^W)MkWSQY@uMzYDb0|Ygw'
        'R6XZNM2SBvaSAhv;3qwxL}4D_YCFs*x(GvxgF*-KWb9&~C`yt+9-M^AEDJRSMKM|NO}@zyQ{&H|D5eBJKG15aK;0-@QG7w+%O#@1m@~Wq#YGaTxYlQ)0ttu!'
        '?1NxU*(_&>3MBPLbK{caVrf+$6-TN)nMC2kt{Ars6i3nnC`bnGE5}(3W*q4t5U{V-MqgcO^ciOyJ*-0tk?9bv1avVdY7p@cK?Mn=U$Q06IKme2Z!NSV;n&va'
        'jIQ^MZi!QxL4;1K{F1^XA~h{2C#MFG8o`DZB+_mF8ABon`3A`Yxxum=bQ#K(MrzrClwH<m1m)O{YA7%pCv5H&Kz@~2bAbSoOUt_Am#zZ>oFj&|v1U^IC{${Q'
        'Fp}xEl|oYda-<fL<Ma?qT^wY^@A(|i`d3y2OX3RLgG?k=ON6rmSS?$_3G|q1S`*I-AXF3+ori*>pD#I<X9NSe#V<n)3>^G<S&zETPb;T{SSf@hiSvvgs6~kk'
        'KyZn=G^U(&y&5@wE)sx7*?9(#YXeMxScM6?49isws!#~MP1;gi9F!Tsmy^=6J_AVZ01Qm&gOJU#e{s6b<N+s=!%{@c@{C`IQaH4A>8+vl)uQ-CvO6(9XD<M>'
        '=3f**DZdgTErU?DK~M368H{XQWi_=5DGFfrLE=l13)XF20c5sfb`RvR6~bB86~DrgG%YV(yUjmU@p~~yE*Vx8K>D2Frw|2<Y8D4|1~AH?$ggXLW$4~*1Fr_e'
        'j&?&wFid-GeTFa!eMR~b(;h8r2|<mzE@Od&-$VOh$$&aT$WOU?<$OZszIFYY)qq*S6eq=!oNEqd2qR*K)F((XJrStIpsE2)f)Zh#Cfcp1S~G+AK1~AsszHTk'
        'nNO>5d8*yKt}sSvHpJKnSH;vhQ5>0>XnWF-sKwAZQ6OO$j+&~Zb8`JT70OI8M-)vEENvUujbfQOJzNTHT}R4hpjZ|M;|A^^d{=u5MU#H#gl@8Q-j32RpDk#Y'
        '43N-;%z-WCt%{cy%EYuSRJ?FBN=LY_$OPY}dKE9E9IToPsv?)ztDhN7h6|V%euqF3BYI~s!^wC9^)hC~Bx1M8A5||D1O-ETx<XO99cDDSB&^H8TckAG9As6!'
        'BuKHM3S5=$5W8#4U@}_}v6@6_!2_L(ss@=u6dcLS-001!e0eV7+7VQ}z+L#JzXj>S9n`8`QbKlQhJ#orlum)EdPy<_k#lf}a9~?k9N|wHQ5X|s@a;S(jzxxY'
        '+M6UyX%uHwyztj-0(}S%`EFfdWP71$#ywoPme#6Wl5}w403QXbZig90Ml5KU5QW@_L8Z%kg|2EB<N^_9k1R7|8_KO}myBO0$zFs98p&DJE?LHP#w4o3$l%-z'
        'f*M?35~v;7%C}Td@j|13h|zXZRoQheW*9SLRE23RLl<n=xyWh|VPcO!kXfU4E@m8a6fy6F%s5BsTquqa79<*Q2t#l8AfP}#e-LOMRJ~+rq)woe(&_S5^$YHa'
        'MV9(Cod~rmU)UNKQD$b^O;^?`Ut|)&0SZuN8q@8dIF>5;KtT)nw6a(ABGZx;^&<+ybo{33B{K&_8K$y~WU2Eo!&vAjIA<)8-0xmqRK9R7XgCuGk*Q4|S(Ps@'
        '-c4FUt9(H`!oq<}snRhTjw)X$6D!4prskNnb1?&X%~z7eG8)qQ8jz}Aka$##gq)hF9lNQ15s+mjs>0EsD=XD6<NzFu8W;Ac9lNQ15#=VcUy<GxeCI-uq*V|&'
        'WC|%$ZRbLfOrp}gJXoMGO!vT~NIrjHYA#g6l&cPf&A2C_X!)QT26iWrDq}vAQt9|jMGSoif+L-z8+9X`RT)#H5z?F4fb8qm6-b%wh3BQ0`HtUI$5bO7ivED0'
        'b^U9g3YjWTCS)reB6KOQGNxK#H!BQc<pri0R5hRnMUgY|?9p_PRUz}fXE@a{#2E(8={gF#_H1lb$ROikV0cB|PP#W&t4gLK(oqZi$H>UnibkajJrq{)GNF*%'
        'rUgp13@0b2833;xzZ;KK%v2dy3ON&G5bfwq)r?HgXbC0~>1U~Pp+KSoqbRa0g1me1R5>HB-q#n4BF{q|zp0*i@m|?nsGy;X!=FJ~&K2`!ph#9xU6i*2>0~+='
        'iX_~_1+J=$nY(lGgd_lqo)Q+L6~#8O+ga3LAl(+l0)qfX=OWDp5F|Gwl8o#f&CjZab$N?L5W^3qpWkL#!$>5GH%OpJypG^zU4ub^)(8h#LAz?{FbkWP@4DT?'
        'uT=x6N#s2PR;^vx&B_MOl02wZo?w_^Iv0L60N_k8Qj)jf_WWS00vYMXl({q=*S)FQsz4G4q!l7dUh{nCLV--o9Fh6Whz98<_Nqu`CvywcD^D=pJYE$^(Im7Q'
        '<_C(rb}kf2c?~3U<r$&2`OO&x@;%>EoKYaF2**^Q2wb&iDrXc(CVdE;$wCJD?)7?>HVppE(1=&28z*Gk3}zs)fP^`OkqNAOd!CgI2J))ODXx=t?Oe=2l92F@'
        'hy~GrrE`(h05K3n=t(EYor@Vrd25u}4p9SZ#m+@l0|-<euanendx~(gu6h55f?3vJK#LGHS_SL&onTfqB9y5HvPar?H^DipKvGh0azrc(q}{g)1v1gi={Gn5'
        'uJ*F(tOA*#Ve&PLBH^UXK!HRX2AO@Ld}@fD3k4De6)i2PkG$$!D3A~bT0IMsakb8c0$Huluf&1Lz0GjWDUi=UsMziU;@xz4d)msE&*`&aysU=faQOVPA6F;&'
        '5W4?jkguAn({6QnJFU*sVHz*fb~T=km;Lea^mtx<^6B^IkEQRXhy89p4lllg-Vf*VBpxmgkJIw`bNR6PFpa0X`^U@G<mK1Z)|$r?+YfK1^}GG)pe~HA-anj9'
        'JGsQ4O_$Xde<GhwzjOV<`l)-p`oYsprqvgpeqcWiAAa!NkG}WChp$#|_V4z`H<*9-;}7EZKK$dA`dIDHtIPh)+smufVH&PRfBK!{ryqEJ{Lzp3lUw~{e|fta'
        'R*%R1Up!8$`_p+Zms!0zoHoN@bvJyrzk9rUebWK`ZaD0>|0`_H<LO>LHQx+}!}^o;_t&6(zB~;3<K=v#MwiopvmQq=w9`lJrL7q^sJais9h6Vq?bY)4$Mx}a'
        'JOY|r<>lfP&Hu?jF#qrCPs=~k!_B}v58|@RO-rlw@dYSfOb@5^AStuIe7@eC9*^7M;q&$Qb{c<tMQ}G9&QphXhl3>8VG?)ihsPfN{gK35pWhDdI%1>C21su^'
        '_^~kQZ?|PT4HWl|(%+S7YjzCio6T-#w|3anfi~f;Zwd5edClIm=uDq=+h#Lv$mXGL%(Sz^Gz@8=N3*~6+aby`>~@<bc{FFvDs~KEDx0)3yAk@^?3QiMrvstu'
        'b{=!sOj|e6QcKtwpSHnnD4i+oqP()YxT(9a@xv}nAx(qbLPcX33#_zplU;UxnBMKDpL9FdF{RzO&3-Z)X;!|DyJ>XAkHc;(@`ySbyBoq7H{2-5*VvH(YBU@^'
        '4V&#vi|KZ1`?f6n>fiqI>wo&~fBwgBfB&nW-`;-xyTASV*T4Mz-~8*Bzxl=O?N`70_b-3<i?9Cq*I)kQU*Fz-^LPL9&2Rqxn}7JL+uKhVe(LS5iR&jQUf+NI'
        '{|UqY@mLz3$NT%!!(~2O+_|lzJ#8kpi-SCi?@F9poNDk}raBsg9pi4?F>aI)w(^>1&44Q3Zc5y2ZeEnoupRC%&yxV+M;VWsi4+=&+ipc6?ZQac+iga=1CFvK'
        'spGUIdCQh|F%i6p`%kpOB?%sn^3O=-qI&LPH|4l96H(ty8zut3<3?L#p6JbiA!9oQMAK%-gPDxv#WWT92qy0^xfO=&e}IlDJBa_d6>1VGvlzU6n1<`$F75nC'
        'V)or=eR^1Hn_5qwO{4zHo1QOrkC3O7;nFysQe1A+$N1xCJn>}u`bTH>`vZh}1!nyRNqagB_ww&>+O6ojj@qWC$&UE!U!}Zxd^m0P>pM#0@U*G?;Lm^9(?{p_'
        'Zn(dv39X+R?Be=LcHjOM|NAdbb(X{'
    ),
    'solutions/I002/large_02.json': (
        'c-pO+O^<9>b%y6i{D)GHY;@h;-yexGfDsdfC5CBSI(6#Qy#>`(O;`2BzQ_ZD!~_&&1`-m&W{`{$F+<9LKNB1KU*uWUwa(t%aHB{7HoEj)y+7W)*1O(!pZk-q'
        'e{He2I-Z8p!}01L7FXZBJ8f@=-PMcp&kw5~Oyg<$dRo37b`KK)*<J_Zvo*fjU`mOPfycw{;j}&MiTH{9fFH@9ZN9eNn3A)1KJu@7aTz__PA>-{+_eoZl@xPy'
        'xzwCAU^Sg&++5q@eNDC)<ASl?W(oM@aoM~3!|nDst(R<iI(CcO^RF6Xe5odSn{qAeJ9(YnX+X}!n&f?~shI5M_5CHl^1C+H$bqA?rc@0G8W3Z0))7^GvLRXx'
        'h#F8sbSV~Jt24IP8H02QaNY-RD|@LXIGeKuWDUrKWJY2s#l@iG<udNAb-_huDcQMd=2KP;h{lFoqO~O^-wtVw20Vqy%}ZECGPqo03597~Xv2zQNL->XpixW-'
        'KF$G(V>B_R$_9L{F60>{t2o9GQV#qo0HkQj9H2OYV9Yf~OO{CV9H2NR=R%1lk!~Tdk9JH2G9~MQr^J|DNwx(jk{PgT%v?$4O5=Q0R*}qJE|EL6sdD5w8=NBf'
        'ET3i|oB~;FmZT!xQwlBLog&HR&Xd=eLYYx;iessvILGcuW>@@-f>Ru;qzVXen-(bMafPvx<la?VYvTVjklY1E4rik;&L`3>)X+*MYd|z|PmzB>Ah$gh4Jg&K'
        '_iQA{G??85MbcH$*cK|wXVXf?8x43`bn_Daf}(XM8Srr?lUUZxoAgctLZ|@ka|{JM+Y(*_3e^%r3_fJ4uPt!_(s~CYai5l=mI9muq6P@S33jU?ST`f>705u&'
        '3QLA8#cAeL@Csz`HPl35$H28Uq`d-3u?6EuSSXNdZF^K8DHcyo#>hc)u=5f@fqX_z^SI&&$ktNzC3~P~KnKM!`5**kxJfEwE{LEovi(XnI$|vQXcH)m*`67k'
        'e&ITL4+<jpCpAUVyJ8zZ2L+L)kb+zQX&b4yIY2=yuEf9r*qq#WJEDSEpp_U&7%wb37fetLsR0k6IB$h}=LMod_>8{iafJ}dltV^9F0st(#|wfE_)MnMVYXCD'
        '7vMD@F$b4G$wr`<F^(4qsQ^lVp35q*XKXV>4e(W1)d|QHb_+-vkV~p$2vblvtqsQuijD|=4o62Ljc6V(Iv$0SfseBUYuW@=11bgWh2bG;JENQ~C_e9T^A?lU'
        '05pONp59=b<m?=vI8tMzP$J7=7}s(+DUS4B;{#pF)f!-!IY4oQ2`bqvXUxSnpp)VlT`58Mm!yLL=W&IRJ3a#hm?5D`<^Y8eQX)%1D^zb<K_`VVF?*uify>hG'
        '+5`$?D)QqJS)<a+<}GH$@hwsyD~y@dx#%jQ3RTr6P#EdaQZuHWd*z(YSy6;>$Tm1bx=RZ47PF#QC`s6gOeoY=X#t92m7;}PNp{)qJgz9x*@__*Qz9#KY!fJo'
        'Ra!8N0W)V3W`;3eVDwxwY(_3Sq4zdkb(~^zqMP_bDUDUi1;uBAX&$yZ44-<g(xhy->UrGhcqLz>6jZ9FW3_St(Vy>^Y(?9WFf+&{=(r$&8lf7w>bAfILRlPQ'
        't~8(|IM3rr$I&-juH=e?71{=}1|ZZD`Dy{mw!TmlLAXNTN6f{J)r$fc_+9CWqS|1jdH$*ZzC}=0MUak0*CNkSg!$%S1yE+CEz@#PoxW9CRR9tE5O0uD5{)pA'
        'D}YHdgbM&XYI+8^Du7AU4W%lQ)i<qJ6+qfuwT3H7qB>`QtKx@aDHep;0~=`bD}EFRRmdGWQ9^D13LwxVCmM}4YHTSCm21RP#oYoF!ph>D1DQ#drrZJ)L=>jn'
        'qa}^A?Zz({QpaRSW((wM%-t4(29O+)RS;@4kZy*k0Z;^V$_D72t@V+$mjIMkO<uG%HCH-KZn8$eBZ=;e27*?bsy7!T15K4Wa@atMxpr$*4G5HB1uOU$X6USm'
        '(TL8P(573!1xh*(N*1jm`BWOITD33SAtD4SVHYATyEPO{Ij3~5LW51Fb`gqZ5YD06C=EEa3s5xCfow@O!%n&jQv*Y$iCQKdDO;p%H-(}Zg%nstdadhSnxZL<'
        '!;!l*bV0raD4GcsM!{C#Fr5&vYGB@K<kY~BEs(DFUYZ@Ms0ApPuwvj0cn4Hf=ys_lMwr7Rbs#TNzqJ^vCWg~P&rk%AgG0B5V#yu>k$fn4&*-}~6wE5Zsv`ZR'
        '55?|E)yK&Gu#@ytFP^Anp86Q%q_nWeh0?N8?|Lt2%2jg~I;{wc)WoG#C-cnqHoVozz)|cFab@J{a%Y?`a7K~UB0RZO8bZTDoeUlzh_Lfws8Z>cxS)xJLYyOy'
        'OclG*;8rIS5k8`QQ8(0Zsof@$MsNmnEb0hO@90duO!RV9MP6u%sI(SPGyt!NbdiG~(@nRAg2^F@*mH2lLpLnd%)Ir5K-~-l%tebYk0_w7?OC-m_yB4MyFgC?'
        'lh8#dn)I_EQW!w^Z-ZM6O-%49A`gv-zicAXs-<BI<QV#en=i3@Y*9}m^2bVdra!0Zx+N4$)<s;!glPlVhPHYdWICw{t>QpANTU)pH4FncOu<#Sj*HaPy!9<b'
        'T}>=mgm_^CvCttJQ0i;oYHSm`^g^DkMOyVWA}mN=ron~g*v+6wRuM@>tO<P9StqN;M(zPeKugO4R(GN5Y~Ub{iO!NTtxZr{bvB7kBbzvPeA;O@MbQYhC|*7A'
        'hul5cST#4?b;JdFE|reiHA;0i&t9I|xYcp4iNt}bXoIDDy1IZVO<EqOoK&&z+N7Erl9Drv6gYdmhPIj;;cOIf73YC;YKKsBLsnK~4RSGi;lvi8P@ZesVJskL'
        '(;gA6x*JN1^39@K5TM=jn%WzZmDWgO;u!S6me^`<lGLRXA5<W&wLQ=&kZ*gSQ-6b}5$|HTCTgq|pV}J=idZ2rk2`YR3JPTQXTQz=IMJsqK!Jp>C2`3r4$@7a'
        'IG+2W2!bqc3hge{-(cag)C7*%cG}*my^*q&oE8EiUAi+UjFsiZU&>2d={QRL4dONk?ehnit*KY5{^r>;W;=vB91<Sy=DbXU+-n)F7AKp6L4#(2t9Bh)9S){L'
        'UaqP<2IS6RS+zJ>3K~IH<&DvG@>M+!xr)*uVeojNAHTqe(IuxLG5QwbvZ0_Jhg25v3Y1>VNXs@gIT)BAuOTQIlCEovYIC41RAqqb@T;!lAGJBpUV9tR>T~2h'
        'q(WDu1YW6Ah3a&~AtL1{D_5nlwEzW@-xc)%gVnCvsL?@cq2TE)AR%Pf0u)Bn2W6K@H+gaG7El~%G(l!3QMk3n9O`xC9U6i}3;{vxnuVGjF33x{A^7Oe{U#Mh'
        '(eI!f94L41Do)MLTOY;M>@beeDM{YRs%=&2)a;1LDqII;%~4xRbn15G;}Ld{`vj8O9HmpY!x&eH{)MGO_inCcN7`YO2O_|9Idq4(04buLTLy(7Z^G?mUA+!c'
        '(MunJWTBAO5uJJ+@(>Lr{q*c;x;<Qggxt~DR-U|**sAvNz-Yjej|XiDwL0V)!j~#UD~UpG0Zs!zm?i-IB~chHz-s`)LZ0D@H0Wj<of;hmVFj?J<soYu(rR>y'
        'XnJgpY?Q?8mQW;vJP;JpMGQ?VOs77F?K|nW0U`#54hKaNt421#ED%_&9S({lUJP&VGu;fQ+;C8z^W-xNVygS9csre59oF(Sboyu*Pm5tc>^?qi$HhTDj&9!!'
        '@}+Ze*ep)3rp0mEP2*`=FUG_EwB0`(9*&C-KK#z*1M2JPe!JO@!?SOrcf;{G$qJ|YhiU#KI)7}vpT@)O-NWe|^8AbIjQ4n8_TlBUe7!yFbOocMclU?GM$YiP'
        '>9lzBPx3kS8|RO%AG+(scOMTjE#7?ij(tD8`_4Dt`_`LxUo2j3UvKv>3IFE%@5FDt`;QA<W3fFhPTQBSPA?X_X*dUc`y2ZY-|_tNdq3n)Zt>&o>D6LbJnXkW'
        'dYBe>hvQbxvUs^WtcKm<cKB#}`*3@G)#3bl*lpMUFKCYA;ZD9jUk$t6@`L4fmVkXc-4EOS>3F3<r^AlD?neo<(|e5yTX2J_`&isT`Is6n=AZAE`@?<@XmXV2'
        'gJ(4VuK>aPFUKE;Khe!yfO&d}^DI{_tCss`puCyx56eL^W_$X0xjH=T*TenC%kkAT{_u?8X4oC44(|>J$*<ic%PsF8dib|{@@{#2HMq0FzA|AmOx~>WD!Z^A'
        '2e=Cp;nHe^T_&?ay-#%o=S(%Mux=|e41@7QHLJQxQ)#y|ebh~x&A5UB27Yzg*kKxmG+@ovYsz{(2t%gzI!#ie@`1&UAxveJHfA$Y1*^?G?eVbV>bjZ799GlX'
        'O<Bl(V|-c%yQ23@X@ej`^Tbu%gq0sQX$ol?>^itKh7o3sD>vDB=KJaOcKUHQa~)IKjO*+<Hu8*CIBup9i!=_K5gbYxjol1kj4MtAx#cjrXhy^4)391!wL4u;'
        'ZQhoJU;N=;zWn#!|IdH_{?EVr>CMfTfBLsCKmFyO|MkB<|LkWsH(&hjkDvePXJ7osr=S1!7dJOw{pvrz`s~+V{pRO4Hy@zX>&=ac%SR}#?>_!}!tgh4ORwkQ'
        '?(T4Zy6i1(+*-bntR}aKgM6vplsLIa3i&m1#iHQHxEVL{6(@u>eF*t56kFD-5?8CMXC*YOhr83$B#>u7lg8CV3Jt}r*9IZE2_xNYvl@|aER?MuS$DnJFfr<V'
        ';_@cWKhX*2BzV}%UoE*5)zc+5Q;r)maqF9DB_BXHoM>(3l_#YE?YN%c>%1EBU?wAZF-=8YYUPV*ZiON9@1SGK4&L9dg_@AXGX<Pp-A}{$r*os+lbC%oS|09~'
        '+NGA$N7JZ(8K>uq%>(2qWjHsE#}t>-^mqLJ6P|bsz5c<G`Th!_o`G5ZRnnez!=3!yoOUX6Eq>pMjN?BDkh!tHe7HZXw#!>8WA`|x#Q*d6d-mv7y&dlE=t0ZJ'
        '_ByY8=DM$cjeq_Z;s%-&'
    ),
    'solutions/I003/large_03.json': (
        'c-pO+OOK?<RfhML{2x-inz4F%;(h_Kuvcs>kHnH<QeS3%*`0P)W>J;Zo*ByvV~Gt2u>%PS`Lci&h#e9O{~2aH^DlT#R-7-Qi)n-e(x|#7&&h}r@43AvqJH+>'
        '@2plY9xl`6@!`cEtX}-+?sB-DjxSzbKR<7NJZ~?DxAXe#bbOpqi1Af&!RAm)C^dTfr1)??K3)#z6B<905BNxaxBiul##C!<$RXPJvI)<(^Xo|zUX>VJFsb^K'
        'jBzEX#%8{Vf_de9sm5hjYK}2_pGD#4Put$zpKlKj^KOmN^TV*Yy?)gg6H83N*$|8=h5yy%T~n|&TXuB_ZBE9j+^amtR9y<*8Gah;R3S74=Yxx>M851JN-B>k'
        'udX<2vNJ}EaLWNxQ}EIH5?x_+ehvz`DFjn%sK8iEvh1SrqH=b(K3jIrC@<fyO&(n~IagPc;b;H8HLCC)jI5%VLU1PeSTH4(zJpa1GY-lo;v{Qg8dgvkbF$ut'
        'T(YyWPg)cd#$s!!6}*#mV4W8Q#j)fPl6L@Lkq-)rWA$Q1@Fv&*RAo_69BYlSTFz2z0E=!z0}|7Njet>|m81488j?h@6F+8;ANZv%!DLk7+k?q9AgyzfHW4RV'
        '{_S$7@=^kO*aRFt4I4BZtq-YYl7*FIkwxBM<m8b<*boyyyDpC^Pl024Ni`1AquDhS2_lzLjTw()%%G4}fe%T-Qi}6<b&)HG$=6(oBJZ4RwnUp#5K}EaIR`*4'
        'M%Q=n3gWYjTcXV?ip9oI2}*)iB5v8jD~u(BLnz4<#Hm*uuP|2clC36l+A8s~C@7AVl2tr4C%H;E^eq~Y&V-snj^vvs*oG|{kfeO^5)UPKacAEmt3pa8M=W8V'
        'NI)$L4N2!*408Sq-hqHw6sjr^q$Wr(deG{XsR8-E$`l%olwC_M<tl5CfXfEKsY0xT8++g}kXYmmMi*@XM`tUcK-e$xpz@pwhwwgm$^5>7qDW1lx~EW#CnNg;'
        '3L=qCk12E<>RRb?#SjN#1J#AJ@q>X1VX?RYA6rK_4+biNg=2*jsaZi%YVl%J2;Wz{qheS~$}~e9L|q{z7KMf(<%phDEy55b<QIhoqPLvg2t?!y5#6^4s=)D6'
        'jyb0w0lUZ>h<KhQtd#aZKny!1Rmc@bUduS==_WQ5z4v5^6a*@h?I^~g@=CP}!3)@Cw6MYG1BqN{U^PWz!7ZVj8jR0c++snpD$l|x3_(O~>J}yiF?my|J6Ip3'
        'wDk=X!~_??3Oq&q3w;5_FjH+!B?eOj=q^_bX{{-HskxY9h7A<Mk|IO|G7}=br7xfuk^=N@PbfzMy2};AN^GPQ@lvD(3>!2IgS2^1gBBi?yM@`P{M$)DZV=MB'
        'ilK8!)pem8m>Yya>J1eEq>=>NBKIoKWKza~PJ*z@8-gUU7Y*<eoi2|m2LTMD@(YpcB&GovLKJf0Y9PuB^<+_K2qH&z)k+fTi@c~D<^c<U9dLxu<q9BSf$v}e'
        '(!X5apeTaxp-Dv%ggaz9EJ=9n;)`4n#Co<6_e&fN8z_X=hC}y*aFO<X0fn&AcPeG1N~rZTDhgqRrA5jW)I%!blE|fD7>RQVK=6e^kOm90$_bEyf1Eh7Ls%Mw'
        '@NX7CBg57tpBIIOp|oST54|8|x>9G7M&<7?$u4gYMi2h1YXvOR4XjS(g>I8cc0!?c18YN&)D`eSiOO9%g0&$?f(r(6j6&=0@~HA8)CMUjng;t6K;a#U48{P;'
        'b(brEd=W;GA-P4MTI33#_>C-uT1ijpa>Xy#Ouu!~c8Q_TDW*{b-$%8LLP)EqC`D-}SkV;}!<s$xr(hxzQ3``bLy_trEE@=%u%tmDr~;p73Ds0dhe4s?n6QC%'
        'NuC@2HRBQu$wU%Si894P7|fuMRUswPiEuA9*zRijaZ@0^DxpH_AZo*)P*tJ$P^&Nx+Sg#E&MnWTl0l(iNvvZB0b59|G#IIKOOk<rK*pU{%)5d@nQYDyH53-9'
        'PF+EvOqqjVKHbX<8Dn*BA=Rbzla9F9jYcYxS;#{vj88^7a92<y>70}$(upy+jz%hy6~|?<(9@>|XX)G`2wEBh)sHIIdymz*<=OZ)C|Fe>-V+eG2<&B0Xh>#4'
        '8h2T!yNpMJLPL_S3Xdq%UrsV+hK?>-7&-ii{4wygehQskGB`&kO@Ig(Q%7f)>?tl_!SrLLi*$vCq!f5u4sV9t=h4Wb3RqxqwD-~m2Ze@YhFwq@X*8T84oK?o'
        '@@&o>24O`qQQrWbMoQ`p?$+TYOYb14<ko~vKWw2$<^p5C7IT7bFj9vXSQL~WN7pQ@a8OVrt8fVNl1Y&&G$<&N)aDEZI0K)IMm8jc>ae_L51cZ@qz*4d<_QXQ'
        '!D|39Y|)TpB7$>78I+y0^nM{=RN<WqfkB}m$z&n!aGt23$_xq(N#?I)rHx22s{@iczYvX(0(v?nERKnz0}Qj9u<{}YrPd7!Q5CAa&KQu>JSL7#Fol){Z}QM`'
        'D8*=`A_-@ZA&0Tp)iH5&hM}KlS;G?mW=tF%Vu-aQRfO?^fpaiYhnQzKC;ehXhnONWDx@{TzTxr1-HRewulE^|jspu!gMuPirRfN1A^M4(uF#NV0qIvPL-zuT'
        't`JorU$@6jNc3oAL$dNYUniC#-YA1YRs|q{xzOEYo*8UtNYX<*o@3~y5}DD+hGe}C>>xyBGxZNwOhy&nbH${COqIJIMjgwXLWT_rP8H;C0)FV~bvW+|4M`be'
        'h}BB|1?dZ2L6J-{QPMsH3qKmENG6$<qFl~|INqe`Eb}x5(Np1DMBlK5BAJEiGS7q>=pBQCBFP!ETyj;Zb)%7rq(Dfa^)h(n!QDE}JiCkQMz(ndFGxqBzcSFl'
        'CI<zl3RjX1(<OQQU}T$U=mRp3NJkJ$1|!=@gM!2(Sw$V8-VX|~Dex^)U)paBW8$=-2F4{uum+=N7!#)rHC6~amA=YVc^ng`O*PkXns~zfKBh5o+E^n@TBwK5'
        '@Q^$vP8(~UUs?_die!?DKE`fgJ7eM$MN({pe>jOPJ0MvUN&1M8K@TUkW8xG=6654jPH2`L6Q?MWa09wCCnOWb#3_noq5K7jDxvVBk%}Z<W-u`_e1tJ^+HgY='
        'mXL7bkt=!b3RM+k^kq1b);}grn{J-p?hXo8734Barf?Y)1|!>i!vd0$64zwSm^f{~fma%Lt)W6|hrZed9ORO;aw`ZQ%l)Rl4LEQL40KkyYqtIJ)wTggUResx'
        'BzxsXrFMBkk%G+tEcX=TCqKG^qDWm3E+<?uyt9I$2)HiGkcrQS+g+m|zUKzqD26a6=367}3XHm3A(U{xl0>HAoV#2Rl%Yskh}=PU;^B-UNaduuWJwqX@nM4o'
        'A(oP9bX<WkjCc4+6_VV2Q!eGIdyqE_Wk$}|>z-POr7kZjFH{^UunaK6gHxMp__j0`31ygM?FhE9=Ghy;U|<_-BoE<zVu4JP1BPv^Aqwf5(7`CTld)UarW)j#'
        'c_qt@7u~2^*oGQ71nI%<1X+<w@UEa3QoFs3k%{aYUKy-HNCHq$JjDqHHyEf8W}#Nt$9xA2U9J$y9S$o15BzE{P$7i-F_lS^quO)`okIA|Gm0G^3~%SloAXW{'
        'I_J-(?PWEcrsL<A!*+F+chAEYlRRRs&imEn&AfV;kMs62?^fIM>2f$do*y4ppM3hm_BQ%<zCY{_+v(Y}=iT)1Fv|{?`^R~C?p)qc@8|9L_U`d=ReAQ9I$Sz!'
        '&n!Q^p4V>==c8_6RC;%RKJVoae==WIU;L3gm45H~qWY<OwffQ1N#@lTpMGFJ4j+E-{f~a|#fL9fuMckzr`M=||Kkth4?g_EmF}@RJghE<*KaN_SI2p}D*f^I'
        'PM?0@`SM3U;WxMX>EZHbHLV^`hd+OuS9j-!gB)h{`gq<<$JOoh+2Qu__SK64=(p4Hu=`(O^RPYN$;<MK>3Cd!vi{*3v>z__)8TY^c%e#{^ATH5TT!(0N4+?A'
        '<qp;G5IjKnL_A(DpP$yJ^XUX=a+K%7E1Lh4f?)pN<xk?Dt8opOcb&Mb@}h^;`t%HxFXsF6dXkViTs~iK&X1?vbpQE!`)1z$<ci>aIzG$;-UAL2V8>auTi-v9'
        '@E=YD-umIq<gTQe*0|f49Z4iZ{gh+cL36@pTkKXY7-KE-w3m02Jn#K}rl{<UFEeFjpZwPCx_9Q!hGnzaZhQ<=-I#fAr+J#vM5^z0)WzKtnLE>Nmu4Y=P%zmn'
        '%w?1IX1}dAZ1&5t59cGU8&=-tu$gymraY9ehg|J~-I(O(w2wk!T-?-s*!XFm=8)#e?t)9(z=3kyxY;f%-_LIk^G}DB>o%qRc9;EZHVkhR=Iwsoy5hIfek)wJ'
        'Y>nMdVH-D`i2jzt)<v^57@ww1hhlr)&3)Y-g<t*KUwr*fzx~hu`0ek1^^2REuYdQqU;p~AfB!fC`sHtad2{pCum1hZ-~IBdfByBC|M*uoH{bl-zkKtXzyIbR'
        '{_^JL6Jvb6xiNA51jVbn&;LJR_&=JZ?s>esJKtZLZE^2*E{3|9-9AoCg?3-!?BWc&+huu`&UPF3+r5lRA?)Z7#hR%|ES9+0ym*#E({8%Eyc-08{%O*7GZR8n'
        'al4(6$9>qE;`W;@Y>kaz5L@=$?e{DU6Pa<|%=u?};1UFnC;79HmQ?R<v7d9?n;Ea~=S`wz?>W&<I;Tr%f|~7SxOU!5c`~z+xR__T+>&cJmwRH!`bWw!X-DBd'
        '?W8ox74@R<=6;^8pDxdCCjxWqM(gwaTHDlm{%qdrAKHxdV*g0-lr&r#$5V*QX+|G^{7#*CQhoK~2iE(Rf_epJ{jEiNK2CS?cQ^f1wB2|m)^ax|FH!xu_4VWZ'
        'd2?9bk{ZXSMdb^B`e$SL7`DBg?(S$p>!$|0Y<(?u-~A5%{TDNekt6'
    ),
    'solutions/I004/medium_01.json': (
        'c-pO)O^+N&5r*$8?SClE$zIvxjQmazhussG)mq}n;8s>u)=cg8bT!@8v$j`zSXSZ!Lfk+?Li=%m6NnoUhy63yYyS)0?2gWC4<3XB_GmQf$j*v<BI1q6`t03z'
        'n&xaf$9cCs`$2Q|(Rv=Q<MQmm{`0B*ICb-QlNL8|xl34}-MJ>=wR4J$(Z(GXZl~pL9;X#ne3n1JNBM7(=S~M>oio}8AJhXjPS@!&<^|_oIHj#sL0cm7#|3Sg'
        'vt67^ZMAUtr==1>Q?`G8c<6dFU60$;FW_?8o;;fN-xPvKSyI6&vPugt%i|?4kka8NNUNmvWVJaiP`n_2O_TRQ2P}pw#|4@fXrr|;-biZ{b_qwjVY{(j*x<={'
        'azYaw?UwENv0ga`IzsCT$g$l8BSStsY2}S84tll+;R9i7qlAMGg<m+>30@m%tVP6xb;W%WY`=>TF+-9%IHOF^E+CYm?!XMOfl}5P<AQ}RzIaH?khI$akc7S9'
        'WwA3tGC`Pt{Ls=nNA>%RFmscLyms1P3sqfYh6J?m9BFAu8=RypV2BhH=(+sgxlm8Q3?+gn4B-?=FQp4YVuljIvj{KpNoZ%RELp@5@5~~}5G6u~<d@QFRE?8$'
        '0Ye1jV1y$d02-N4e2@%LB1!~;Mmpn_FKH$jB0R88fsYB25UFBkh|+81azHu><f<@r0Yj9*<TL<ksXaIrJ2O<s9^)JmT9eGBP!=#ng)mSM!R9R0wbB?ON<$;V'
        '5ecU}PEdlR7~<_ps|y&SGE!n2kQCNfqw4~Oh(t72TQ5n<AZ&3#F++v?l~y>fRgl`1Fe+vUr;ve2GbFR|B?O8Qs^F~l-Vx#yq_2st7@<ZnqTXyiptPa-#|V+d'
        '$`Pav32l)|bpuAIGaP`1E{R~MGFA*x>nwrVpyHfFpo<tW!@I;tGeT{%3?ab5h5$E<oe4tKQA$W)>7fYKLCpkle50XxWN}P`XOsnu5NQkssI`Dp4z`w}W{A0h'
        'L0Lh}4GvMvj1VEVG7G&igr-p)WQ6z*6vm>=Agko-_n9CXl7i4lB%{unRqPDVpcUmbL$L|ua!C=x0B@^xAz+vwR8HqYl#mPMu}@jR2u-drWSNJULlw#i3?sBz'
        'PBKGhEpoH~GE5M4Zt?>3SgB8P#4teM@y?>c0Rn<plGrdoY$>y2$TTBrl^F(Tk=&4)fU}cEk`_AyM1nxZ1HzA7Km>}N0RkUnOd-E*9s|n$mI2<?&Mfn@0TN@#'
        'p{d~zqPTAvAE;|Mfii*KA=!(a@!?eY^!S0ExH>La#^<CX8I;vhBZjj2$M}%+Sp_X3jX0=+*D^jx1j>hy2apMrTCp=fXLIP0`UE*cq>7#SIfy&<z|4bT#?{9&'
        'KIavjQ}7Ks4pODtGrn8hzTkI^57}u=ARNM?tNA)DFg{Nn+F|y=gPs?>j`4Z0$;m+?D_F5IJoE^sm68rh2CXgd9mC6Hkhl`!gF>ps?HFFp8Vf*KArRXF*D*XK'
        '?BU!B=hv#hbqvp=@t^@9Y{+bk1I5ntJSGu?P6TOzgLM>Qcz2CLp5X=bEljO~P$8(j0@pLVupfd@wm}6XSKXiC1uaoJXi%7^K(Dy(86RdCh31ZF29K}e>zQ82'
        'Y3;Le`Mv%YJJUnl5ntg|4j|Pz$uqrxM`{dHND;E8()Uac(u?5xJRi6a>Llk6^l)y%Y=S`n@&fTHbc0~~+b6|9Y=+)>mjwjBNf-BnWIMzNGaQC^tVDVgyJ9=G'
        '#u-o@gwxwXH)ytJQ6p(ErP<u7i`}ptVZnR_;WkJ>U){HCN6QaTOb8%)bWQGXzz4U$75x#t1Jhoekb-ABM!&3GkVb+&SN|Cw+Of-HCSrpErISgT`Q1553nqxz'
        'nLHpMf|vzP>`V|{$LH<`7p=pEs4ifH$nCxM3WONE>!2!_A?41M(*qTf$Ar3oAySr2l&C@y<VIf?Fh$J5DrX_4K{UBKBLP1zfHr2%s80mjQ(eFuF$w1qMVrI4'
        'Bu);&9B}{$6U0knUevXL5?@K~zHsoB1oA-nn<0k`AgY}?!fkX{1+`JQJk%rbg@iDE>{}F)40UvJ<6(*zg$cWZ0?ORfA%*xxg1&?S6jg5XoD=FGN_-<h>vH*s'
        'kb!_!VNTA-6fv8@3tTu*lxXKCJ}^b3kj0G$A}%q{o*sfRVj6~jXp?q7^3_`zQ@nL6vnSW)>oi|YeZK6cr?H!xxQfeX^Vl_0zWa~QW4_2Y)6mRUsoADw>gLop'
        '-L#s=)o$8to5xQ+<o5$NX)_LE7jIqt*Kvz$IX;*-yHu|H<z2!ib<_2FH}99+exYDWz`F_C$IG<18K>p(5#ngY<$oITA%2qP=J}8E`-1oOZxx=%^X8+&NmBFt'
        '$vt|c@85g>;Rny}KWHw;n{joC<?lbbXFj<9!{+#mX52ROczHEHXqGAN7ybCX)suS)Uw-%r{*uk7<9yY`X15xDzDvz|+K%}!&E;}x<FdJqPsi)s_4(Ne=$p74'
        '`~Ql~wwu=Z?aEnPE*Fm%A1*+9J8$B+nzv`iMf0?Tud6OEr1Y?Mh`P9<I(Z#(g7VNQ9+b~li`BGR0a`xFZR4Kie_D{4|GWKQ{`}}1gLyNEWtX#>R*TgwD9_Vo'
        'TEv_(<NR#VPP<hfH_sN`Rq8(36CC1ln@)J2aL5U^O!;w(&F&QcxI*GBwpUT^CuU6kZ5t^{8hjg4lBqL&D@}_w?@}LaBH4))2ci3JKsj|}dyU^1@%z-`VpXD('
        'o}O&$MAs^#V`xPhD5e-~M1SmiPpXf3h_HQclff{T2RZ7rPQJB+7`i~Z9m=-bX^GIC?A$rsrd}qOJN1A|Z?CDv*q`ixTQM4lX~Upf6$hKNO_6%^lTLTI(U?}I'
        '>hLDrjOo*pokM5s(DhCw(UQ)sup3ebo$BJyVIKCr6EsBKnHDF?Z)<cXjpziNx3TTdYE1i7_pMp@@^8O*^`~$D`HyeE|LTj2i&x+M_SM(F{{A<Aeeung7Z)$T'
        '`umITzI^%TuV4J}R~HwrfA^Qy-~9gdAAWgp@fcT?aB(5b;(+3O{p|mV;eT}N7@pmFJ#A+8%?z@aMu#@Z!9+|mNG_A4Nw_=q4i^t{)S00hFiK*k>oJaa5)s3D'
        '-+I%wXSYfy_HjMGnFJams<2&~kV4VRzK6)mL3bEDhPESI5qjL^Rfp&H!+?!(8A%9U!ub;#VM&7BD!)ACqI&ZYLvm&i2~i(XYcY8YI8mSHAPguGSE)W>&~a^a'
        'Q6!P`A|*6cj7R8ht`<h#e+fB8*+KYMeU>K7ctrx{t4)ggPfMFyAu&(8(PG*xj%{j@o~G{jviVdmh8@H+mtkofhZN7JIgRn7H+15#^!(#3_Irz<?!heHD%xoo'
        '*ZJ*pJr(+{!}RR(ERG33cktul%iU&b$Hg^DV|my#f8nP;JC%=<$6m+v8ck?%Xt3qcd$D`>9sK+YjV4LZ'
    ),
    'solutions/I005/medium_02.json': (
        'c-pO4OOGT+5x!gUe`w8V*V>)U_XEViK5?<U5=Vw@WmRR(l-<+SbXSje*Yd$w;sQe4Kte)(9N+}vhQz^thF!1!1z&VWXI2juLV|rrt%|6~%rCz9BC<Yt`>n;|'
        'VmGB}zq|Os;^KqNG~A}u#iPUXvH38!({PuUcWJfHa4`N-`RI+cM#vCMa7WMGxY|#{xQ5Fo^Z<|Ow^Wzj1>>Z)$|~=zeZ<!BHeV<5xb$AS5Uf=$IAKIQc{F(<'
        '2XUzko@?oB5YhyxH935GTz9h_Z--s(me_XQ%~qF(SA~$$dKIM#Qby(UDY#;@($d(VtW!E*2Pd;;vo>A^uY=Ln`w*f(IT&^@4#Az3%6KoVI+-n-tq;yvXM~Lo'
        'E0wc3w!3JwH-N}Xixr|dIe2ymQb?ggbU~Y7<jEY^9F+}P3uU4;Qk1vj(Tpb&CzDnSueEb!c`4Z83>+0habWnQ@`z4Z(Ncz3;FFA>)FF5*jzhq~+PVTGD6KFC'
        'AUJFB3ydiajG%N13*hLqKNkvuk|C5{TiBwKguf~Lkqn^>RyqfQ#3+IiH9jLKqw_jiye$-vo;fgvct<0BS~zLos!NI`qo`yAJ+;wBIU5nKaEMVn=MXYo92iB4'
        '4tQJ?z`&|XLPk+pVmNXg5W<K0K7**7litOM{UK6ikzx!{Sf0-B4Fy1=iUWhFkUFIR4^oVjn|cIBQG;pG;`CDDm-f|xVI+tgaXBglUWvL#hEXd+Y_q5qjeHd<'
        'Dn?Oj3xH8h7Fan|7SIghd8L&jYKBlFu*3GD75Hxpgqk7L9xG@iA`a+`tcA=F>L4RBtRP<4$P8o67-G}LN37$7HE|w+F+>duD<f5*Hz<k1M9moD9jA~1EP`0h'
        'R|m$>pw1$t3a(UF1tZNE8V$1m%%Gc$2vQsvL}Mj*NF*f5v1N~jK|EI@Sx_{LqVdL{h#<wJWuc&G7)9(}fI$EY(t>Ek&M2Db9VxjW&Cpe<4TA^+%1Juyu>(j;'
        'u``Aim5$inSyX$_1tG%_TCKFz5p1QMR5>z?pant-Wuzpsq+Mm9VFaNvhA4oIg0D(f2SyON7hd772h&1uWeb)eysy|L2bM9kv^?6CM!_m1vN|w`4w@CAC5|d('
        'Mgz+rq8Xw-G?5K_)#Z?uK?I4SCRq-~K%I)_TL#f-WSB%5nhHrMNwf^2Gl3)xECtWKs__{_h?oP*q3dYmG1mBuq4QucSc3dY4{0iPh7ckhNOl1P?W9z)V+7B8'
        'T3OyPejsKftHeA2IV{_E44;=CG=UFvgjBiM89pEb)GYi^4A#~73?Ir1{lK7poCZnD@f^d4=nBQIX&M3k<#>+a1H%IVFeGJIpdOFm!)uUviM|WPb%o-N(F1)V'
        '1{Gi^LEu_qj?wcG#SIHmtB56~;WK*Y4ZoI{XZQlR5A;NINUy6U<{3VW1B%$MNM>U#G0*UUR6!}KVknKQCFU8vU>(|}B@R(rD)4!RFE}4*qC>xcnpgIFhA(&;'
        'MYM+?BTy*td4?}UDJ7H;%n4f6?J;~PE+P)Z5Bx-ei=E*EWC{fabPXl~U*HQ2-}ykK3w(j$LuFBEqr*8Wff7G3e9(6YV}R6SB(bi>XZRw72b_1%NMu*l_zWMA'
        'r%vfH)kq|%q$e<ZF<_SQHbg-f)p0m5d@)jDEMA7ZyV}Xa5kBg?5H17aXhf;zz-EXB<QJ0;06@Df_Q-Yxb&P1$ikfjPt|-`kHZYdtMagFLC6pc}aSS>bDT-aO'
        '-C@Fls(^XGA(qoc&351thyv6>K+s}0Y!4pQ5uggF9z-a1%XZ8_3i^b?q=VFX_lO>t1&@d(2yWt(b^nYW>e`Z|L3z+)Yj{Ra60n$0EUf6$g&dL5gAqfDMroqJ'
        'MQtv~3Ok&S)3bS-0i>G_X_LXt0jtz$S1^K-4(|aZjWMCt2e`}*@i2d3tW}VQ**q;6Lq)R^B?tM{dKQ2&M0RORGjt&%7E}iY5l_)Iz%FDHBUzn?1*3>DS5s$0'
        'ww#;?U>H$+xD;3d3a1gXLo$vB@?m0ihO$*>MalP)d$*1{EK0tY0Afs{P&!4MsdJ9xdx=!h(KM#fNipu$K}qtxM1tVB7D&uV=tX`Wfnme|hM8ATxknpk_Y%IC'
        'pos&0C@pRbXk})02*wfj1@Hy=24xKTRdrw-HSW-w8bYKC)XdH}>O-6M#0lV`>*b4YCQuNR0u7xIa&(h=O1_!gyPdh&z4<mzH)BUP{`@?((;}_Y>cup)i;+G6'
        '3@;O1<`-kXm~Qf7msh!+a<^#5^)#&a<9@ez`s{uFNN|_8LqD|X-t~WzcDR@0!L;4ya_cW26t=k?Z#Vnt;BxP)LLqHCB6zya%e!G*ofZ%$EAIYdPe=Gko)#~E'
        'MBfYEIeb=lrY;vB9M6##FP}Y-Pt3yy?>>I-<-<pd>)~!#U&H;~ClBm<4}Z8gt+5z(i)pyNnI0`xIUSsS{LcE>1C5s-e}rFZ@$oR-EYf1X9)7;hi_N$j=qQWp'
        ')!3xf;x;`WZuhsB7c-de(rW1bD`a-<xS<a$7iqOxK3%@Q1lGH0n}+qYyEr*b;|hCSx8x}E<I1V(T%nqM4VgiCY%`C_^YwB)uGavKj&k34K=VI25a$1GKbk*1'
        'ZH|FCPhyF3QAxF2-vi}k-j2&egc+t6%VylKyR?0=Y;SV=(E-6et#)~a_Y4Q3*DBL;%k6#+|F8z_mb;sz4ihux>XdC8L(?_BPag9}>>ANRB6H|s&MC$YS_8dp'
        'qsX=o9ey;BmE7X06m!i^em)E9McbglQ*1=;Wy&eJ1fA%*Aa$280T|bHE<;|>9dKo74c2R1FZvd`)bu6nZd@UCv&gMCP3}}i=?BxJ4|PU1n6|R(t)t7eZDMa4'
        'oqCsz%Sm=<nyqOAChJCJSt4)q-H<<?MUJg=ecO4RMS~FoBW~N{ltH(tZ_%4WXoc*PX>EfOVT$vn#ci+^*t|<kcTscN<r=rL@b%w*@#aro|MMSTfBVH}S66So'
        '`R$u8fBo%m{`%^x&#$gtfARNM-+cc1&tJa!<FBr+zWd!@zWeI;-~Hj2S65F32Dz&%VV6fJE;ld!pD_H7+d8FZzuAo2iT7rE)nU$vO;){4P;uD@o0ZMD(sUSt'
        '&;w*^`?kkCgNeMuNQ%Kf1sS>~*rvI-S3;>vo9Ubc=5YULn+yu2pt=romFi84xxH^%8No8N2i;=buI~{Tts*0N8RySvgM|e9HGMnfqB>uq&))VTBkO%`aG%vZ'
        'PSnxo1?5~qSL!lm5Z@%9L>9!0oC7+R#~7r1Eewjkf*hmlAp7f%qzTveA_3FQHmAeW(r4Eo=DZgz$L;deq?Y-4Zcm?^=X%laA)Zu*rEwf7PN$jY_{o`099=Iz'
        '+#%lg2<ict<@btqUZo9ve6FWL)Ad2&_Jlvw%jyhzz2A<_u)IZOtd23s|EE8jtH*5B+qBuB2Q81?wXA&5y0_oLzkdPPuu29'
    ),
    'solutions/I006/medium_03.json': (
        'c-pO)OOG8#7036H@*P^UvLkz3?+1uQvSJg(5=#bORd-j<baLnR<vu31qbx!sHXy_fBqWr_0#+b)NG$SYuw#D<{^#Cvt9k|-A%QfS8TF~II`up6{_Nd%n&xb~'
        'OS}E{><7)+N9)~qot9@04$r6d<J|4Wo4mM5%YDWIBhR(*CPv|v&@!0g!tJ!&@5X6`6`#=qJfi=lIQP;Ep{>x$871NamQL6CGSP~2JdWBqAB0ifYjaxB<{d2%'
        '=MYOHqIFV=AeAKf=f`8$o9TMo=6(UC^LBQ)JiIA{G{FULLbTE;<E=XFu6TipUgJ7GLO~O)D93AFV2l%Z)dg#?k#Z-wVY!V595x6?ROCr+S?-NCI00uvckS&-'
        '?pPk8k~mp=5us;Q&>!Ve7`ikLc2aw-{7D{IE<?n*Q97w&4E6lTa;<}e;=(%Pl=4M?DR{vhLPgF9rPJ0rrGtTqys8RFMkswSxB&K$(8P<n10$4C!-QTt?Ip|?'
        'ikuNDTo6YGtFgOrwwORNL!~raO=<WCP)c3o%n(=u5Cpt$V|1b}V2H}%;sNxe_f834RbYzBd1z+>^oz>aY6Zy{RZtdgpkXf&yr>iuW4z->Ma&eTzJl(`$6%z4'
        'MFGVSVOX4Pyo=hxSt<j?5H;w+50nkKhl{G7z!bH00gix6XuvSV4-`WLI1fhvt0<fdRRe~ogR`(9R5YY&@e{=i4Lk*Ypd?g;#}vkj5gIs(BKtdNkBBXDCTKM7'
        '4JD$DxN0?lW`J*tGtC4c#;&lSMLKc5oUfT6T-U=19FCVUDp5CJf(G}76G&_DzI35RIuo?QTG-GTIJ`2_7Q~tnS_KMDA*6&0&Q%o{q1Es+6CGK}L^;bP%+Oju'
        'JVpTm*H#A1&^jyt0|cF<kS%g%h#Lktfrt`1%mT$Q!`r#2NSPo2!th>rZ11G0awZ7+gx=cdg3_^OItJ)8oD<=LtHt0<J)QYMAw|Bg0U7zEcz|Ji&P73a4zUDZ'
        '(B<}q@xiIU4(9W4LmkTP4byYDJUjp?RXHS+g5NMbWCjNhfB`&lDlu%Bo>u`ef?b@7lr2l9W_ourb-BM~es~VU%jl4(utz!HGCveASS`Z+1A#2(Tju8jN*q))'
        '_$3hxMb7*Jk_fDCkg>6qtLHPn05Hf<QE3<g1}t*s7pTNi=qqrBf<?~!0&XU8e?iqm)>3SlAKeM|*D$Y9uym0#KWL>ar4A&5;Hq~!=69!(75h8phxm(7oL)t6'
        ')EwxTA6|zFh&}-mYg5j5%r8>dqu%Lgp<b-#Ge1-?q<<<lLQ|S8a^^?50jHxJqM(VI0Uh&0e$}wQh9Qt9bxHA#`60O=tw<l?2*K9;;g0+$q~SwR!TklYa6Lb='
        '9MuV?M+rg>nH3=~SpJqu?<LEjHtg^5$5NFja>a7gUf7=^2u`lb`ChXesTG6?Eo|WG`A2@x9-(>2{t6{k7XIF{Tmmre5AA@^)$<+8Q5|7_w1p_up&sv9jG&-K'
        'FDkg9sL9VWJ{S+h85$~7V;G^x86RTH!Tb(&EFeRd^bi=|?MA3b8J?ohL(;a?Y}Cven4O}qLI;D|fG#4|E{oaWMiRD1<_K_YQ{QKHXkXy;kxHC1K9<-E%nlhV'
        'Kml^QFe?m!(J8c6*aI%8Bhpkop4p*)LQ+D-@KI`8d*s0EfXf_ua+ojr%04hVSOmSgv!IXaQd3`Kc5iDEBh$l~kfC(KM(9yX>WhpIUJbuP+`$2jFX~68rvn-v'
        '6fE>m@Uj9YGCbTFA#rFh6molgo#7#)Sy&#;IgDs);)_fVeW8ZQ5&D*VsLGk1fltHsh)LnytV3pa#*#}DcpIs77dgX2Pb6S_Ls1*-tiKgZ?`<;%GQx2Iu8q8c'
        'l8GRYRm$)zm17iK6c_8UL0!Q3aCvG?5tb6cTN57~i5DO;(19cEJ95L?{|Y7u+fj1W)EL>?8Nj7k4ld{`;hgC3RV~fPDZC&a1~4?*Gzo+m1BQs03J3zE7jIF$'
        'XAGDk<xcnj5|{F`<S%&+xie<eEASj55xLYtqVK^lU}kd+&mn+lDe%##2N`eez!)8-Be;PEPn3^}ndcBBO-!kPAZQFjqgfX)Md(evv!W~xJ*ypf5Rqg(I0Euh'
        'K(Un-0uLfEUqpN9;IBqdH&z!gM!>U&<^!#OpN-3s2N6jV0*xu?P_;I-NJ}0>?oMNRHZ5Q0-PP37l%JobZr7w$T0Yy2T{F?pKR!=1!8g;;?5=XN%}b2_xo^5@'
        'wHsIaX}@hAKlzY94BX_+IE-DoGxM+07SlK$>^A#cM*Z>;VUxS*dcEHrmc02(0@imEc2AdiaWhWK(+T1v#mGMmbcdhhUGw}$^p)Vf!^eat>b&{rc#+&Ze{xSg'
        'GWYMj|L}w7_a8Ku<IT9b#Pata-LoIu|6y}FqZzl&ZoItOJ!qCW9Txrgz15R@8ZSTm1ple#({Xpzq-MVwf4<MndfJY3m*#RgwQ1R0r>Eof{`&lE#`z{K$Ns-U'
        'v+breeN{P2%jM$n;==`CZ+DwCu6EnA)1uw9gs!WO7Rvlk_zLQ@xT2bU1eu{cHZTv$^VMQCtyX|WSGg-Z(ELvei21+EkK)fy$}yPRMl8FWRj*pC?m&5-H`5}K'
        '$BesYi+0+t`m}kr=&o}2$${XImfJkzJ>x+Bwaj$fVzZy)A6M|Z#r7(xL%WR9r0vk7PZ6q<zB3(q_ulH5rRrN$Sl6Q(_Swizwyk!pl3lNoYtcl?j4-d($xmn7'
        'deOBgf+@Bl4>IMHTtcY!J$lPNS+ppw?_EZnLUBOD*%^~V>jp7&QJQur+is^NOgG!P^QO(c$|#k=3>aa1BU{X5*$wCi(Ky>S4yM&<aM`$=WRFe~_rla*Ta{(m'
        'd6RF({OKG;=iJcsUT4vw%Ap16hTN&3yEJr2W+8M!4#{-3#f=R0h#e|<C!oAbZGTp6+UL4&^}?5b`^Bq2ef!UUeEa=ZUtC<g`tG-{zW(+1zxnHnZ@#>^c=^@e'
        'UwrrF%Rhhp;*Y<&xOn}$zr6nD_pkr(%ZrQ081v)Bg|Lewiu3ie|0jn3QLU4C_UrYu*|BbRP`yG2)Mho<<dD>cV6(Cr1*1nwM;VZv9l8PY75cRvr5Md%LhIGH'
        '!M5$$oe)ZWTJLT<0j4vQpsvkup%hf#)6_MXP6RcyokVxodvr4$&h3W*8>3)k7%$`g8HKPo!G1-bOgX4-A2DQa2a#d*A-8A;^?)1o^mPiONy2D`ut2xaCZ9wW'
        '<QF*y`n=>7dixp}wEq(67-5IJzv?M9X(vhw*j;UMIy^0fas|hn7o)|rS)8iWB0tUD=_B(zUkrOBPYT0QIF2q(x0&1c(XBjjTzdZT7W=&+p&r02-k7xWGOg*G'
        'bG?-~$HZi*`=sv=m|jbNbh+P5?YOu`WGs(+()yqNY@R)4r(UP^8Z~HfEU)F{L#})G9sK+Y2@^*I'
    ),
    'solutions/I007/medium_04.json': (
        'c-pO)O^+ML5r*#u{2vB9Nyci`-yaEbuur)d7La3T5j`_KyJK@X3^`m&GJJ3h<PsyuEdc@q{x~G31i1ys!G9)_rGJsPhsEw$#v24k04+qYnmt`lRlQX`pT7N8'
        'RW0^o7!Ui!kE+E7+p)h1>&3<N{ZM}to3X!*tJ|<XL@bczQVHiQvrcm5lsqon59`C&4;!rbG<|`u(r3;tm19C%!L?D0DRn{C;U->%wBk}@Bj=>m9DhRU(~3Hd'
        'X#u+w-diKQRCt~=oU63pv*UBOyWyta$99EN$NlW-eEKP4TwCju;><Ixt<&zby`Tk>Yi*np+;NV@+?*CjTA-|yS_&y(vr^lWU6I{Lj*}ZDjSxU0Pj*dq>zo&Y'
        'X{Ck5Cx5aVvU_DLGs<WsrLsH|vPV1TpyrvgMoRc_vO2N~JQdiS6-pW5^65R<m0(PJ;~m#bFe^@W&S=3IpX?qdf*d|$W6ixcT$&O=P6WA2p+S6@GsYu1@&Y0V'
        '-#Padi>wtInUEI{LeOzIAlxw4@oXi4LK<U@;YK1;jLrNw0mPO{Yo@JIz^iQz04IXNI03ZYY3Y$cIy2$~Q8)$6UV0-D?pX*qQA`==nRMU>m|kQ^f+(IRQHCUl'
        'qLduLMX)@876O78roiLqOk#6kOO6OaDANydGR>TDl9lHZL1`VF)XpGU(z)WIAc*i>8P2e`!ADchM-Y(!A{l@O4=Dr$F;v3f;2y~evk^H+f)FBuEbt)=DO<9Y'
        '_$h4>9_zUgIAIB)Bz$KjmNQ5aJp`7^WJ(e6vXm&{!-+jd2(b<+3`}_e@za7KJX&k-5Nn^^lf+LWv5~w!$(lDdyC(^s)&fbUq~peGQMM;~h&}K*>p=+-D*h2Y'
        'ByL(D7yv;AZN@JNACgMLH^ae^BT>r&B4{|kdVyq@sFM;uMFj5?Aw>k?9_TZd@(fy$BczC+L1a7>3a5~>UlTr*C6d=0gHrdd#7_~vRQABmtaqSP;-?6o<qS3C'
        'AY)K@RwP~#KbxNGQf(NGN-y3KKdU%$+e*|3a?ck#;X`&wqq!9lT53!96w$LbF@bz3nKCUaG{L)1p*6vCNKgoa*M`HtQhl1>Ie`U010DB>e@;(L_#j(JmvAzK'
        '*_iTt!sm3#42LcV0z&2BXu{``EP}B24ryG>L=VjqsbLuhXOY=xV&}Y<7NsFLN)P3c?ZnP=L=M>}MQXk!cAD5h*S$dYDyamjFgtGu-dX#~&KrW~jZi7_1~QE#'
        '$hl<*9*zV}!cP%*?Mj0(1kZZ~b+T#Xm{+zrvO{8d;1>b{4gH*TS50=2iXKOF4k^yEd&ZDm!6)!RgEELfIld)3)Ev5@C5iwAR-W(3o&*W9jSRJZRyxL$9S28L'
        'q@E}g;j~A5_jGs5$qLtuN6CY|VWse_AiFe3J*!g&p>}d`tR%bUpgXm09JC0hC3?_QY>*@giRVgRvP6$Nv=cOTWDY+192`sZurtyM;)vcSeJMOk^aN51aL{vr'
        'Ntf*jo<J)@NkPBSI(V5JEWr~vnl}!eOQ$1d_Z-2yZ}@S959JJLw`iHz-WAn!gb$%Z-t$SmFh1nqIl_n32RQuGm_ArhO-J}pGZHlmE9$a5o#0{M0bc~&cnDZ_'
        '&JjB_N+>Rp$3jtUDLhB)aBlb|t#asTvJ{>pc&X2`6f{hCsfx3m;Gt|_O;ZI{sGK^U*qsfA*-YqEnzkHA%t5}Sy(e-CJ|p4WG}wqT5P2d8QIH-RC*5&nrt<_2'
        'V;CkC#7w8!aM^cH=rF8#Oq`f|((Gl*R7>oj1XiL`p{qf&ieh?VhjPWJl*U<yAQUs9(<xif1&y;fXtokK^ca@<5C$4#c2P`d4K28DWM%{pQAK8AC<O;-LK!$2'
        ';WLm;D3?bCAb6$Wp*hk5kg;A(Gf_&CvVaJpW+8YkP1O#Q*=(*Sgzx}OQBE@>#;;;0gvO?pZPQEyS)V<C5T<b!$}=^6Gm|DL+Hrwp$PCm4V6Y@^WdU)tX_A@l'
        'KTuy(c)3{+$FrM7u@gp{W(wn{`tzmwINdzB#iWK=Y05HH!bJBD^bClmbO|DI#m;Uv#1P{OgjGx{w4dDz=<0!K9wR}TPB3~Sr)G~Jh|ornB+y_2MH89rKop@}'
        'm_G1_{h<SeBHcZpN^k)hjQL$VVP_DCqQlQ+y4s}wAq3_6MHKH|zvS$4d=tm(p-s2?_$)MI6*gi0eC(TQNSFNnMMyXHYUrx*I#&C*##KMIRWoeHesdTO`|8Ql'
        '_vuBzZQS);--NR}{x<A!`NkLH?hy0UKEE{B#b&tK9>!_O`J02xq8YGzxQeUWepsKLz)n`&@P{t>@Uu8pFMg8V3cNGDJa{TDs}GKj#OlS<2mG;m_~6|~@4a|<'
        'QC;=7{pJeG-+lZ*zxVLR)#({kzpuvr>UzAW)-g<re)`Vl=>v%$Kl&J-MD<BOURR+yZ2DguVznLiee$KcS`T$tS2y8Ve{;CGT+BG%hIQZmS7`RluuX4K7Gb?!'
        'Jz2fK0_^>`3;kx?FHVcbVU4qHnzWF|M@5^<;(}`S&SQr1I67VA?>DQ>u-O1wa^>7O(fm&f67zqzAI+bg4o6__1~KolC|R}IoI!aJcf%^AjOoYct9m$W+OT`R'
        'YOZ7R@kFo->wTQ@o^eR|wT|g=tKDIazuzG5R{QH9rZIUDP%qlVx{c99?P~O7*0m;xfbvbFVFN9-jc(HYLGcb_q3J>sWet7lLS3R0pUt+ltf_Hj4!&lw;~|D%'
        '0!F>IMeA&Xc9@Ra77x_veu`e(C>8PWj&+Uas_yc(`(cgH&310As$(mng#fD#ov>BBhKfehX*6Cmh}w6mmZ39InHYGBJ9?v<^d6-ak>{Ov@wShj%y#yTF<sMI'
        '8ClKKmESjAY%nA>p#ufyT*G)5RHJKngqpRg5t=m&hc}^a7bT``Ec=!$eD$|qzW&p<|NO_d-+%S_a{2nZ-@g9(%kO{l*O%XXv0T3T>hCYV`{LD~zkd10UoV$$'
        'e)pF*-~9f~AAYr5K4DDy<&x>u5yj>9`TrBc|9GrZcn;g`up8-Yx)UvWgRi6LbTCZv&gm$0gbcS9H&wL2Mt4n@-ij&JV%~C`1za=Q+UdGpoRv^$!*;xz1PaqL'
        'Gff?lLcxi)#eGh6s==MJs~e8a-6CIQgXgwghmFw`BZ3#<e?%k9NpRStH>6ZlcOTJ3t2-7E^)A-w{XqwhS`21Z7!#P4ZB!Vh>R<zlEagRv4tGk6nO@jZ7-|1C'
        '<QQcK-QTqPN%UEkfbn`4!}M)#<r^gCycw;A-Rjh(R`FSEPA`?`deI#qo~aCT<2a^x@@5|6$9Ht%xb*U)J@)$nL7l*?eo(aII&9M`=Hk_KufwebBQ)-3xOtWV'
        '`0B75>V9>D(pVoiO+WbghjaOuJ@zJSw`fAEV}H$$p2Y6$xA5;@|E@$Z'
    ),
    'solutions/I008/small_01.json': (
        'c-pO3JC7Vi5YCbK52KB2bUyd{0V05i1YwDg#iO2{?z@56nPqqOun!Rc5(x;AfrNy>4j=-NArbIru(AIIU++BccnArk3r_P@byt1$bye+q&pwl7t9|FX!+!OA'
        'wt8*bRU22YPLAK(;;rDj>LTP9u08}9Fnda@B%E3y2)Baq-g4j8hpuWHn7o%h;8XhFoEl;{7mO)w6s7uP0NYJCb1<N%QfjV+B`_kwa5`EPp-TqjluM-)<%SAj'
        'tfoBS@AtQEckQOyhcZXdVZXSW9z6+>nn|vx5}YYcg&7ZLJx-~RL^IBel1woxN1PA1rdkmrEVJ4m;}I4;%$OyJN+AOxnY1G;2iPd4kUyiiTk6SM^)MG)0<uP0'
        'sg0Rp(>*K*(OSY0=YSeM!e)S_0br4oqD0ck+xD=ek{Koi!sZGU7-32V{BMY%19R$_u{K0YB(7%vfjMO~5uBqQ7O819;RAD82%JDDR}8`1*?*wU5Go~693@gl'
        'klBCW&PZd3U_znhLbKU_AkR{T96+#Tj1oTk5A0dZIjXBI2M1hEs-iu8aKXirB<3}Tz9!rbxY33hO>w%l)=d7a=kL03CV$rRM;QSqEvyU-=<Lr1JQdwaMI{B#'
        'Z1(T@qnxIyQ4JeNi_gLp1Fi)zN?XD4WTc$<VLg9TaLNS{$b+U7Cs+-zf$9Wdnh7JQnRL&3`ly7wgoZklp+wmE`hh-$4nQbVctOczzJ8!j!9WV5m4tREoBa7e'
        '-?eu&zq^4xtp#dJi4_#_%PD?7&}TSH07I0Jmu3?_&}WkDZR$H3JkI&^fj&rD;q^+W81f>se@`DHgs0%OqykaQZHub`M@cz3Y9I3AvwzPYg2SyGZy%4CD>3_<'
        '0oPKYgiHtyd8ygI=Z__2SuhV7LSA$05M;owHXgR<iJQ=!w`J<(;hytd<{DSu?<$|QskK*^F16{bjahddvVEx0;6s`Dw&|+o&>r^Lox86N?f)X|s#tk<t+8+2'
        '9z7Qyy4@j64SgCFyWrc+_Rt+ouFs3<A@~-jyE9Cds;$Qx$cUn`w=w1Ldg!vt7t<_w?l>~;veWFfK9P`J-n~I@i<>uIy7ltq&6Dh`x~Q5nn7?%UhJ5+v3)y%_'
        'R_(K{Iy>)9vO2h<(JRk2cW-bw-+CMWvFzQdJI`EpXsUM(A=|e5D&>-$)otPGY~$`#o5SXGwcr^Ou`2%+HGAJ~)9hTiy3X(9ujU|o-|bx0bo<q4)U`EYZG1AM'
        ';TF*|QKRup)ne2wsO&r6$@IO+o3?2{T1w?Qcx3aR3=-#m#(VhvF}Q)4t3{knS<R}-n`@+8hFzPxq?oF^pBL?+Dc$aV?$3jN`^aE)^*${4Uht6gRflw4zB?@G'
        'uNvqs-=8}s)$s*b^fs!33(>Qv4Bj*mrSqJ5=WJw=M28OPF{BD%qK#4!6=f(qjY1W1u1>hOI93y1puIU;kPxX0&M7CEC`)w0(j5n8S*jo<o-oDm@InMrDBR{P'
        '6^moBHKBBilf4#2C|S@7Q!!$$m4X%+lL1jFiIyk}8%4ogR6!swS_-DT@CFT~V1Z62@4`hD-d&t*y;9Mang>!~XE5CQ7(6rFyXZ~YKRlt)2`>v|B$&~{Gf6x_'
        '@X8hCYOZM+=5uEiKK|*$C*M8%?U#qYfAhh5{p8orpM3l2@1Onn=)p(p_2X}Te)Q`{kH7!+(bu1>*H6Fr;pu}fpMLf6dVL3t)~?q?<~<ds+x!0~4gWE$u{?+E'
        'w%v6@Y%;PEi<K<`i_)b*7>x`}2F&78V`yQxc^Q4ga*XLz5(xzmhi#%Pj4X=PwI}3Cx9zTqAPohgd=VfaXINPhtO!wftdbGZv{0GGBJ6Q*86ytHGz}<TK>h(6'
        '*d&5OlNRIQQC+<v1}!5AsCo<qW+9KrsH6<bmQoH=s|;!S6iz!5NYX_JhGTAPtXz7280q{P?HJDveZMJFYvPJbEucH!1$X>94Y>xwTn?kW-R0wy%EP_j$6pf5'
        'ei097p6MA*gQJ&t%4S*P+gJKTZ+iOH9_Rf<Lp>6c|7Ft-wcDm&7IRi<t<hMku(M+LT8<TTG(J1*+M>!gcp7zoXmWVt&1L&oT)T1GErw9u&)4bdW3zkq8T|bL'
        '61;#+'
    ),
    'solutions/I009/small_02.json': (
        'c-pO3J+I@&73~f9KM<;Rjkj-S?tI%wVOMDkFOV|w62sxld$c7|k*Me0XShfVq_JV7iva_HKZ>MEkS;(9{~7Ok_h0yoNRiwZCkT)TDg>UZJ9E!HbMElt*Iz4&'
        ')uH$O@vwTcSiQIFo2}ohE>6$8>Vp{i<|dXmeshcnAbqI>kz`t1W|Wdc;Gx?b`=)CV@o|2DNBOtCR7~S*n9-V9AudL++r}%80FG>08%0hTsibh{fGYMGXO}`d'
        '!L=l11tFKq_$R}nyM4E94zVt=<#<>u%}@ViOf#&hjkCmzlw|ZdI}HJx7}rK9rzMxxDs{%ih+9UAGvTBr5@gS?9AK~@gf!fdC1(sj!)ky9W0G6p95NW<@(k+{'
        ')=V*M%sP@%t7&g$fF&_yl~ESF5OWhTc7!cD;H0n$oG3|W*bT6fXpZ1m-XhFSg>g3EcbJ(f<0EzGmLnz&2(a9m2_A_<Ik`Axth8v)v^pP&GnO-JtU%Wtx;rmF'
        'GG`^{hAVEQLmD?PKT_w=8l|{1C;`o%;E_6~xe(TZa={&vP58haXJDI<Ks!Ym-wC%PZaG9rAixOW=IRFWI7ej`Z3DB=#atZ?<lR-xtSUa@nj2*xHxf$IoSz2v'
        'xFBvNa|!~`!c4m-F~Sy#l3J)-AfKzFfjo|W<?eBmXRM})TpGyZSyhfZ2Li2TdLozfh-<?B&=%A#)TCM($%E8M0Z<$wacVlUG?J$+2`QM6&SDpCu6|_CNRp%t'
        's9~US+PxUb`!`2QjNIjdoXn!c8fGp|jNCawZeyT$4W8!W#7G_#Z8VocLKaHTy%Pg@&@=(yTsWo#o2wH8dC)cCI2(r(tC^gu6MDq8fHo!CFL8Y4>IU*aoyh70'
        'wVB^V^>)P3H=H^lxV3PN86U{Y%%U*G;T?|AT%H`*yX!c#aKmlvue&;XczohRU-;H<p7u>Bx@_sqt<U~kbgAgCV{wQZ7<;UX(6xQj9=qeAc=Y()(e`iRzDZ5+'
        'cN~4^4{%#N==aAsIr%gq_AzwZ-LXG~+?^9Nor2IIy}!apX}ZmM33f)|>0Qc2{3`av?Jx2ec;hrI9@Ay<-cU&_ZXe&{59R%PZ$EhF_Wnh2)!a1g6~f<scu&1^'
        '|E=P@M$sIKzPY;YFN#g{r=VZH(LTN>@aG2~;ujSkHT`wri(}jT<`|1zcW81k#nq;({HECYC(ZV_y<9Db#wcv+|B9PK=yrK%uKZ?GJ}TcW!S<ow`=;#=t8-A_'
        'ZLrri<Uk%Dumw@);F+q$lv_|axZ=h1ye-?VZ9!Tt<t}()^FIY-&i@r3;7`t*8;N<fiBp!<EUU7;L&|O3ccssgY5J#S)g9Z~@1K_8I))EV3?{!h#0B3A9<snT'
        'F)vr{k4yTS7Q!nJ*PfI<9f1IMsx?*KR#Zn5ln<O7OWyKYBp;;L0n<|^ob<YqNqU*MGy#!JRcY={e6mPuSg3IFy{lME+(+-VS0wA&a#4E>4XNu|N2M_HVMRPh'
        '8EvH#OTlruNQ?UtTDQm?jI3f!5fc-e!sVcrykc5JoiO3ED^@PaO8BIs)Y0=A4j5#xu=0u`pEB>`O%p#_WOhO86lx<PtGLv#?2uxB5e1(DhP1VT@#JMt6)J)~'
        '8W~8jz_5Akt9mu}w2pJ$S%uI4{<{}{{_cl=e)r?ozg@3ieE)|R-+cb#7k_*9?WgPY^RNH$?E6oj|K*!!fBI~_e)-40zWnyfmtXyUy?(?n1J-M%%7Kc@-P8Xk'
        '4gce|&h0twcHO=o_ofonq@=4NCFL~}JXsY<MO?#b4Eubg2`Yu;@{Ex+Q&0ed;A~x4RaL7yN66QH*S{(PT!0<Zp^A`@w^Y{*x5Fd@vy`g99aNStJpt?1DIqa8'
        'I-+?I^+#O3CJ`Lld?y|c)vHUSXjEbmT~D#fLpY(LI?puH+A|~Sh~a4}Z#;`E>mo+n<hU`IjAlL<IsXQBjAIAmZ|iJLxYJG+&|mMPKRum>a0_8Br%~DM%k!8j'
        '<C7T9?+{DBNJp4wK8Dla7$lynS@!thD?TxVUVd;uzMnDF6EWq_ns(gyU4E&UtIBsWhM~*y$KXwcri!kP`>txrEsn-!NSgof>-U%Tu~>HNcRLKBau~4F(kHWf'
        '{WW}l0-7y;-T'
    ),
    'solutions/I010/small_03.json': (
        'c-pO(OOGT+5y$VA{2fYt+O=k9GxD7v4)%$Q<&`+n-cnXp=1keuRZVyGcy}xxj3q8uh#N>q$d3b@K-`cx_{*^C-EYA^yQ-^t8w(-9XryjcL`6pY;+6gB+iw-c'
        'YCrhluwVVCSbeY^nvHK)SI6gl^-&B%a~I1y-yR|qxVUDPS;3@qk}Jv0sJZXk!_f2{R6flQ@F;(`*Nhovm9*r9Ra{(6!hREPJQV0!XknDo#FcPDE*e!FvI4sn'
        'jtfP~l6HcTQ!*=jHXgg(^_ylN>k?ka{n_Dkd=-b2<5F{u*YO7zPUiWjKvGx<6-7|u+?bPGjB-xO7-6+BQV1bQp5$_pTcaH;Fu|piO3iXL$^}B>f`~h&l+tdN'
        '>rpNRDTxz6NNa89=*=irOh|+9ErSQf&EDBbYyb`CGcB!kL?^Ku#abG{Ny9h67~^y7#76lA95>4+dIlzuJ!z2wXwA;i1kY;0kPpM00UWJo`2^1i#W>3!3UKT!'
        '9@!CN;2{lZf`VGmkecMiTI5_<sA%{x%SU!Z3Lc7FI?fo&`79sdQO+k>Wnlnx#NwWv<W6cSI5278S?G-P2mvV#yN*fF(X)9z(z~pj**!keBSm=8Fe5nwof$6Y'
        'lh|_9lXf@)g~Mj=_y~_QnoDbezR@TgTFg)M4A<nClY}U=nRCM@c*Y^Acu^`8wUvwc37$2KNrn$%fU}4vcG)h9ilMr|#w=|!vf~WBWF6=MF~Q0#cat34NivkR'
        ';;6paJu$+&Y^&M67~uh^L-4t533Qg%M|iLZeg;*kT#j*(i%E`-!bCxG4B)6aJTbyUuPP}}R>r`O#d|Tr<9JPIAVlI2rJXBN=t*uJw_2itP~LObiIE+$Mw|$('
        'uNWGC5l`sQD=2u4o<_}zr7OjR&Z6rz1`Epo<T7w3au)+folV0{9B%tMkMa1-hoSJDZ=VlMDEd6rn|q%pbkV0`xQ)d=wwUd)E<)c8O?T)I`{K#d_ovB!7k5o+'
        'g1?yQTffJ&#e-pYi1RF;x5O@nezQFcN0rM}A?8p*5A*&8TczpS(-G_>#Z2#04&rBVDDHof_rN>Hb@7y67axp~#Nz(x19~hUK6v-hd-o5oiks%H>29F@?&AmQ'
        'y@x+8PG=O&z8IRD+u^EcqdzMB^qubM1A&(xeT;9s_@o(b3tt?%<`;)pZ2NtagDGy>zVdCc@z0vgVROAY1C4Fi)c+NmedxD&Z?1gXmQTv}OVHjAJKuD}esxkB'
        '`WC)+AuCdR#LNQfq`aUy+j3_p$ANn_Kkv$}?>a!sp<D`&H2;%AX8!N;QT*A-xe3ghNt~^$ma;0l3n=$-*Oxw*Ofx($tNzf{e)qf#w=sNtB$#}=k7vBkIOGCr'
        'V?M6j9nSGL9SX19-+Hccm#%E2iX5qALiFAQmdN@ff@jJ`?YvK^))@ZDkn-9mi<wo2y4F-{>ut4UCq6qfYgnkTt-Y&QOypr&d&Om4TN1U$V2~O%BK8^KvSKMn'
        '8EvH#OTm$>(rgwtCZz7naxk)rHIJBBRwgENEvaH!M4j@q&|Fn6$x8U7qtww;jRg^8uw+!lBh8j~@ve!VoLP23>lA7uBCAN^mf=E*fm^^xAumT87$q-*st}RH'
        'h>?LS78sn@zN%MCPV2bXU8?Zq-+uY(Pv8FYAK!le)#vN=tM7jM>gzAR|IJ@teDlS6{qn27zxeKpmw*2H#UFpYUcdg`UtWLn``3T?)q4GeG2zy0rpgh;_4fJy'
        '6T|=L)+s%Q?Y7?ylW!{V8k5XbktY-l6O^oqTt#fc+GtFDLqVmGFz~R|Yo<^E%v-W`WmQ$JE?UUfemlHb1X4K1bf_Xq$Xj0547(=DfMt=YfP%(BhD5-*bwWwk'
        '*l-cai-<qs;x!k+q04vTsj1#PB1NMTi^zJ46>cvgA)=Z%u9{kVW<(t&v!?RKv&eE?#AvZDjlse*OJijFEygk04uij|^Jo&dOU(+myXcQk=gU)v!aUzbWxp#='
        'YpRUTVmSSZIG-2kfZ>_ja9$i^iRWm}bNu*?IWekUf3%0a9~h`dFy#*p?b!Nl{!y_+m3O|vH5`|we3Pc-Msjo5^;J`D&>8J$Gwc8S!}IBJcIw7&x7b1DxL@a!'
        'kF)OWxA6Zjmdk&1'
    ),
}

_COMPONENTS = {
    'generator.py': _define_generator,
    '_shared/native_batch_runtime.py': _define__shared_native_batch_runtime,
    '_shared/source_paths.py': _define__shared_source_paths,
    'solver_code/solver.py': _define_solver_code_solver,
    'solver_code/solver_support.py': _define_solver_code_solver_support,
}

"""Original P^M with one explicit delivery-time promise per service zone."""
import argparse
import base64
import json
import math
import os
from pathlib import Path
import random
import time
import zlib
import numpy as np


def promise_constants(d):
    M=d["M"]
    if type(M) is not int or M<1:raise ValueError("Invalid service zone count")
    i=np.arange(1,M+1,dtype=float);root=np.sqrt(i)
    A=2*d["lambda"]*d["m"]*np.sum(1/root)/math.sqrt(M)
    B=2*d["lambda"]*d["alpha"]*(2*root.sum()-np.sum(1/root))/M**1.5
    if min(A,B,d["k"])<=0:raise ValueError("Expected positive costs and demand")
    z=A/(5*B);H=4*A/5*(math.pi*z)**.25
    return float(A),float(B),float(z),float(H),i


def promise_pack(point):
    return base64.b64encode(zlib.compress(np.asarray(point,dtype="<f8").tobytes(),6)).decode("ascii")


def promise_unpack(text,N):
    inflater=zlib.decompressobj();raw=inflater.decompress(base64.b64decode(text,validate=True),8*N+1)
    if len(raw)!=8*N or not inflater.eof or inflater.unused_data or inflater.unconsumed_tail:raise ValueError("Invalid delivery-time vector")
    arr=np.frombuffer(raw,dtype="<f8")
    if not np.isfinite(arr).all():raise ValueError("Nonfinite original policy or zone promise")
    return arr


def check_promises(d,candidate):
    try:
        A,B,_,_,i=promise_constants(d);point=promise_unpack(candidate["zone_time_primal"],d["M"]+3)
        n,w,beta=point[:3];tau=point[3:]
        if min(n,w,beta)<0 or n*beta>math.pi+1e-7:raise ValueError("Invalid original service policy")
        if n==0 or beta==0 or w==0:
            delta=np.max(np.abs(tau));profit=-d["k"]*n*n
        else:
            delta=np.max(np.abs(tau-i*(beta/(w*d["M"]))))
            profit=n*(A*math.sqrt(beta*w)-B*math.sqrt(w**5*beta**3))-d["k"]*n*n
        return dict(passed=bool(delta<=1e-7 and abs(profit-candidate["objective"])<=1e-7),zone_count=len(tau),
                    max_original_promise_error=float(delta),objective_recomputed=float(profit))
    except (KeyError,TypeError,ValueError,OverflowError,zlib.error) as exc:return dict(passed=False,errors=[str(exc)])


def build_promises(M,seed):
    rng=random.Random(seed);rate=rng.uniform(.8,2.8);margin=rng.uniform(1.5,4.5);speed=rng.uniform(.8,1.8);n=rng.uniform(3,14)
    beta=math.pi/n
    d={"zone_promise_layout":"original-circular-zones-v1","M":M,"lambda":rate,"m":margin,"alpha":1.,"k":1.,"seed":seed}
    a,b,_,_,_=promise_constants(d)
    d["alpha"]=a/(5*b*speed**2*beta)
    _,_,_,H,_=promise_constants(d);d["k"]=(3*H/8)*n**(-1.25)
    return d


def solve_promises(d,deadline):
    import gurobipy as gp
    from scipy.sparse import coo_matrix
    A,B,z,H,i=promise_constants(d);M=d["M"];k=d["k"]
    n0=(3*H/(8*k))**.8;best=H*n0**.75-k*n0*n0
    # Source dominance first optimizes speed at each coverage and makes n*beta=pi.
    # Any n with a better objective must be in this interval (use the attainable reference profit).
    lo=(.98*best/H)**(4/3);hi=(H/k)**.8
    scale=math.pi**1.5/math.sqrt(z)
    rows=np.arange(M,dtype=np.int32);slope=(i/M)*scale
    mat=coo_matrix((np.r_[-slope,np.ones(M)],(np.tile(rows,2),np.r_[np.full(M,2,dtype=np.int32),rows+3])),shape=(M,M+3)).tocsr()
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag",0);env.start()
        with gp.Model("P39_profiled_profit_with_original_zone_delivery_times",env=env) as model:
            model.Params.Threads=2;model.Params.NonConvex=2;model.Params.FeasibilityTol=1e-9
            v=model.addMVar(M+3,lb=np.r_[lo,lo**.75,hi**-1.5,np.zeros(M)],ub=np.r_[hi,hi**.75,lo**-1.5,np.full(M,scale*lo**-1.5)])
            model.addGenConstrPow(v[0].item(),v[1].item(),.75,options="FuncNonlinear=1")
            model.addGenConstrPow(v[0].item(),v[2].item(),-1.5,options="FuncNonlinear=1")
            model.addMConstr(mat,v,"=",np.zeros(M))
            model.setObjective(H*v[1]-k*v[0]*v[0],gp.GRB.MAXIMIZE)
            v.Start=np.r_[n0,n0**.75,n0**-1.5,slope*n0**-1.5]
            model.Params.BestObjStop=best-1e-9;model.Params.TimeLimit=max(.001,deadline-time.monotonic());model.optimize()
            if not model.SolCount:raise ValueError("Original explicit zone-promise problem has no native incumbent")
            raw=v.X;n=raw[0];beta=math.pi/n;omega=math.sqrt(z/beta);obj=n*(A*math.sqrt(beta*omega)-B*math.sqrt(omega**5*beta**3))-k*n*n
            native=dict(variables=model.NumVars,constraints=model.NumConstrs+model.NumGenConstrs,linear_constraints=model.NumConstrs,
                        general_constraints=model.NumGenConstrs,raw_status=model.Status,scope="All M distinct zone promises are native Gurobi columns. Two auxiliary powers replace speed and coverage in the original exact profile.")
            answer=dict(status="optimal" if abs(obj-best)<=1e-7 else "feasible",objective=float(obj),best_bound=float(best),
                zone_time_primal=promise_pack(np.r_[n,omega,beta,raw[3:]]),
                solver_metadata=dict(source_variables=M+3,source_constraints=M+1,reduced_model=native,solver_seconds=model.Runtime))
    if not check_promises(d,answer)["passed"]:raise ValueError("Source zone promises or profit failed")
    return answer


def run_promises():
    p=argparse.ArgumentParser();p.add_argument("--zone-times",action="store_true");p.add_argument("--scale",choices=["large"],default="large")
    p.add_argument("--size",type=int,required=True);p.add_argument("--seed",type=int,required=True);p.add_argument("--time-limit",type=float,default=3600);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
    if not 0<a.time_limit<=3600:raise ValueError("Invalid solve budget")
    end=min(time.monotonic()+a.time_limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    d=build_promises(a.size,a.seed);ans=solve_promises(d,end);ans["validation"]=check_promises(d,ans)
    if time.monotonic()>=end:raise TimeoutError("Total generation/solve budget")
    a.out.mkdir(parents=True,exist_ok=True)
    for name,item in (("instance",d),("solution",ans)):(a.out/(name+".json")).write_text(json.dumps(item,separators=(",",":"),allow_nan=False),encoding="utf8")


if __name__ == '__main__' and '--zone-times' in _sys.argv:
    run_promises()
    raise SystemExit(0)

if __name__ == '__main__':
    _key = 'generator.py'
    if len(_sys.argv) > 2 and _sys.argv[1] == '--_component':
        _key = _sys.argv[2]
        _sys.argv = [str(_SCRIPT)] + _sys.argv[3:]
    _load_component(_key, '__main__')
