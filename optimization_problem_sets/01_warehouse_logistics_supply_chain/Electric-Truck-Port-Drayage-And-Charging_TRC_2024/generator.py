#!/usr/bin/env python3
"""P0163: generate instances, solve them, and check feasibility.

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
_PROBLEM_ID = 'P0163'
_SOURCE_MANIFEST = {'id': 'P0163', 'solver': 'solver_code/solver_repaired.py'}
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
        _run_followon_generated=_run_followon_generated,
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
    global Path, build, calibrate, json, problem_id, problem_root, run, solver_path, sys
    from pathlib import Path
    import sys
    pass
    from source_paths import problem_root, problem_id, solver_path
    import json
    from pathlib import Path
    import sys
    from seeded_driver import run

    def corridor_data(raw,count,r):
        """Model one shared depot access road with separate terminal spurs and local bypasses."""
        original=raw['nodes'];dep=next(n['id'] for n in original if n['type']=='warehouse')
        ports=[n['id'] for n in original if n['type']=='port']
        nodes=list(original);main=[]
        for i in range(count):
            label=f'waypoint{i}';main.append(label)
            nodes.append(dict(id=label,type='waypoint',has_charging_station=True,num_chargers=1,coordinates={'x':i,'y':r.randrange(3)}))
        edges=[]
        def connect(a,b,longer=False):
            for u,v in ((a,b),(b,a)):
                duration=r.randint(3,5) if longer else r.randint(1,3)
                edges.append(dict(**{'from':u,'to':v},travel_time_empty=duration,travel_time_loaded=duration,travel_time=duration,
                                  energy_consumption_empty=r.uniform(.7,1.3),energy_consumption_loaded=r.uniform(1.3,2.2),distance=r.uniform(.08,.19)*(2 if longer else 1)))
        route=[dep]+main
        for a,b in zip(route,route[1:]):connect(a,b)
        for port in ports:connect(main[-1],port)
        for k in (count//3,2*count//3):connect(main[k],main[k+2],True)
        horizon=6*(count+4)+180;tariff=raw['time_of_use_factors'];L=len(tariff)-1
        raw.update(nodes=nodes,edges=edges,time_horizon=horizon,charging_grid_encoding='visited_node_by_source_period_little_endian_bits',
                   time_of_use_factors={str(t):tariff[str(t%L)] for t in range(horizon+1)})
        for v in raw['vehicles']:
            v['initial_energy']*=r.uniform(.65,.95);v['driver_shift_end']=horizon
        for d in raw['transport_demands']:d['expected_delivery_time']=2*count+int(d['expected_delivery_time'])
        return raw

    def dispatch_fleet_input(raw,size,r):
        horizon=540
        trucks=raw['vehicles'];products=raw['transport_demands']
        # Two ports share the original road graph and finite chargers at the warehouse.
        # The main outbound customer book contains different due dates and penalties.
        primary=[];demand=[]
        for i in range(size):
            energy=r.uniform(31.,40.) if i%20==0 else r.uniform(70.,100.)
            vehicle=dict(trucks[0],id=f'Truck{i+1}',initial_energy=energy,available_from=r.randrange(0,180),driver_shift_end=horizon)
            order=dict(products[0],id=f'Booking{i+1}',quantity=1,expected_delivery_time=r.randrange(4,185),penalty_per_time_unit=5+i/(size+1))
            primary.append(vehicle);demand.append(order)
        sec=dict(trucks[1],driver_shift_end=horizon,initial_energy=r.uniform(74.,94.))
        primary.append(sec);demand.append(dict(products[1],quantity=1))
        tariff=raw['time_of_use_factors'];periods=len(tariff)-1
        raw.update(vehicles=primary,transport_demands=demand,time_horizon=horizon,
                   time_of_use_factors={str(t):tariff[str(t%periods)] for t in range(horizon+1)},
                   charging_grid_encoding='visited_node_by_source_period_little_endian_bits',
                   fleet_dispatch={'principal_depot':trucks[0]['designated_depot'],'principal_port':trucks[0]['designated_port'],
                       'description':'Concurrent full-container bookings of a common depot, two terminals, finite shared chargers and staggered truck availabilities.'})
        return raw



    def build(base,n,r):
        raw=_template_json(_template_files('instances/I001')[0])
        if n>=1000:return dispatch_fleet_input(raw,n,r)
        if n>=300:return corridor_data(raw,n,r)
        hubs=raw["nodes"];edges=raw["edges"];endpoints=[x["id"] for x in hubs]
        for i in range(n):
            label=f"waypoint{i}";a,b=r.sample(endpoints,2)
            hubs.append(dict(id=label,type="waypoint",has_charging_station=True,num_chargers=1,coordinates={"x":r.randrange(15),"y":r.randrange(15)}))
            for start,finish in [(a,label),(label,a),(b,label),(label,b)]:
                delta=r.randint(1,3)
                edges.append(dict(**{"from":start,"to":finish},travel_time_empty=delta,travel_time_loaded=delta,
                            energy_consumption_empty=r.randint(3,11),energy_consumption_loaded=r.randint(7,15),distance=r.uniform(2,6),travel_time=delta))
        for v in raw["vehicles"]:v["initial_energy"]*=r.uniform(.65,.95)
        return raw
    def calibrate(raw,sol,v):
        if raw.get('fleet_dispatch'):
            for truck in raw['vehicles']:
                last=max(e['end'] for e in sol['plans'][truck['id']]['events'])
                truck['driver_shift_end']=min(raw['time_horizon'],last+480)
            return {'criterion':'Documented maximum duty shift with an eight-hour operating reserve after the calibrated itinerary.', 'fleet_size':len(raw['vehicles'])}
        for truck in raw["vehicles"]:
            events=sol["plans"][truck["id"]]["events"]
            if events:truck["driver_shift_end"]=max(ev["end"] for ev in events)
        return {"criterion":"Shift limits equal the last occupied period in each truck itinerary","shift_ends":[x["driver_shift_end"] for x in raw["vehicles"]]}
    if __name__=="__main__":run("P0163",{"small":1,"medium":4,"large":1000},build,calibrate)


# ========================================================================
# _shared/constraint_validation.py: complete in-file implementation
# ========================================================================
def _define__shared_constraint_validation():
    global Counter, __doc__, _logistic, _violation, audit_gurobi_model, checked_optimize, math, require_gurobi_feasible, validate_gurobi_model
    __doc__ = """Explicit checks of every constraint stored in a Gurobi model.

    This is not a proof that the coded model equals a paper/TeX model. That
    correspondence must be reviewed separately. Unknown constraints fail closed.
    Only numerical feasibility is checked here; optimality is not inferred.
    """
    import math
    from collections import Counter

    def _violation(lhs, sense, rhs):
        if sense == '=':
            return abs(lhs - rhs)
        if sense == '<':
            return max(0.0, lhs - rhs)
        if sense == '>':
            return max(0.0, rhs - lhs)
        raise ValueError('Unknown constraint sense: ' + str(sense))

    def _logistic(x):
        if x >= 0:
            return 1.0 / (1.0 + math.exp(-x))
        e = math.exp(x)
        return e / (1.0 + e)

    def audit_gurobi_model(model, values=None, tolerance=1e-5,
                           integer_tolerance=1e-5, max_failures=50):
        """Recompute linear/quadratic/general/SOS constraints and all domains.

        values may be a complete name->number mapping or a vector in getVars()
        order; if omitted, the incumbent is inspected. There is no relative
        tolerance and no reliance on the solver's status or ConstrVio attribute.
        """
        from gurobipy import GRB
        if not (math.isfinite(tolerance) and tolerance > 0 and
                math.isfinite(integer_tolerance) and integer_tolerance > 0):
            raise ValueError('Finite positive tolerances required')
        model.update()
        variables = model.getVars()
        expected = {'variables': len(variables), 'linear': model.NumConstrs,
                    'quadratic': model.NumQConstrs, 'general': model.NumGenConstrs,
                    'sos': model.NumSOS}
        checked = Counter()
        failures, unsupported = [], []
        failed_count = 0
        maximum = 0.0

        def add(kind, name, residual, tol=tolerance):
            nonlocal failed_count, maximum
            checked[kind] += 1
            residual = float(residual)
            if not math.isfinite(residual):
                failed = True
                shown = None
            else:
                residual = max(0.0, residual)
                maximum = max(maximum, residual)
                failed = residual > tol
                shown = residual
            if failed:
                failed_count += 1
                if len(failures) < max_failures:
                    failures.append({'kind': kind, 'name': str(name),
                                     'violation': shown, 'tolerance': tol})

        def result():
            counts = {k: checked[k] for k in expected}
            complete = counts == expected and not unsupported
            return {'passed': complete and failed_count == 0,
                    'complete_for_coded_model': complete,
                    'tex_equivalence_proved': False, 'expected': expected,
                    'checked': counts, 'domain_checks': checked['domain'],
                    'constraint_type_counts': dict(checked),
                    'tolerance': tolerance, 'integer_tolerance': integer_tolerance,
                    'max_violation': maximum, 'failed_check_count': failed_count,
                    'failures': failures, 'unsupported': unsupported,
                    'method': 'recomputed_constraints_and_domains'}

        if values is None:
            if model.SolCount <= 0:
                unsupported.append({'kind': 'solution', 'reason': 'no incumbent'})
                return result()
            numbers = model.getAttr('X', variables)
        elif isinstance(values, dict):
            names = [v.VarName for v in variables]
            if len(set(names)) != len(names):
                unsupported.append({'kind': 'solution', 'reason': 'duplicate variable names; use a vector'})
                return result()
            absent = [n for n in names if n not in values]
            if absent:
                unsupported.append({'kind': 'solution', 'reason': 'missing variables',
                                    'count': len(absent), 'examples': absent[:20]})
                return result()
            numbers = [values[n] for n in names]
        else:
            numbers = list(values)
            if len(numbers) != len(variables):
                unsupported.append({'kind': 'solution', 'reason': 'wrong vector length'})
                return result()
        try:
            numbers = [float(x) for x in numbers]
            if any(not math.isfinite(x) for x in numbers):
                raise ValueError('nonfinite candidate values')
        except (ValueError, TypeError, OverflowError) as exc:
            unsupported.append({'kind': 'solution', 'reason': str(exc)})
            return result()

        def value(v):
            return numbers[v.index]

        def lin(expr):
            return math.fsum([expr.getConstant()] +
                             [expr.getCoeff(i) * value(expr.getVar(i))
                              for i in range(expr.size())])

        def quad(expr):
            return math.fsum([lin(expr.getLinExpr())] +
                             [expr.getCoeff(i) * value(expr.getVar1(i)) * value(expr.getVar2(i))
                              for i in range(expr.size())])

        def nl(opcodes, data, parents):
            children = [[] for _ in opcodes]
            roots = []
            for i, p in enumerate(parents):
                if p == -1:
                    roots.append(i)
                elif 0 <= p < i:
                    children[p].append(i)
                else:
                    raise ValueError('Invalid NL tree topology')
            if len(roots) != 1:
                raise ValueError('NL expression must have one root')
            out = [None] * len(opcodes)
            unary = {GRB.OPCODE_UMINUS: lambda x: -x, GRB.OPCODE_SQUARE: lambda x: x*x,
                     GRB.OPCODE_SQRT: math.sqrt, GRB.OPCODE_SIN: math.sin,
                     GRB.OPCODE_COS: math.cos, GRB.OPCODE_TAN: math.tan,
                     GRB.OPCODE_EXP: math.exp, GRB.OPCODE_LOG: math.log,
                     GRB.OPCODE_LOG2: math.log2, GRB.OPCODE_LOG10: math.log10,
                     GRB.OPCODE_LOGISTIC: _logistic}
            if hasattr(GRB, 'OPCODE_TANH'):
                unary[GRB.OPCODE_TANH] = math.tanh
            for i in reversed(range(len(opcodes))):
                op = opcodes[i]
                a = [out[j] for j in children[i]]
                if op == GRB.OPCODE_CONSTANT:
                    v = float(data[i])
                elif op == GRB.OPCODE_VARIABLE:
                    v = value(data[i])
                elif op == GRB.OPCODE_PLUS:
                    v = math.fsum(a)
                elif op == GRB.OPCODE_MULTIPLY:
                    v = math.prod(a)
                elif op == GRB.OPCODE_MINUS and len(a) == 2:
                    v = a[0] - a[1]
                elif op == GRB.OPCODE_DIVIDE and len(a) == 2:
                    v = a[0] / a[1]
                elif op == GRB.OPCODE_POW and len(a) == 2:
                    v = math.pow(a[0], a[1])
                elif op == getattr(GRB, 'OPCODE_SIGNPOW', -100) and len(a) == 2:
                    v = math.copysign(math.pow(abs(a[0]), a[1]), a[0])
                elif op in unary and len(a) == 1:
                    v = unary[op](a[0])
                else:
                    raise ValueError('Unsupported NL opcode/arity: ' + str((op, len(a))))
                if not math.isfinite(v):
                    raise ValueError('Nonfinite NL expression')
                out[i] = v
            return out[roots[0]]

        for v, x in zip(variables, numbers):
            checked['variables'] += 1
            typ = v.VType
            if typ not in (GRB.CONTINUOUS, GRB.INTEGER, GRB.BINARY, GRB.SEMICONT, GRB.SEMIINT):
                unsupported.append({'kind': 'variable', 'name': v.VarName, 'type': typ})
                continue
            bounds = max(0.0, v.LB-x, x-v.UB)
            if typ in (GRB.SEMICONT, GRB.SEMIINT):
                bounds = min(abs(x), bounds)
            add('domain', v.VarName + ':bounds', bounds)
            if typ in (GRB.INTEGER, GRB.BINARY, GRB.SEMIINT):
                add('domain', v.VarName + ':integer', abs(x-round(x)), integer_tolerance)
            if typ == GRB.BINARY:
                add('domain', v.VarName + ':binary', min(abs(x), abs(x-1)), integer_tolerance)
        for c in model.getConstrs():
            try:
                add('linear', c.ConstrName, _violation(lin(model.getRow(c)), c.Sense, c.RHS))
            except Exception as exc:
                unsupported.append({'kind': 'linear', 'name': c.ConstrName, 'reason': str(exc)})
        for c in model.getQConstrs():
            try:
                add('quadratic', c.QCName, _violation(quad(model.getQCRow(c)), c.QCSense, c.QCRHS))
            except Exception as exc:
                unsupported.append({'kind': 'quadratic', 'name': c.QCName, 'reason': str(exc)})
        for i, c in enumerate(model.getSOSs()):
            try:
                typ, vs, weights = model.getSOS(c)
                order = sorted(range(len(vs)), key=lambda k: weights[k])
                active = [j for j, k in enumerate(order) if abs(value(vs[k])) > integer_tolerance]
                if typ == 1:
                    violation = max(0, len(active)-1)
                elif typ == 2:
                    violation = max(0, len(active)-2,
                                    int(len(active) == 2 and active[1] != active[0]+1))
                else:
                    raise ValueError('Unknown SOS type')
                add('sos', str(i), violation)
            except Exception as exc:
                unsupported.append({'kind': 'sos', 'name': str(i), 'reason': str(exc)})

        for c in model.getGenConstrs():
            kind, name = c.GenConstrType, c.GenConstrName
            try:
                if kind in (GRB.GENCONSTR_MAX, GRB.GENCONSTR_MIN):
                    f = model.getGenConstrMax if kind == GRB.GENCONSTR_MAX else model.getGenConstrMin
                    r, vs, constant = f(c)
                    args = [value(v) for v in vs] + [constant]
                    target = (max if kind == GRB.GENCONSTR_MAX else min)(args)
                    residual = abs(value(r)-target)
                elif kind == GRB.GENCONSTR_ABS:
                    r, v = model.getGenConstrAbs(c)
                    residual = abs(value(r)-abs(value(v)))
                elif kind in (GRB.GENCONSTR_AND, GRB.GENCONSTR_OR):
                    f = model.getGenConstrAnd if kind == GRB.GENCONSTR_AND else model.getGenConstrOr
                    r, vs = f(c)
                    for v in [r]+vs:
                        add('domain', name+':'+v.VarName+':logical', min(abs(value(v)), abs(value(v)-1)), integer_tolerance)
                    target = (all if kind == GRB.GENCONSTR_AND else any)(round(value(v)) == 1 for v in vs)
                    residual = abs(value(r)-int(target))
                elif kind == GRB.GENCONSTR_NORM:
                    r, vs, which = model.getGenConstrNorm(c)
                    a = [abs(value(v)) for v in vs]
                    if which == 0:
                        target = sum(x > integer_tolerance for x in a)
                    elif which == 1:
                        target = math.fsum(a)
                    elif which == 2:
                        target = math.hypot(*a)
                    elif which >= GRB.INFINITY:
                        target = max(a, default=0.0)
                    else:
                        raise ValueError('Unsupported norm')
                    residual = abs(value(r)-target)
                elif kind == GRB.GENCONSTR_INDICATOR:
                    binary, active, expr, sense, rhs = model.getGenConstrIndicator(c)
                    x = value(binary)
                    add('domain', name+':indicator_binary', min(abs(x), abs(x-1)), integer_tolerance)
                    residual = _violation(lin(expr), sense, rhs) if round(x) == int(active) else 0.0
                elif kind == GRB.GENCONSTR_PWL:
                    xvar, yvar, xs, ys = model.getGenConstrPWL(c)
                    x, y = value(xvar), value(yvar)
                    candidates = []
                    for j in range(len(xs)-1):
                        if xs[j] < xs[j+1] and xs[j]-tolerance <= x <= xs[j+1]+tolerance:
                            candidates.append(abs(y-(ys[j]+(ys[j+1]-ys[j])*(x-xs[j])/(xs[j+1]-xs[j]))))
                    for xx, yy in zip(xs, ys):
                        if abs(x-xx) <= tolerance:
                            candidates.append(abs(y-yy))
                    if x < xs[0]:
                        j = next(k for k in range(1, len(xs)) if xs[k] > xs[0])
                        candidates.append(abs(y-(ys[0]+(ys[j]-ys[0])*(x-xs[0])/(xs[j]-xs[0]))))
                    if x > xs[-1]:
                        j = next(k for k in reversed(range(len(xs)-1)) if xs[k] < xs[-1])
                        candidates.append(abs(y-(ys[-1]+(ys[-1]-ys[j])*(x-xs[-1])/(xs[-1]-xs[j]))))
                    if not candidates:
                        raise ValueError('PWL point could not be evaluated')
                    residual = min(candidates)
                elif kind == GRB.GENCONSTR_NL:
                    r, opcodes, data, parent = model.getGenConstrNLAdv(c)
                    residual = abs(value(r)-nl(opcodes, data, parent))
                else:
                    specs = {
                        GRB.GENCONSTR_POLY: ('Poly', None),
                        GRB.GENCONSTR_EXP: ('Exp', math.exp),
                        GRB.GENCONSTR_EXPA: ('ExpA', lambda x, a: math.pow(a, x)),
                        GRB.GENCONSTR_LOG: ('Log', math.log),
                        GRB.GENCONSTR_LOGA: ('LogA', lambda x, a: math.log(x)/math.log(a)),
                        GRB.GENCONSTR_POW: ('Pow', math.pow),
                        GRB.GENCONSTR_SIN: ('Sin', math.sin),
                        GRB.GENCONSTR_COS: ('Cos', math.cos),
                        GRB.GENCONSTR_TAN: ('Tan', math.tan),
                        GRB.GENCONSTR_LOGISTIC: ('Logistic', _logistic)}
                    if kind not in specs:
                        raise ValueError('Unsupported general constraint type: '+str(kind))
                    suffix, func = specs[kind]
                    x, y, *parameters = getattr(model, 'getGenConstr'+suffix)(c)
                    if suffix == 'Poly':
                        target = 0.0
                        for coefficient in parameters[0]:
                            target = target*value(x)+coefficient
                    else:
                        target = func(value(x), *parameters)
                    residual = abs(value(y)-target)
                add('general', name, residual)
            except Exception as exc:
                unsupported.append({'kind': 'general', 'name': name, 'type': int(kind), 'reason': str(exc)})
        return result()

    validate_gurobi_model = audit_gurobi_model

    def require_gurobi_feasible(model, **kwargs):
        report = audit_gurobi_model(model, **kwargs)
        model._full_constraint_validation = report
        if not report['passed']:
            raise ValueError('Constraint validation failed: '+repr(report))
        return report

    def checked_optimize(model, *args, **kwargs):
        """Drop-in optimize wrapper. A missing incumbent is never called feasible."""
        value = model.optimize(*args, **kwargs)
        if model.SolCount:
            require_gurobi_feasible(model)
        else:
            model._full_constraint_validation = audit_gurobi_model(model)
        return value


# ========================================================================
# _shared/seeded_driver.py: complete in-file implementation
# ========================================================================
def _define__shared_seeded_driver():
    global Path, ROOT, __doc__, argparse, copy, importlib, inspect, json, load, math
    global problem_id, problem_root, random, run, solver_path, sys
    from source_paths import problem_root, problem_id, solver_path
    __doc__ = """Build a pilot model, calibrate physical limits from its witness, then solve and check again."""
    import argparse
    import copy
    import importlib.util
    import inspect
    import json
    import math
    from pathlib import Path
    import random
    import sys

    ROOT=Path(__file__).resolve().parent

    def load(path,name):
        spec=_inline_spec(name,path)
        mod=importlib.util.module_from_spec(spec)
        sys.modules[name]=mod
        spec.loader.exec_module(mod)
        return mod

    def run(pid,sizes,build,calibrate):
        ap=argparse.ArgumentParser(description=f"Generate and solve {pid} synthetic instances.")
        ap.add_argument("--batch",action="store_true")
        ap.add_argument("--level",choices=("small","medium","large"),default="small")
        ap.add_argument("--size",type=int)
        ap.add_argument("--seed",type=int,default=460100+int(pid[1:]))
        ap.add_argument("--time-limit",type=float,default=3600)
        ap.add_argument("--out",type=Path)
        args=ap.parse_args()
        if args.time_limit<=0 or (args.size is not None and args.size<1):
            ap.error("Size and solve seconds must be positive")
        base=problem_root(pid)
        manifest=_source_manifest()
        path=base/manifest["solver"]
        pass
        import gurobipy as gp
        native_model=gp.Model
        core=load(path,"native_"+pid)
        physical=pid in ("P0204","P0110","P0123","P0154","P0158","P0163","P0177")
        aud=load(ROOT/"constraint_validation.py","seeded_auditor")
        import time
        def remaining():
            residual=deadline-time.monotonic()
            if residual<=0:raise TimeoutError('Total solve limit reached')
            return residual
        def solve(data,start=None):
            evidence={}
            if physical:
                result=core.solve(data,time_limit=remaining())
                chk=result.get("complete_model_validation",result.get("validation",{}))
                if not chk.get("passed"):raise ValueError(result.get("status"))
                return result,evidence
            class InspectedModel(native_model):
                def optimize(self,*aa,**kk):
                    self.update()
                    self.Params.OutputFlag=0
                    self.Params.TimeLimit=remaining()
                    self.Params.Threads=1
                    if start is not None:
                        audit=aud.audit_gurobi_model(self,start)
                        if not audit["passed"]:raise ValueError(audit)
                        evidence["reference_validation"]=audit
                        for v in self.getVars():v.Start=start[v.VarName]
                    super().optimize(*aa,**kk)
                    if not self.SolCount:raise ValueError(f"No incumbent for {pid}: {self.Status}")
                    values={v.VarName:v.X for v in self.getVars()}
                    audit=aud.audit_gurobi_model(self,values)
                    if not audit["passed"]:raise ValueError(audit)
                    gap=self.MIPGap if self.IsMIP else 0
                    evidence.update(variables=values,validation=audit,objective=self.ObjVal,
                                    status_code=self.Status,gap=gap if math.isfinite(gap) else None)
            gp.Model=InspectedModel
            try:
                kwargs={"time_limit":remaining()} if "time_limit" in inspect.signature(core.solve).parameters else {}
                result=core.solve(data,**kwargs)
            finally:gp.Model=native_model
            if not evidence or not evidence["validation"]["passed"]:raise ValueError("No audited model")
            if any(isinstance(v,dict) and v.get("passed") is False for v in result.values()):
                raise ValueError("Native verification failed")
            return result,evidence
        tiers=["small"]*3+["medium"]*4+["large"]*3 if args.batch else [args.level]
        for i,level in enumerate(tiers):
            seed=args.seed+i
            n=args.size or sizes[level]
            pilot=build(base,n,random.Random(seed))
            started=time.monotonic();deadline=started+min(3600,args.time_limit)
            result,audit=solve(pilot)
            final=copy.deepcopy(pilot)
            changed=calibrate(final,result,audit.get("variables",{}))
            if physical:
                import time
                if pid=="P0204":proof=core.validate(final,result,time.monotonic()+args.time_limit)
                elif pid=="P0110":proof=core.validate(final,result["solution"])
                elif pid=="P0163":proof=core.validate(final,result)
                elif pid=="P0158":proof=core._check.check_solution(final,result)
                else:proof=core._validation.check_solution(final,result)
                if not proof["passed"]:raise ValueError(proof)
            incumbent,finalaudit=solve(final,audit.get("variables"))
            incumbent["timing"]=dict(total_solve_limit_seconds=min(3600,args.time_limit),elapsed_seconds=time.monotonic()-started)
            if not physical:
                proof=finalaudit.pop("reference_validation")
                incumbent["full_native_audit"]=finalaudit
            witness={"seed":seed,"size":n,"level":level,"calibration":changed,
                     "variables":audit.get("variables",result),"validation_against_final_model":proof}
            out=args.out or problem_root(pid)/"data_instances/generated"
            folder=out/f"I{i+1:03}" if args.batch else out
            folder.mkdir(parents=True,exist_ok=True)
            for nm,obj in (("instance",final),("solution",incumbent),("witness",witness)):
                (folder/f"{nm}.json").write_text(json.dumps(obj,indent=2,ensure_ascii=False,allow_nan=False),"utf8")
            if level == "large":
                incumbent = _run_followon_generated(pid, folder, final, incumbent, core, started, min(3600,args.time_limit))
            print(pid,folder.name,level,incumbent.get("status"),flush=True)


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
# solver_code/solver_repaired.py: complete in-file implementation
# ========================================================================
def _define_solver_code_solver_repaired():
    global Counter, __doc__, all_paths, argparse, args, build_vehicle, copy, data, defaultdict, itertools
    global json, k, math, out, parser, result, solve, time, units_of, validate, charging_decisions
    __doc__ = """Source-scope fixed depot/port JRC feasible-plan search.

    Search is a bounded constructive heuristic, not a reduced mathematical model or
    an optimality certificate. The independent validator checks the full repaired
    source-scope model. Historical general-OD code is not called.
    """
    import argparse
    import copy
    import itertools
    import json
    import math
    import time
    from collections import Counter, defaultdict

    def units_of(data):
        return [dict(d, unit_id=f"{d['id']}_{i+1}") for d in data["transport_demands"]
                for i in range(int(d["quantity"]))]

    def all_paths(nodes, roads, origin, destination):
        adjacency = defaultdict(list)
        for r in roads:
            adjacency[r["from"]].append(r["to"])
        answer = []
        def visit(path):
            if path[-1] == destination:
                answer.append(path)
                return
            for n in adjacency[path[-1]]:
                if n not in path:
                    visit(path + [n])
        visit([origin])
        return answer

    def build_vehicle(data, vehicle, order, occupancy, route_rank, charge_policy=None):
        nodes = {n["id"]: n for n in data["nodes"]}
        roads = {(r["from"], r["to"]): r for r in data["edges"]}
        home, port = vehicle["designated_depot"], vehicle["designated_port"]
        rate = data["charging_parameters"]["charging_rate_per_time_unit"]
        horizon = min(data["time_horizon"], vehicle.get("driver_shift_end", data["time_horizon"]))
        cap = vehicle["battery_capacity"]
        if not order:
            return {"vehicle": vehicle["id"], "trips": [], "events": [], "unused": True}, occupancy
        position = home
        clock = int(vehicle.get("available_from", 0))
        soc = float(vehicle["initial_energy"])
        trips, events = [], []
        occupancy = dict(occupancy)
        pending = list(order)
        path_cache = {}
        while pending or position != home:
            destination = port if position == home else home
            job = pending[0] if pending and pending[0]["origin"] == position else None
            if job and job["destination"] != destination:
                return None
            loaded = job is not None
            suffix = "loaded" if loaded else "empty"
            paths = path_cache.setdefault((position, destination),
                                         all_paths(nodes, data["edges"], position, destination))
            paths = sorted(paths, key=lambda path: (
                sum(roads[a, b]["travel_time"] for a, b in zip(path, path[1:])),
                sum(roads[a, b]["energy_consumption_" + suffix] for a, b in zip(path, path[1:])),
                tuple(path)))
            # Route rank only changes heuristic construction. All simple paths
            # remain part of the current mathematical model.
            rank = route_rank(len(trips)) if callable(route_rank) else route_rank
            paths = paths[rank % len(paths):] + paths[:rank % len(paths)]
            selected = None
            for path in paths:
                t, e = clock, soc
                local_occ = dict(occupancy)
                local_events = []
                feasible = True
                for j, (a, b) in enumerate(zip(path, path[1:])):
                    edge = roads[a, b]
                    needed = edge["energy_consumption_" + suffix]
                    can_charge = (bool(trips) or j>0) and nodes[a]['has_charging_station']
                    padding, waiting = charge_policy(len(trips),a) if charge_policy and can_charge else (0,0)
                    shortage = e + 1e-9 < needed
                    if shortage or (padding and can_charge and e+rate<=cap+1e-9):
                        # Initial charge is input; the source has no pre-first-trip
                        # arrival event, so do not invent pre-departure charging.
                        if not trips and j == 0:
                            feasible = False
                            break
                        count = max(0,math.ceil((needed - e - 1e-9) / rate))
                        count = min(math.floor((cap-e+1e-9)/rate), count+padding)
                        if count<=0 or e+count*rate+1e-9<needed:
                            feasible=False
                            break
                        if not nodes[a]["has_charging_station"] or e + count * rate > cap + 1e-9:
                            feasible = False
                            break
                        begin = t+waiting
                        while begin + count <= horizon and any(
                                local_occ.get((a, q), 0) >= nodes[a]["num_chargers"]
                                for q in range(begin, begin + count)):
                            begin += 1
                        if begin + count > horizon:
                            feasible = False
                            break
                        if begin > t:
                            local_events.append({"kind": "wait", "node": a, "start": t, "end": begin})
                        for q in range(begin, begin + count):
                            local_occ[a, q] = local_occ.get((a, q), 0) + 1
                        owner = len(trips) - 1 if j == 0 else len(trips)
                        local_events.append({"kind": "charge", "node": a, "start": begin,
                                             "end": begin + count, "trip": owner,
                                             "energy_before": e, "energy_after": e + count * rate})
                        e += count * rate
                        t = begin + count
                    duration = int(edge["travel_time"])
                    if t + duration > horizon:
                        feasible = False
                        break
                    local_events.append({"kind": "travel", "from": a, "to": b,
                                         "start": t, "end": t + duration,
                                         "trip": len(trips), "loaded": loaded,
                                         "energy_before": e, "energy_after": e - needed})
                    t += duration
                    e -= needed
                if feasible:
                    selected = (path, t, e, local_occ, local_events)
                    break
            if selected is None:
                return None
            path, clock, soc, occupancy, added = selected
            travels = [x for x in added if x["kind"] == "travel"]
            trips.append({"trip": len(trips), "path": path,
                          "departure_period": travels[0]["start"],
                          "arrival_period": clock - 1,
                          "job": job["unit_id"] if job else None})
            events.extend(added)
            position = destination
            if job:
                pending.pop(0)
        return {"vehicle": vehicle["id"], "trips": trips, "events": events,
                "unused": False}, occupancy

    def charging_decisions(data,plans,store=False):
        """Expand each submitted charging interval over the original node/period indicator grid."""
        import base64
        import numpy as np
        horizon=data['time_horizon'];width=(horizon+7)//8;count=0;violations=0
        for v in data['vehicles']:
            plan=plans[v['id']];slots=min(horizon,v.get('driver_shift_end',horizon))
            for index,trip in enumerate(plan['trips']):
                path=trip['path'];positions={node:i for i,node in enumerate(path)}
                expected=np.zeros((len(path),horizon),dtype=np.uint8)
                for event in plan['events']:
                    if event['kind']=='charge' and event['trip']==index:
                        expected[positions[event['node']],event['start']:event['end']]=1
                count+=len(path)*slots
                if store:
                    trip['charging_period_bits']=base64.b64encode(np.packbits(expected,axis=1,bitorder='little').tobytes()).decode('ascii')
                elif 'charging_period_bits' in trip:
                    raw=base64.b64decode(trip['charging_period_bits'],validate=True)
                    if len(raw)!=len(path)*width:raise ValueError('Charging period bitmap does not match the selected path and input horizon')
                    actual=np.unpackbits(np.frombuffer(raw,dtype=np.uint8).reshape(len(path),width),axis=1,bitorder='little')
                    violations+=int(np.count_nonzero(actual[:,:horizon]!=expected)+np.count_nonzero(actual[:,horizon:]))
        return dict(passed=violations==0,variables_lower_bound=count,constraints_lower_bound=count,disagreeing_entries=violations,
                    scope='c[v,k,n,p] and its defining time-interval equality for each visited node, restricted to periods inside the actual vehicle shift')

    def validate(data, result):
        """Independent full-model replay, not checks of solver-generated rows."""
        def finite_tree(value):
            if isinstance(value,dict):
                for v in value.values():finite_tree(v)
            elif isinstance(value,list):
                for v in value:finite_tree(v)
            elif isinstance(value,(int,float)) and not math.isfinite(float(value)):
                raise ValueError('Nonfinite candidate value')
        finite_tree(result)
        nodes = {x["id"]: x for x in data["nodes"]}
        roads = {(x["from"], x["to"]): x for x in data["edges"]}
        vehicles = {x["id"]: x for x in data["vehicles"]}
        units = {x["unit_id"]: x for x in units_of(data)}
        rate = data["charging_parameters"]["charging_rate_per_time_unit"]
        cost = data["cost_parameters"]
        violations = []
        served = Counter()
        latest = defaultdict(lambda: -math.inf)
        station = Counter()
        cost_labor = cost_charge = cost_tardy = 0.0
        max_residual = 0.0
        def check(ok, message):
            if not ok:
                violations.append(message)
        def residual(value, message):
            nonlocal max_residual
            max_residual = max(max_residual, abs(value))
            check(abs(value) <= 1e-8, message)
        check(set(result["plans"]) == set(vehicles), "vehicle coverage")
        for vid, v in vehicles.items():
            plan = result["plans"][vid]
            trips, events = plan["trips"], plan["events"]
            check(plan['vehicle']==vid and bool(plan['unused'])==(not trips),vid+': plan identity/unused flag')
            if not trips:
                check(not events, vid + ": unused vehicle has events")
                continue
            check(len(trips) % 2 == 0 and len(trips) <= 2*(min(data["time_horizon"],v.get("driver_shift_end",data["time_horizon"]))//2),
                  vid + ": even contiguous trip count")
            check(bool(events) and events[-1]['kind']=='travel',vid+': no charge/wait after final arrival without next departure')
            pos = v["designated_depot"]
            soc = float(v["initial_energy"])
            cap = v["battery_capacity"]
            check(0 <= soc <= cap, vid + ": initial SOC")
            clock = None
            first = None
            charge_blocks = Counter()
            travel_by_trip = defaultdict(list)
            last_travel_trip = None
            for ev in events:
                a, b = ev["start"], ev["end"]
                check(isinstance(a, int) and isinstance(b, int) and b > a, vid + ": integer event time")
                if clock is None:
                    check(ev["kind"] == "travel", vid + ": invented initial charging/wait")
                    check(a >= v.get("available_from", 0), vid + ": availability")
                    first = a
                else:
                    check(a == clock, vid + ": continuous nonoverlapping time line")
                if ev["kind"] == "travel":
                    check(ev["from"] == pos, vid + ": travel node continuity")
                    edge = roads.get((ev["from"], ev["to"]))
                    check(edge is not None, vid + ": absent road")
                    if edge is None:
                        continue
                    k = ev["trip"]
                    check(isinstance(k,int) and 0 <= k < len(trips), vid + ": trip index")
                    check(k == 0 if last_travel_trip is None
                          else k in (last_travel_trip, last_travel_trip + 1),
                          vid + ": trip chronology/contiguity")
                    last_travel_trip = k
                    loaded = trips[k]["job"] is not None
                    check(ev["loaded"] == loaded, vid + ": loaded state changes within trip")
                    check(b - a == edge["travel_time"], vid + ": travel time")
                    residual(ev["energy_before"] - soc, vid + ": pre-travel SOC")
                    soc -= edge["energy_consumption_loaded" if loaded else "energy_consumption_empty"]
                    residual(ev["energy_after"] - soc, vid + ": post-travel SOC")
                    travel_by_trip[k].append(ev)
                    pos = ev["to"]
                elif ev["kind"] == "charge":
                    check(ev["node"] == pos, vid + ": charging location")
                    check(nodes[pos]["has_charging_station"] and nodes[pos]["num_chargers"] > 0,
                          vid + ": absent charger")
                    owner = ev["trip"]
                    check(isinstance(owner,int) and 0 <= owner < len(trips), vid + ": charge trip owner")
                    check(owner == last_travel_trip, vid + ": charge owner must be actual latest arrival trip")
                    check(pos in trips[owner]["path"][1:], vid + ": charge requires arrival")
                    charge_blocks[owner, pos] += 1
                    residual(ev["energy_before"] - soc, vid + ": pre-charge SOC")
                    soc += rate * (b - a)
                    residual(ev["energy_after"] - soc, vid + ": post-charge SOC")
                    for t in range(a, b):
                        station[pos, t] += 1
                        cost_charge += rate * cost["charging_cost_per_energy_unit"] * data["time_of_use_factors"][str(t)]
                elif ev["kind"] == "wait":
                    check(ev["node"] == pos, vid + ": wait node")
                else:
                    violations.append(vid + ": unknown event")
                check(-1e-8 <= soc <= cap + 1e-8, vid + ": SOC bounds at every event")
                clock = b
            check(pos == v["designated_depot"], vid + ": final depot")
            check(clock <= min(data["time_horizon"], v.get("driver_shift_end", data["time_horizon"])),
                  vid + ": horizon")
            check(all(count <= 1 for count in charge_blocks.values()), vid + ": charging block contiguity")
            for k, trip in enumerate(trips):
                origin = v["designated_depot"] if k % 2 == 0 else v["designated_port"]
                target = v["designated_port"] if k % 2 == 0 else v["designated_depot"]
                path = trip["path"]
                check(trip["trip"] == k and path[0] == origin and path[-1] == target,
                      vid + ": fixed pair/alternating direction")
                check(len(path) == len(set(path)), vid + ": trip has repeated node")
                travels = travel_by_trip[k]
                rebuilt = [travels[0]["from"]] + [x["to"] for x in travels] if travels else []
                check(path == rebuilt, vid + ": exact path witness")
                check(trip["departure_period"] == travels[0]["start"] and
                      trip["arrival_period"] == travels[-1]["end"] - 1, vid + ": arrival/departure convention")
                if k:
                    check(trip["departure_period"] >= trips[k-1]["arrival_period"] + 1,
                          vid + ": connecting time")
                if trip["job"]:
                    u = units.get(trip["job"])
                    check(u is not None and u["origin"] == origin and u["destination"] == target,
                          vid + ": product eligibility/fixed OD")
                    if u:
                        served[u["unit_id"]] += 1
                        latest[u["id"]] = max(latest[u["id"]], trip["arrival_period"])
            cost_labor += cost["driver_cost_per_time_unit"] * (clock - 1 - first)
        check(all(served[uid] == 1 for uid in units) and set(served) <= set(units),
              "every original positive demand unit delivered exactly once")
        for (n, t), count in station.items():
            check(count <= nodes[n]["num_chargers"], "finite charger capacity")
        for d in data["transport_demands"]:
            check(math.isfinite(latest[d["id"]]), "product latest unloading defined")
            if math.isfinite(latest[d["id"]]):
                cost_tardy += d["penalty_per_time_unit"] * max(0, latest[d["id"]] - d["expected_delivery_time"])
        objective = cost_labor + cost_charge + cost_tardy
        if result.get("objective") is not None:
            residual(objective - result["objective"], "objective recomputation")
        bitmap=None
        if data.get('charging_grid_encoding'):
            bitmap=charging_decisions(data,result['plans'])
            check(bitmap['passed'],'charging time grid must equal every submitted charging interval')
        return {"passed": not violations, "charging_grid_validation":bitmap, "violations": violations,
                "max_residual": max_residual, "objective_recomputed": objective,
                "cost_components": {"labor": cost_labor, "charging": cost_charge, "tardiness": cost_tardy},
                "demand_units": len(units), "served_units": sum(served.values()),
                "charging_periods": sum(station.values()),
                "constraints_checked": ["fixed depot-port, first depot/final depot",
                                       "contiguous alternating trips and simple paths",
                                       "all road durations and integer event times",
                                       "full/empty energy dynamics, every SOC bound",
                                       "charging after arrival/before departure, single contiguous block",
                                       "finite shared charging capacity at every period",
                                       "exact eligible full-truckload demand coverage",
                                       "latest product unloading and all three source objective terms"]}

    def fleet_assignment(data,rank,shift=0):
        # The bounded assignment neighbourhood serves the physically earliest trucks
        # first, retaining original simple-path ranking, charge scheduling and SOC.
        home=data['fleet_dispatch']['principal_depot'];port=data['fleet_dispatch']['principal_port']
        main=sorted((v for v in data['vehicles'] if v['designated_port']==port),key=lambda v:(v['available_from'],v['id']))
        others=[v for v in data['vehicles'] if v['designated_port']!=port]
        orders=units_of(data);jobs=sorted((u for u in orders if u['origin']==home and u['destination']==port),
                                        key=lambda u:(u['expected_delivery_time'],-u['penalty_per_time_unit'],u['id']))
        extra=[u for u in orders if u['origin']!=home or u['destination']!=port]
        if len(main)!=len(jobs) or len(extra)!=1 or len(others)!=1:raise ValueError('Eligible port/truck groups do not match the booking bank')
        shift=shift%len(jobs)
        plans={};occupancy={}
        for truck,job in zip(main+others,jobs[shift:]+jobs[:shift]+extra):
            built=build_vehicle(data,truck,[job],occupancy,rank)
            if built is None:return None
            plan,occupancy=built;plans[truck['id']]=plan
        return {'plans':plans}


    def solve_dispatch_fleet(data,time_limit):
        import time
        start=time.monotonic();best=None;tested=0
        for rank,shift in ((0,0),(0,1),(1,0)):
            if time.monotonic()-start>=time_limit:break
            trial=fleet_assignment(data,rank,shift);tested+=1
            if trial is None:continue
            cert=validate(data,trial)
            if not cert['passed']:raise ValueError(cert['violations'][:5])
            if best is None or cert['objective_recomputed']<best['objective']:
                trial['objective']=cert['objective_recomputed'];best=trial
        if best is None:raise ValueError('Could not construct a complete fleet itinerary before the deadline')
        charging_decisions(data,best['plans'],store=True)
        checked=validate(data,best);actual=checked['charging_grid_validation']
        if not checked['passed']:raise ValueError(checked['violations'][:5])
        n=sum(v['designated_port']==data['fleet_dispatch']['principal_port'] for v in data['vehicles'])
        best.update(status='feasible_heuristic',bound=None,gap=None,best_bound=None,optimality_proven=False,
            candidates_tested=tested,time_limit_seconds=time_limit,runtime_seconds=time.monotonic()-start,
            model_scope='Original fixed depot and port; all booking units, simple paths, charging intervals and full time/energy replay.',
            algorithm='Bounded joint assignment and itinerary search with original ranked simple paths and charging constructor.',
            solver_metadata={'native_optimizer_used':False,'selectable_first_trip_cargo_variables':n*n,
                 'variables_lower_bound':n*n+actual['variables_lower_bound'],'constraints_lower_bound':actual['constraints_lower_bound'],
                 'dimension_basis':'Original first outbound trip cargo indicators plus c[v,k,node,period] along the submitted paths; rows count the corresponding period membership equalities. Excludes all other source variables/rows.'},
            validation=checked)
        return best


    def solve(data, time_limit=3600):
        if data.get("fleet_dispatch"):return solve_dispatch_fleet(data,time_limit)
        time_limit=min(3600,time_limit)
        started = time.monotonic()
        units = units_of(data)
        vehicles = data["vehicles"]
        eligible = [[v["id"] for v in vehicles
                     if {v["designated_depot"], v["designated_port"]} == {u["origin"], u["destination"]}]
                    for u in units]
        if any(not x for x in eligible):
            return {"status": "input_error", "objective": None, "reason": "uncovered fixed depot-port pair"}
        best = None
        tested = 0
        timed_out = False
        # Exhaust assignments/orderings when small; path scheduling remains heuristic
        # and therefore no full-model optimality is asserted even if loops finish.
        for assignment in itertools.product(*eligible):
            lists = {v["id"]: [] for v in vehicles}
            for u, vid in zip(units, assignment):
                lists[vid].append(u)
            orders = [list(itertools.permutations(lists[v["id"]])) for v in vehicles]
            for order_tuple in itertools.product(*orders):
                orders_by_v = {v["id"]: order for v, order in zip(vehicles, order_tuple)}
                for vehicle_order in itertools.permutations(vehicles):
                    for rank in range(3):
                        if time.monotonic() - started >= time_limit:
                            timed_out = True
                            break
                        plans, occupancy = {}, {}
                        feasible = True
                        for v in vehicle_order:
                            built = build_vehicle(data, v, orders_by_v[v["id"]], occupancy, rank)
                            if built is None:
                                feasible = False
                                break
                            plan, occupancy = built
                            plans[v["id"]] = plan
                        tested += 1
                        if feasible:
                            candidate = {"plans": plans}
                            certificate = validate(data, candidate)
                            if certificate["passed"]:
                                candidate["objective"] = certificate["objective_recomputed"]
                                if best is None or candidate["objective"] < best["objective"]:
                                    best = candidate
                        if timed_out:
                            break
                    if timed_out:
                        break
                if timed_out:
                    break
            if timed_out:
                break
        if best is None:
            return {"status": "no_feasible_heuristic_found", "objective": None,
                    "candidates_tested": tested, "runtime_seconds": time.monotonic() - started}
        best.update(status="feasible_heuristic", bound=None, gap=None,
                    optimality_proven=False, candidates_tested=tested,
                    time_limit_seconds=time_limit, search_time_limit_reached=timed_out,
                    runtime_seconds=time.monotonic() - started,
                    model_scope="source fixed depot-port, full repaired source model",
                    algorithm="bounded constructive route/assignment search; no reduced-model optimality claim",
                    inactive_generated_fields=["release_time", "loading_time", "unloading_time"],
                    inactive_field_reason="Selected02/source assumes negligible handling and defines no product release constraint; these generated general-OD metadata remain archived but do not alter the selected model.")
        if data.get('charging_grid_encoding'):charging_decisions(data,best['plans'],store=True)
        best["validation"] = validate(data, best)
        if not best["validation"]["passed"]:best["status"]="validation_failed"
        return best

    if __name__ == "__main__":
        parser = argparse.ArgumentParser()
        parser.add_argument("instance")
        parser.add_argument("--output", required=True)
        parser.add_argument("--time-limit", type=int, default=3600)
        args = parser.parse_args()
        data = json.load(open(args.instance, encoding="utf-8"))
        result = solve(data, args.time_limit)
        with open(args.output, "w", encoding="utf-8") as out:
            json.dump(result, out, ensure_ascii=False, indent=2)
        print(json.dumps({k: result.get(k) for k in
                          ["status", "objective", "runtime_seconds", "candidates_tested", "validation"]},
                         ensure_ascii=False))



# Embedded data: zlib-compressed original JSON/GZip bytes, encoded with Base85.
_EMBEDDED_DATA = {
    'instances/I001/001_test_small_3.json': (
        'c-q}pO>g5i5WN@Ze-LzS)(}ZqmiD~o9`{ld1S5@YZe>xSs5EYn|K6eaA^9Vzi)>o7mpGakao&3~q=wHw{*WYTuho4E2j0L?YuOvAy7Y7MY<&x_Irf0&bSs~r'
        'NgC*t`P3_I5~IiZw?wPa$ZnU2u1V^>&^vrc@BA9-{u|UrK28e^YSc9(@Ib52Nh|J^PK4I-QM8|A*T7TK$n6$1bQttgB5E^=HZF-41k{YR!B-6o=F`}<N;KAG'
        'gvMVOhM4!D8ff`ewo~Ga@`EsYz(2AUEuXwA15Yttv@P$|AT3ms<A7uauHj*n8X8;zsX~a|qqD`dycxCdnq|Q$J2CO)JLmx2(C`Bo(Fh|j>=ze>aT;0>18^e`'
        '5Ky4mGded%s?Oo;zlNL|dLcE!t(CT5Q=5&SSclcO0fE{VUZ&SlyAa<iE&rGZuxw$LodJzy;VpDKvqv{^-VTKuW**NGpq%plOct0!+t^lFnD=7fp{9H=LBNH;'
        'HqUr)L7<12ee%>w*;?BUm|J!7JmGVBw=f)SUBdH=`{(8E73B0|kkea{6LJoHb1QUq1^Vwo!(NR8{8P%)bNJOceEZ{CHic$)y^Xe79WEP5T~<hoN8I02v%;Y_'
        '$5W}7Zo6@&EzD-W-I}{2uT?jUhw0dht1RkpEiA4^syVKas3sm-wrH#3It~lqwK~4Vn!S^CejDrJHr8}=l{Lv$<*T&wzobnsX_NndvFZ0O_KmFb8;i}ZvaVM2'
        '9jw{+ul0YS#o51ho_&0=7YF+z>}B1)H6nanR$F#BaM>|K)!}P&Dpd$@$n6Jyu@mow!7&B-h+fpvv8CDU7mq^Xl-UCJWmxzc96LetVK27^S8wJC$hl#VyKb7^'
        'rg`@Q*dkz>5?mj@{h|I!-$k8d`8&9ikL6C&%VxlC=>{7S2I|+l;>)rta3;kO<yu-}$B!V^@|A~CbjHhYcYVe_DL*{*crBS2wpNT|h#`yJ-$N%_bL2gWHEq2S'
        'OLDfQPR8<+<Yyy0`rhu2FZ8+u^bHBv-<5#gA_2WYg5q5gESjWNgW<i<0&huf<P6tO-=;3$EdM%Oed0VD!~7xV1L@+%6JxKYi(Y$ayGTg0^Q)8EavZPu7O#8i'
        'WTDKq+N#V87LL@EI1|fbd!^Kw)>$~vQs#r$CWxEnKB&mU#U@?*)kz*TC?-=?5gK3ISg}`GR%D?ZX*rqLCMzPW%9&Wf@`yBZwso<dZN$G?&0q<2wzA41G{XG5'
        'S^Q?CB=<=2DpDtFXQNp)#}&>-*o>HX7PMq@T<OS`Wi{igd=9dXnow7TYO|i>sOLedb<9CMkD`p)QBQ-h$d)=5EHBF_9(62OR?T671f9jB8(*-pibB!S+h{c}'
        'SNU46XR<5{eUne$THH4;e*&1Kc(M'
    ),
    'instances/I002/002_train_small_1.json': (
        'c-q}p$#Ua15WS}=|G?rkwu%H7k#o*D$GN0ZD41+Xm{0@_f{GNE|2>U`AhlW^SCW~zczNAKzt`OW8ZSTp6a-->#Zv=YT0>t+-YG8H@Kf-jZ8NJnbbxTU;(Mrr'
        '8akmKJ0Vq|<WT(?NHHkht^?NALA7CWjsJuXZVmDD1uDgNW`SM|vVs7fN%<*g*prX}lalXP^T^v8_Cd{8E0EBl(=P$5)W90QBqB(t9x8>OD(KbY&^ChA+N7Ao'
        '-_Z9y?pD;$&=qe?;E2#IQyah^ykZSC)`fz-_h(H*JJEAZ71OarF+G*=Ja7p$E`d^E^xdGb!LYO*By%~7Mk8;T(M#9R0-B+wTTrZKilN)@)(ib4G{AbGif>_L'
        'fv{6_3VW&6VDUf3m=Ze1CDN^g)MP^)jUJ)>;!BT2^#`x!vrsQYH$w8ijesPY!Ms%<u`INKcC9vOj;*!D#PySo7f+CzxWC0S&STr?R++&Y*3+@3v{z#SX9?DE'
        'hOKo1+570mQVF4Jtvg_9Rb$y}$LL{(95j-Rz^nb^_2CM4@_%zDXWWx}xhEI6|HUM1#L&ZkB_KQHpP$m#ziiirP_Hj{(n^Z$c`u3c5=pkhEpGZ1ww*d0Q=Oaj'
        '-Z8s)X4kuOeV~<S`(bNNKEFzK)5|YbOl~#DT;i#PC|MNAMHV{zwJP4yoV=l#yrDU{OLKguXp&!49Y>3+s*^WWlXKPak6vl=%~v|RsJdK~Utj3t{e}Jk+B<pw'
        'LH50rdUl}iV8g5C)^zZBUTfastfeOmQH{6Iai&HGOWYJ;Ia!~W!Vv}au#Q#SswLCqAF>_eIAJzGT^VM!8b?l$wBPWR!sY8}`mtu{`MNceo0)abn9Ur_d|=!7'
        '_6_}+d`Np)d_a2q?@A}(c{5<Qw7vEiXX)!*@$0-Ra2&<a<Wg9r$Br>q^G}`!)+&B_DIAU0N7aXYhc6PNu+hml_%nO9={jgxqYkvgWSN~eU`4b~ab;9L3Vt%J'
        '-?$E33drRYkQ*sT-kSn)PYUuoQjmTq1+ylpM6YPaB*O=i9W}?7r)yK|a1wt!t3p4=dN+5*IY%;k?0Dac;k;G9*Ukcx==9YjRuso-y26*9I9e#ut+pugC?8MG'
        'Ft$*dF30SI#CehBnC>vK5XpUZ!_-1qnR>6xLP;EtCt;Wys9Y|6_l8Rc#id`X&;?i|NnUyqrG;WrPE;d{Wkv3j9LE+bipYN&6NlwV;<3bqD2V44TM1>6W|LoL'
        '{31d!PdIiW%G6)KVeC{C*>d7yWkhj0Emu0Xr0`)$<S;T-fjAi?^Q#f30`pXO%&8z{<e8AvVri65Au{I|r&CpPr>uyk^_H%Pm@1DIuKZav(JNh-EF;e^am_@^'
        '+`OZ3=e+&{f<<^;'
    ),
    'instances/I003/003_train_small_2.json': (
        'c-q}pO>f&c5WN@Ze-LzSVn~!^OFj3z$6ksB!AN79tt2WG<&8JUf8U|_A^9^-gY7PwLlVCka^9O6(!=MEAA%t4q<E;Ip%wI{<elQ84L=9Z+BUPQeFq4KYyJdP'
        'P(dfueJ7*}lpM+*ffR${?IvJt6_i^hH~1mEvwMh#?@%hf8#n01AWI0~krbbUnmq^^Fe&+t)%U!u;3=s1dJPg<bovyqQVp#3TOxvls-aZ4R6(!qhqe~1(k8_u'
        '{)N8xaT`%VP1n3014o25Ol<*w@sibav@R4pd4E>dv=cqoR52Y5is`9@$AL?za0`?Q&UcH(8pG0Rkj&;Raz@^=Q7_#<3uuOlHlSF=6hpUf#tZ!<)WCY6iZ|d`'
        'AZ!&K!(OT}82nEcQ$okMM7pJrnrx_}(F3$!eD9H{Uhpz53-v~HD<uDW6p%zSn70ZfmW9^PZqyddv9Y$8xPH>{><RKQ?jP}tvuhjODl>S?dg^LQd*u>1OR$bJ'
        'G{y;}4o4<SDTJ=I?trOPN6Qm_F79T)Uh_^J@M8XXxw}A}{KwR@6YBA;)RQyR|6&rhV(8&l@sCdUlVkq+k7?Qvs?GUET1(NKwvsq4kz_kO;bXf()2Y30(i5{j'
        'I^!XpY0-ysv!|tK`=J>xKEF$T)yr=d&vvUgW)p8MUB*RpmW2*~sf^b&C$DHGuV_wg(j2F^i6+Te(Zzz0ORAGsRg+WI@$X(~^7cyqTFuD?&GFA`PTpSU-=Mpb'
        '|NA}m)0LiG=R4T)vc5JNe4Uq?w>W6&@j{gDOXx6B&cP7ZETdTsADF`V1og0vmE5F^%nl>lF^=P94b)a)W~*@C1WEfXUn|_cnnoXEhMsTQacmn0-4kXrhjBVE'
        'U3~ou`YU;t_JX`adi?K7C*f%`V7Iir_Hcvr<*xWL?+TnnaWXj<R_Uq3<!YYH$APtqA0L{7+4`XR@YLaRWK>w|WbB<!yqcUkXj!fHw8LbL2XDZN9DNTQjN=Ev'
        'k4AO0U2l#r<n1Yl-<kq)OA4|ZQc%1r1+yk8MXzYbB*WK{nKa$A)3&K`IEwEmhJK9oZuX9|j%4=I@xEund8>Y`odhJ&@smlcDNfaNjn6!Buu-I2ZILh2#9dWk'
        'Y@jsDTziGYLjF*PiAP*=!_+`o?vczONtXL{OP$z7L{fKwhbx0bY3lC&Fdw00nXNpj!azyBj6KiDx+T5|!Z<cqUgVy9ObnK0D^DX%47Q49`=yo%DW?50i{;tm'
        'w;W{^MM0*Vtt_^RrntGqNV@cx(GkUI?$r`ggCh645vzhktI5l%SmBSyCKc1#)T$-9k4iF|l_;Io+Db(6Z0*W+Ll#eKbBmFwKBTbKCz;0*+esuZOdEgv@bV9*'
        'qIUf'
    ),
    'instances/I004/004_test_sample_medium_1_instance.json': (
        'c-q}qOOvBE5Wa8K{s)R{W?Uc%413;lj(bU^C=Il2Z2&PsICiGyzefTju#LxfJR7Ix;zxI*{=R-ls9(N*aU8c2{3(Yb$)HXJt0d#4`^|aLx{+4yD^Oy0#deT6'
        '8B|<8R$NF&iYEQb5xkMCTsySPoODCQTK#b!`Zf5|Pe>)(whPp}5h*zEjN)%jPM^4Ns1R&R^G8-@uyZoDT7iI48U5zaR5moXODc&1lr^bTk4mWJV^ijwW?Chw'
        'P~TA3)^EWx$deVzTgM(s3Mx0CK3Gcgq}47Y?5sV_^Q7W6(@<473Pq+)1UxrPK&F;ZRKeJ8lrmRtldKW6kC|tbtfVd9WDO-KHDpNvl4ev=W%fsBrR)UcKx;@O'
        'E5M*o;-1m5*i!8jo%~PZQ$R(TP;gT&G+0-AOAe&<;%BXZ>IYui$6UQovf+aL(-J^rBxa=qq0*A%P_E@hsr^n{s=(C)j~5G&wSIs1N0?37=u#PpH?&SnPLo=i'
        '0FDBz{WL{q1VXz*gC^x%=UP|5P^ztFH%db**lU6L|Jwa{eK><0O(6f93fS<bh8yAgbK(2%$B+LH_=98k(OmfC&V}QjKo5?g>#wfmT*%hbZLku&IBf)eT4922'
        ')&A5r8x)n?A7UM=b>p{N5FYe;YgzA;l$Ui=wA;2_Wkh7k%&vw;b{SLQRGV&FfeUXEhX!yihn6)uW$k}{))TqL7g&=EtixHXu{V!(;7ziQ7X+VU9bROOug~=-'
        'V2!TNHNL<)n8g~+WQ~KXSqJaQHTwLlC;FP)$ePS!J##lB(-rOqi^xAmn_Q$#u5awmKpS13?GHM;qM0>5O?$cUmhV5i$lcyk?#UW|d}q(x&t|eFXWvr@dH;q+'
        '?sj<n2ee18=UdpYG=J-&`eVGKu~J?8^<|f*=2CIk1;(I*-U1p`<r9_awyYS@il$7S=;@ZSoId4{^obZ(v|w8hNxfk!sg}=%i+HDonyt%rh|rE*PLPcZ+S^jM'
        'S-*YP`hhNS$8T|u?noWqN*&*n_V5<!=+|bQxTk%f8l|kYg_&rbZ;0>XhTwv!OZLghuiQ#~fu4%hb3;qnhv8v*$aRo?*j12r409cfy=~{grh<~@a-UQxR_(6S'
        'sDvC&Ne<^_2fmL+W=i*VZG1=9M*v?N0e?mW#`MmHAowLAz|$chA6W!=P6*J95TKhvFlv*O*D|T7pasZoY-A?jeWP{;NB&I)TsxDpX8jS@8=}$B)!I(Fvsyhj'
        'K5>Y=<LND5C5;N~il&kuEad5CTSO!Z%)#sWy(kD{BSO815EDulcOn!clO~s#wXk{NaswU5h35stE+4icjC|i(EjtnMh6kfg6fR?P)pz4gv<y58!uL8^KzxhU'
        '_j{ix8YrPohQiQ#@Np;eLp-cUdb?;j$byzu94|xP%EI0bMV7tavk2pOko7e1IJ|}jvhSrX>UoeTvVM`@`yKf}eIhU(_#$lb6%Wt$sZjB2E8**x*M9;1*_k!'
    ),
    'instances/I005/005_train_medium_1.json': (
        'c-q}rOLL<*5WY{<{0EBbCNA_cFy}q*aV}e1lmfD?8H|V!-egnx?<*k?_)Tob9?vC?yIbn->xU#uZ(qN7o?lAwl(S`$u_~3kR9qDPH}B2p23qx6GA;IJ{Doy+'
        '#!8_cOCgn~WS#!>q^K1y<{m9FFI`YM*I)dHb`J6MgQbeEnh7dV%anQS8OGndoIVNZQ7QR~=8wF{*o&9(*^Eh6Xrn(onyQ-SZb~iDfU-JOdZ=QRdaR3F(9Eb5'
        'mHLxamGiq48OxIy&l|@9OqNtFnEu04nkS8RqS%YGr+J=~qT&Xs4#!fHsS?SaYc5%)r_fYcXS>kKT)R!OTGBRVL8s&eZTKd0Rxqt*S+Zn`W>isa_P4dtc9P|c'
        'RxD9`$vPBT+%nn}JE~S;<^Oa(B`YbH8g4420qYxY$(pp9{HQcgGvK`$=9`I<g^>Keh5!l%VqPdFby|{~6?3)FYGAd64qVmqcyj=G<M%Hxz}%IMDV2eEL93+8'
        'X;P^!fP(-VKlRcYF=^bPUXu!8a&0Q0FV#l#Vqk)Yf#g+7!tVRK{pbB*4|MoB(7|Zv!6tMNjKz+2VE>m&wh(p2u0;TE;YVZf<6i+k*}@OT;wPVoe{}6nkK;EV'
        'cGd7%Hs9UJGbxtay)3qSMADUBVw?4XElc&f9_yjntX<72I?$WdasHa5qNwU+v-7xF$U!SNS=5_lTnAI{8YWy5Fx`p5xZjt?L!8kO&hQ9lG>S98<48lalXX0S'
        'a35=Q3Tu33rr|i&U>s|(JJ;a^f_<#vDXhtLSO+6nPj|AOPVniZ;WlaTyEirbcvD|F(czv%hv1@_zD`p|BT4UG$;jlgoXJ(HdpeSHu#+>M0C;+NqmQ@rZ?I>f'
        '%b!l}psCU2oB9gNH=ICx(fTI$z&S#vbH<n7rtjcHhHur=H{7!D<qs#nd`IKE>}W6vPNz(6*3dWnu|aNigK*2^7`fAiK4-fkcX=!s(a?hnvlUzLG(U9v{e9Tc'
        'yx@wP8+4I&*L>@R&>2|VO*Iax?ujbJq^3hlnsOU4IDku6l;`v*XGxocVJS<#Vlt@~e5UmDS%154)vV(4qIsEU-g35(4GfwKaND<suRy=UW8Co}?(sR)!Fkm2'
        'xzy1y>f|8x_;%FESn7j5(2Y`5#-e*B+usm>4jV#9KIg^OCZOFabEUm2R?jsp6yIDf)?Uum3ZK1{EVT@C6O32a&V#kBWChLDYf|c9HA_ydGqSN6tUb1^Ip27Q'
        'JFqymA%MF>fDeQKel!H|QXz;wB?Rc>Re(Mk0z4)J;qef}XGLJpCaI`YQc_8mOxcH=?peKURBN!|zT3}y_e$i<+WoCHgoBq{XS>s#)0)TVEr&4Jd=eJ3q}Fkr'
        '(Nu}Gi2~DXlZeD|cf9g}6@?(~D#wRb1Vh|~(nqZo3f(|#MVRy=Vnql}yGr$^jVO*I(xulATM>XRR8g~)BbQx2wt^@k&;bovBLW>P0IZCl*i8?hmEj&2Kvo1}'
        '<U9auj}I_(KX-jVtPCLHpn;A7fxU~++64gjJ|b%uV$#dvcD`xs{KBBMgU$@LEI@>NvzA2!v5O^aX#f!Rxw16SGzeW(AZepA9gJ;hgmKi54ZExcz2B(KVV^G;'
        'w^b7cZaNh7*>9@v>zDWc0q=0vX8'
    ),
    'instances/I006/006_train_medium_2.json': (
        'c-q}rTXU;65Pt7W{{zEoPZ)IJcAop($Me$ZFbc@FPB9`vxN$T2@0CCZY-1bSNu1^-m)(_izi+iGA-(+ii{rSJ;Ex4er#Y=N!79mk>3(-!v~Hx8+lnf&yI{{W'
        'cXC>B`A~5o9VwdZZ%6P(vU2H=GIz2S5li)t`_0V3AAizJvQ0Zd%^Q(Xhd#mNyHk)yE*v5R+mPacl{tNOa<*7dK}%)yn?o|$kit%>Br2f1$)p-8X)Pa`vfw1w'
        'DoKR;P3zkFUGtn4>4FulV;`n#B3D%XU>PaWR_jUnZ0$)=q!q834pq^yR$%H>(5Hq8nyV=kRNC9Fl(JB6)4UPHaOU?)R+1KPx}+slYMQ5ODoIWxQD%R3R?1G$'
        'f|8o1lC5bUg%TS?`(g{VQ*`pbdY^(;gb5XH#)S^n)!xz_Y3=>2RiJvnYdg%<6QwII*uO0R<d4LxlvJp+qy;UPa;4Ou)0T?3dcg5w17xk=KfoyFe%a`yG7_&y'
        'o%T6RYuOVxB3S!r)}0X*+8rD;8Rt6JdIbziwbeY^FpXfV1^xf8-5;;tjzkXc968>P9M6p$O+@|=5p>0yn%)>bm>YhwAAT@5eEb>02maOc2cIH-v>$)6AHV+9'
        'bqts0%jqg!2);h7V}4j5f^1ZKZF>b>S8}@>>sYP(R@*^Gdfge9+ce{4-K^VP$IcR-v>GNG&6YF8rrI)e(maSK!x%cjVIEI`MrT07GoaBd&;ZRt4dEo}*h`M0'
        'M%SRmAA=gtM2#m=Cmv4T6m@V0H9CVjn1y<r!&9hHIEfly55r@ygR`*VA#CvF>l$8O*XKaPS)k*YpwT4gzyrrH!)q|(55b(w#2idw4n6-(F$W*h$%2`k>_|=f'
        '9=g7hq03A93+!6x?GGrQzNXRJ*Yv#RJ#%@-)2rLV;QHQ;F0bj2%`-ld=P<lJ(fDp9ea|BqzE?@#am&JQe>C~@C5`V@(zoR~@M3g*qJzsz`YU{I1ee$J7dVmy'
        'pZ$a5JvOc2|M|r+r>sX;XB)a=S#jzP{KvSiS;-{R_vk$9FZ_1bLT}JTuF*t;@{veMg~CHBlCh35INEK<hOmM>7Bn?k80m7sHdLhbiY=s?Js+<4J2kD@vTUCx'
        '+6SG3z(xk`HF(#tPTz(8fHy&pZ-EZp7dku#9i4-YPi7t84?3O;eN+ajPRd$a^lxRy>*4otJ#fL6tUTEMlv}Cqwx^cKQ$tG0_WQ-o^V!bAr_UA5I)sHLV{1<)'
        'BcqCzq>$URQe?F~r%@T%YZ5yzZadERUgJ(2dJF|{ngVo!0&pn>a1I6G3<|)zP=KZ>z$Ykxmr{V|P=IGp5Z*+=s7^9o%d{ebtf}mtbo$42Q>mT7p8tLky7s-u'
        'nwcHW7{bweuC<+XXSMoC`oJOd_aBD&B5f403zA8`Gm)>W&5Oe*?)P067!eG5c3jwtqMmLS^&-@tQe51LaAL;=odiYDio#ZuM4@lTMeR3;@1tS%xD_EB+9Qmc'
        'bfN&*yBHVvy)3dE1JKDL><@OZlYz({eqDgf*l6$ya2E-Lp$!fMMux%QBQz2F_PptWsJFwBmBj`u8b|_(84CmJ7j`&&00y3*!GV$?Gtl6GFtC21!4cxY3>ykY'
        'vjs*J+YbmAnp7k)8tkGzhiLE+n=JYk7)&~m!eFOEW+??IZa*Yc-Msz>Xr0*0'
    ),
    'instances/I007/007_train_medium_3.json': (
        'c-rMzNpqt(6ux&={|AceBovYmOP}XF$G%KWQ3}YmdN3kFc#=uwzmJ4KU>n<bNoAQ!miM0YzV9uPkY2uja~!u4{Gp)hG^ceYSS1-R-5<`2){V6CxuQz!F4z;z'
        'ot#!&-d9{mM~Wu<+Y!8xtXw*z%$;mS#8Um^-gR^EhhH?4Y|~Cq^G0OUp^q^6;S}V73x^27Hl(;`Wlo=*oGlhq&{7%w=8#M_q_9&ei2{^2nN&k1t>t}F7M$c-'
        'C5ceKX<b{tYo600U9h5c?89_T<cg{vEF(qQYCTDxtUW1;wBj|>P*phAicFmf`q(f*b2WvcN_*RtQWnZ>nm2-UG4p#RD@n^YUDA>&HO<pCl_V#UD6>C}m9i7G'
        'prod$WNX@^P~wi!uGmsF3M2ok_bF&am{4#tE;LwIdrP;ZwfC!5K=pvvc9^RtN>^O4e_H~`ABkBhsZeQ23tBGaN~wX-mMU=dz~jXNWUb#nzzB0+Ho8<s;uWdW'
        'KBs9d`v8stto<}=V?;%5y|<c-bDe8l0Yj;_nkQ|D?naVlC5ig~U(Fw{cL$)uw}B4lLicx(hjWpm3FQ9}L07z~>6P%&T=>Z@d^{I^@DbpLyYPWO7e9VO{PPPx'
        '*dq|^641ZQn&HxXIo-z#!Ponp%=bG)kd0bk+tq@uEBU+~?6F#}T<sb<Ky>xmxO`4CUe?XJ-FNIP&_8NsXG0@*IaBdeyGFYLcz!SmL?bwq%44+A3EJQUZ7_>='
        'G><g^ldJ<Thz^kkmyixlkcKBnqgkW@n8`YsWF2`SJj5DZ!Wv(hYIs}L@d4KU!Cb?Wtl>Uu@IUBlcz$2ssKkSLwBa=E#Ph?;OB|lx*dL_CA-HLY<10%X&nxkn'
        'xeom45)VCaa6Q8(X`}Ny`}1#I==@{K7wBvBUVWX+Of{Y)jlCFM-qz^+w!TrS@yt|*({1g0=<-wt=XdoNIGY9MxAhm;xPse%e0==24&JS;(ag4nldNMe2`(>i'
        'eEZG%6MTH&+g~bthLah7w~vqa+_~_(-736&V~?)VHgv_Z;@GYD&v9q7l1Zj-)_K<70B%=9Z(xwOSr~QP1Cf#nMTk@+V}|bd%bIKmE677Z(=HF=f);E;MOv@e'
        'LaOQW;nv@%Y0Z{p`(n|)@$4ZR8MGJUX3;u+JNgrz;*O7U2mTe@!FAm63GVO|cXSo^1bkfTHtnNEP@PiN+M<6yJKPb!k2``3wq)g$TdA+R`&f;KJT|11Y<E}O'
        'dQ#h}eEL+;%rGo;FrMuP=4g0DOH#<^v{J!pmz_psWaogp^$NG;eCLJk$hT`30yrH4cq9b)+z`MyAxLI~AbgV$py?2xTUJ4Es}R7eLNMx+jMp-)h#+e!%_~p;'
        ';NEqrG1&3n@8qt1Lb7Jv9@iPd(HpO|opfil`k8vqA@p}2i}@mLRA3h*lYDC;Uw4}q2cf+bae)y<DDKaZE;J&T*oDnSMigRfML}m3qdqAv?xs)dnbZw+Xgwbw'
        '-wuq7$PWgOaVtV$WRHJtVnjF|<^q0a7Fdq}7!itt!3-K12;;#H8Chg6tz8gw(1OsW4B!r%kB8|x3NZACphYcH6`+9@h>a{p{xCM_#@f*OodXOaD+4{=fj#Uv'
        'M0m&)L_ODJ7;8wNAc_Y&+>M2?B?dzSE{c*N%~6+BH~@x*M2y44#ttT3TBFbg4|SCk0Y7f5@B6pc{{Tbc+@b'
    ),
    'instances/I008/008_test_large_3.json': (
        'c-rM!OLL<*5Wa8K{s)TdW?blnVa|Kr<6O43C<SC&GZ=^v-gr~_?<)|<vW;!*kdVhEk5)_FUw7+6h<^J0H^*@ck>96m9VM)c1urDeGxxjmRF7Gsa$7JZb{G7S'
        'B~HSMTz)HZAss2I_?IK{O7d*!&@6G{6%|YMk9*gyk>CGhvE-X(fikZ|%pCRr!|zT??{nc$A^3)--*}d=M<?Nn1rsb&N`E*smK9CSl1ic+N~&0@sgjlQTa~3b'
        'P3j>@h5F6P(%4<+2}`2|PaDG?jMh}HnEJtEnnum&OtMF#Pt!Ci@{-rCs&K3om@*RVq2huiY6%6Eb-F7xm@2bTQVH6|%<BeuMjO1*l4VQ{vm{zGNfRomQu|wL'
        'DLuhbMoSh+zGj^lO57qk6dR~|K+FH>YzkITE|j}*E^24p+FG<HEoVPV<!C+OxtZqH3q`A3@c$YB$g{*elT4_zL@CRba;1iW9?ewX${mg;;~;PB{sk<byRxZE'
        '#S*V*8Fe|0O4$X_3UF<wT5BaHYIA5e66blH>$(DVrP_=<s{hHICD_(}qfYRw|9HMT;W~UB*Wpmty+haip`N22&;O-@t@5g5FLWOabsro>9t`y#zYG8I5db(8'
        '0C`0KgX;(1o&f(9{YT@~fBj2yp39PDKMyTLzCLE6{CI~8x={~^hV9t8klX!G+ru^UHqQVHO3m%dZ4~EOS*@Grrdb7?S2L?Y%Ur@$G}Tj2iG!Kn>qc$=R2t8L'
        'Mi)SX3!uRu(DPxK0qDhyXLx=JG`Iycew$3=ftg0VsKc2zZmP+fq?!x^9rR*`Gl)mcwEyY%G&}|kz9Q(C5*Zu>Iv7Y~{ac#Mz$wh|7R;A;3|+uX24RK+6OH=!'
        'G$1pGPQfO(z$R~!YTymbwciWdpW#t+?Z1Ea_GaGg<c+T9v5$W?LD!!`KRl12@p%jn<FSDo8ufz)Xy%>V()bqGAK*ZSM&8o?XRmHN*>P;jw+(zfk9~%-3BLXq'
        '`WdJUUr%Kt)%ZXzgQOp}I-rnIi`@SLMNXzVm`!+-K&CpEP5IJ6rn()R?u0@nyBnO8$;ea(vnk8l|B4r7{`f@p-Y*jTFL*cTf6co=|MT7rS|2kvY{ldBTwlcx'
        'o5*;^C9iuk^0@l~yI&2Rf_A*Q+Opu>Qz@BHcxXXmuF=}B8+1c?O7Bw^wP~=%62Ui2MCFPvq*^}N^^NFZR`O-m^t?1(LPwri3QcQ;=IHZZr+>gp*vVP!9(VzE'
        '@G|V=0(N)_J9-iJFnGVvFQy$|g6^M%4yS|e4~1@VfFg;ktTnpkv(seor%eXA;7gwMnU!^?MHef3%0opn$q&hLuODr1)3e8d#TsE+2V-j<)fTfCETgI1MuiGi'
        'L%5a7$o?~PuY+yR_Ca^snL|Ju0oWe_a3%uy+6cfQ5eTM=0P2qb8M6lPND;8#g+>ekzCHx-+7S3dLJ&?C0`dk-5DW+b9KZxN<K7Sgi!0;2lu<ziT{Eeh%({-{'
        'maVnIf&DH6uIXSiYV8THbJS{*HM+g#%xK-`+XMKp+csZBl?v>F#xmbq$ZOt-0)$ala4ygyJl~06s|8UPFc)c&4{%q6F4iI#nt7yE3XzF{--yCFF{dMUUI%;T'
        '0WUOKK_fzQ-+Vf7LoHHk8H2#nGDrwEGN5HBAc2v=RyOx`bCH%|Lgq%M5rkogck5{kVc=tAWG#q*fSrvNg%_I7xh@D=WYF?Y<M1FfFD@?h+MtAHx4N*!5qLf{'
        'vK9vb(D)2n96o`&xww-BySb#r3j>1#b~rFH{=s>he%rsG%|9YL8(}L8teR-6346^=zuGy^{{va+PK*'
    ),
    'instances/I009/009_train_large_1.json': (
        'c-rM!O>?6-5WP>;{0EBbCNA`W40GP|9_O;PMJXWLn#Dkb@Fttee_w$>U>h5VN$g}VacH&F{ko+`1O4*-n`POVNFQRh4I-9@f@hMaiT%TRDaSga@;PHlY_Iqe'
        'i>!!csl3lpAuTD2@NY|`h2+WFqDf?h8!Fc7!oI85NFRQ&Q1V^1K%N#NWEOjb{tqjr52>)I5PV1Dd!9t>$%^=D#RN-~(r*?GWkF-Jq>?Cyq9T-Ps${vmFOoQ='
        'Q8^^3P`@nCjoob;u{c=qxH9a(U`yqOsXsiVaZrseBzrRYG>(HT&3Wmn3ddG~$pgV23oclsmQYYxqq|Xqu`(M(g`joJoMw<Gw89&#S;EvXi-IkaG@_C!wLi6%'
        '(i1FZG-rY2Th@4?#5JNrv4N@wwEVBereGQ6Lb)5JqIA|Stp$71eDNz+j+PT%t7&$*P_Rh_|F;5woQ{|$k_nZTAZE#0ZqzW)qlpS!-r{&M4)V(GAE4uNvu(<)'
        '(h+ZH9yB=(a@hp16X4QLvDHdUl;&VN5~gXH>v9LQTeTW_QrF&HNAO(EY_4DRKd*NuJcn2I9Jq(B<FT%z9@qb&f^E_wXBYYpM*EKr{a=ptAK!xi{-OJ5to!aQ'
        'xPP?q{ju(oTW}u^Zl3Z-6Q0eYbw3HMM7lkuq4fBC3%XNxhl=XhHj~f$u6Bn@+O2K?or7Ew`}#Qu(<Cpp)lIWq1)NngtARFOcEnXQ)h(|?y?|b?A1#v|=kXkB'
        '^f^#F%UMz53sHknsNHd(`!RzB2B$ECw_tWZCezNPnVvP#WB@cA0FB0hhT}j(=LBf)WUA31YIuwqe0?f|^HbTZhuZJOj27gALk;IAvT>RAM<&|s1x*&tyoq){'
        '=1`-NhZ^>x_7-H;Gd;v)XaF=G1saZ|Z-n}9T4;grDcE=rHu|(wc1eAL=C4I>p32a*sLUIgXxt0hT@W&BqTQPUjZT0@{;Z%cEy~7G86YG1`$YW>PM4y?Oor!Y'
        'vYUVAz}I@FzGiuXuk}cMO(MhBBC;FH^rv{b^cKzqm8g5QlI)5v65Q!b_W7SV+*@a|_oz<X|KlUIJDtfs7Bo2l8o{@NCew-R3%nd8)0ylmyhtF^x$Fx(bdc#}'
        '_5~^wa_hzD+u5x1Npr_GJdDq^R{ZSJ8Be(6WqU>%Hs4|Q!_p{d&#QW?v%?>#luRf<G@~J}bKFTD-BBLXhnNL*8oG%Ue8)tPZ}>{8<)gNBL=Ur^uam0nrD_y9'
        '@~op!wO44SKL3sSCmh0#&SCe_1<=7|(9xyP(GYZU7CN~ebaE+le9?~g@%5k&ZFp!OQ-I=#Bri3Z_OsJm@OzgFQo+|eIjVS+Sy{GQ^qr8$f+mt5a^+q}+TNLG'
        'PZ<j}!nh2^vw3UOnVzwP#_~DHRIn<(EmTGh?h1QNY<tEJ8r;sjkg7ufr-#6u8Ui>b1ZX$}-7<g15TNNHAX7ttM}z>5*ah7hV#W~Q{t%EeAplcDK*sC>G9m=v'
        'T|(gYhrm4(0ys4U-k4oL-u)nS*fLCW8Dvz@Et9&}tm#^=`C2O+*l*0+rjgC4)iqv2TAfB&quXoFjF!E=J>+-TahtA!LIrk3Lz(U^<dmGd@DL;oqu4-;mX47?'
        'EpZ8H4yKK?2zp+V02^x&cFc<;+pSkeq{*dCs!swAFomkUtdxA;Gw)n%uTnxwNSaTewy#B=;~FjCXqn@?#xDSxsVyF;MSys%8miTZYy1GXcFn=930KP?_FEaz'
        '4toH!vSmHDYs1reOJ&8#Gz`Z9OM?tL^<3D-5*iq|)vIwp7qpqFaR3jST?TPI7qn4_8V5qiYxU|>Kx96;+Hh(1Lo3rbJmM3B7y5Owy*3@F-b+~FsP^CYZ?FFW'
        '-bPP*'
    ),
    'instances/I010/010_train_large_2.json': (
        'c-q}sOLL<*5WY{<{0EBbCNA_qz?}EI$GL26Q3}YmW-t&TvdO0M-&aB)u#Ii}NSyc*$E`-)U#s=0h5PmUH^*^HQ9NX96{oC91TQ5oa`%Vxs>cSS@}*=-?9TZ!'
        'OP!RJg}g5dAss2|<hLV=TJn71&^&dLB^3+x#l36iC?0;XMDnL*f~u%R!W{MpqaRL29}3}6A@~!`?s=ZFXD8+JITI{bN`E*sku}ZiluDu;O6x?bM<uJ|eVu0o'
        'P4$qZLVdETvUXQR%CdOQv&OIo;}w-lrvC7RW^pq*lkC~*(=3b2qT<?B6^@kxQ^kTk)?BbuO`)K&PIsvWGi5eTYeCzXdEFq-X@fUju$-x3mc}b4X-XwkYJVFo'
        'r6*X%XvJd5SFH0wiCaXQVhhy_82LY)O~Fdag>pA3gm%`|*5Wm3HTzX5NA&}5&10^fC|(wV|JMLO-ayQA$%I;#IAi%jF4ZtFqqz!P)#G@z4)VtCUtr*Kmo_?8'
        '2I3{H;%-gjN_GJp1X$atS4N2mZ4UJ#Nm1yv))~;JYBTbzzT>-r;6?ilJHeaz=k0EX>+pSC2dBI4O?4fOxc)B{Y+2M5`zZg(mj8IF|M)Zb54IKnP4(aZ6#jdg'
        '{!flSc}M@@RR8^h?&}Z3c`i#A<2*DM#cG?0itQaP=#x4i8n$DrQogK*dN{0^w>bj_<C@zSFL6@jRlRD?O*@OfSIbTo_G&3tu~cWCj@HZ@bwXR;wTSy5qptut'
        'L>I-34`4<IFyl#>p*IaQ!lS4GnqhwzY<voA{{U=w05+Ng8%$hl=#Rtpb|*MG1vU8?)NmqdZxnSn^T_F_;Wlb;<4gvx#bm)W$N-FD#xopT6f{0FyQfhZ2q#k6'
        'IBEcA5S&hB@M=_sCT?o5V^ibkqMMqWnc;8}>S$tykMlQ~dEqY5@E~aPMVaiJ0tH>G4!tIoq03ig{s&cMI}d9A6x9C55IC90WWlbYEC@~~aCEh*?EG5PKb^tx'
        '@nm)jHxGO~pWQ;0f{(9AZ-CM8@r-tv!)qd;0dL3Q1>ot27rq*w;fZ{PMo~v+-7@{->FfsHDEOCWvoCP@@Q)|6TPRfg<EzrI&u0F$E}9dM>mjxQXn*&vK77w4'
        'SL3p4z9%G?ziEE{R|@3vRQ44vALR1y3co;&LM~s9eiAMl{IvPRmORP!by@rzk{Qpr<hoO%NV?x+*SA2YU>w(LFj$%gDkT#N4lQZITMip|OP?su=tIWhb`gfe'
        'CHNB)akb=gsb)|6CK5BuD!#~@2AHO0Xv?vILepnq2y6dO)j#1O=y)IWkemS>oCh7B3mqMTPWC|u!|LLrv6BPX!6EGUEbNj0d7;~7A5eheh`iDoT_@UZF8FiE'
        '1%==Xo^PG}%B<9F7h~-3SkqkcO{!dLPFvgb?73u#L73@ayx2-~z<njlX(nIdQU$A_+gh#2#^JHn&$ecKqt|Uuk=up<j)ws62?0Dd1aLwKhH11j1n^x#fR4`s'
        'd~68tlq`rQgaEut2=I6a$R)FYObG#*5CZRALg0^w0PG0?IW`30r8dHOSukMBq^M+EQbAWtnx3<+fw|>tqp)GWI}%*m&}P-z60cQ+gPvKdJ8I63>bBo4gV5V-'
        'zAff)tpYozi7eJ8@-*kpLIlE&EnHwkKJK#1g+>y1mQ`KUDtY!DxQmSllV0SvB1G(5q!C4teW~OIMiNBC&K~OU&ya5?ii{vc$a?7+5dcwWWx&V+V#&b;(8zGm'
        ';{m9Zc_6Sd+{irONBy(L|0o2$T|+=xJxqF8U}RoEdjG-}7J$9osMRBZeHMDH3}TBGS{(Ln<H8mP2zpTqgCNhk3=IqvdB}zZ`bGx5s5jfffS|V;bPI@kwXj`h'
        '0BwH2sLh$6e-^cQ6!?HNx%d6s+y6o}P(1'
    ),
    'solutions/I001/001_test_small_3.json': (
        'c-p;IOONEX5xyJne;{<8ouQ})rT7@1;{XPHNiPJ7EOm2NEeRAgnX!>Wl1q%lMu1#{z>kA{Fks{y1pYJL$InQSlDegy-kn)z?ZFJDyGRzRzWVAbe)8@+galnJ'
        'nm+gy`NVz0?;nN7FZlHuc3ReeHn(zduv?=$ckFkwg&YqZHsCtFSXnz^ck5H${F^AaI5maA((-uiM?oiy9Sjs57~QJ7Hwk0(wWyEl(R%$!Te_s)4~ykRf4I0O'
        'pYUP%gm?3a-Y}o|o_zSZe43%I7un1okGBPI4UK(m<(}%s`NxdKHPq`wg37dew|H8yz_#9el6cTt%<FD-pgEJ`dCJtSP~di3Gr*}AFx%UrgsL@;qFH`P&+ZVF'
        '1%n$>c1a&n?1w=Ro`)cM1qAUq2(pU@u<QUqCF=ej3|xw@#UM^s7@VQV&<y?Yy3ssi6@0{AsSoTI)d%*5{S^KbeK_f-x1<j2=U0dHyxOs~+WqqSz+TZD;s37>'
        '4`_~%#`knbPT!_Nu(zNP{EZaievxz;zFs8xPZ9|CZ^SET%O@bMzV>=FU+1#4gJV`uf#`KvL$QOw=-z5M0uq$%;B$6uH(Iu$TYYaktM{VT_O|Fui(Fk5K9HhO'
        'S_un%fqxc`tq|ZjC~Cdew&+2&jdGzxDV?JOVdSn@>@pza?u1!^85+Ok=mPVjEJr_io+k;-@+haHmIV7&L0$B+?Yuzt?O-I3O5cDY*wd|j)V0Q5kP6cy2Af<P'
        'T$#4{!xJu|-nK^DooAH?3HM<DJ(k-8O-wsjxDtJ@x6K|qn2h<nN17Hrt3iT#<UNujf<)Fr@24wtBfO_#>*#<8s-n_RtA!K<25PJvc#viad+O<CyEYEZ%IvI<'
        'Pww&F9msv_iWq!|&Lv(;+0}#qW;5)eCk<?Cy>)~kJFIVwZVCQJ2rJ#V^_CzPFh@(K2q$cWZtQ!+?f@-^w5Ct>qYvIEd$0o8BJkWEHxmaL#->O)SfX0=Y>B9`'
        'Eu0gCbc}E;&E*6f%C2La_F2rY=ni8)?Z@C+x3%BsF`fG<*ozy4q1S2<^~k4r<<LjCF57)KOoU!+k!^1ax7Ie3ZXaiJEy~uc_q!82VYUe2>MGYC!YBvl#Oaf<'
        'uMnU{6+@%_C2Y3$U=Xjn_W71+BJ~U14vxj?3+yoY)Ms^=H^G?((WbYf<qB&q>hbg9y@5Wh-VW{1j|FQGXrzgMhIq2{dfy>|+(_;h=Y;D#q$*K^8EfNrV{EX+'
        'vioUB9EX>OT)$qyzQYz8wUemZM(nlhFWd=pOFsPI*JKp4yTB7Kv}79DSEDeK!;HVcP@8S-IXtIS)~$TH3_v5^NJ#YPgkW|oMJJ?dY+<K3ruV>Nyx(B^5t#eQ'
        'W%9_0$kW<`;H!)`<6*Id#ktyPsy+1Cp}##^4n(^%0JC--h)XcjeLp=p9xq13kprH+H8|`GRM$ll=>{2JV3I6JokGMVM2X0<6cU!ELWC(-aU2SW^Na&$w2EVu'
        'C$Xr)NTpF2m0^yHX(fPHaU~AwWZ`DvHm$O#RB-}nC`(Qgo+wr(R57Sn4w9y_3VB5(%~BDngyka4(vnB46mg_Pd~n;hHR87L9P&6RX%^F5Wl~5gLoTCG@|>5z'
        'MaVLqC-@|hB`u?<lzCVtLRAzf6Br24gJ%QR8h*d<%)%HG!f_)rl~+}krZkEp6i>;LP=zevv8-qcVZ}unbB=KeV4=#>BripE^ej=zj((5Y@%-O^dil-QKmO<I'
        '7hn8wvw8W$-(P<Dw-=v(|Lm(jZ#K{V`;TXze)i(izdZlvcbm;`X_!Wv&GT=+eD<%uj>k3|niLZn^H{s=Zr=(dC%T04-PslBxnh#Kvc-&Mf=hwysLC?r38QhD'
        '<qRl579~nTnnA``s-h$ch2RxaLWM`rr%^vj)ba`$SHKgDDwDK=GG#2P@)8jDm^)@t#2aFo@ltSsL5o->?oJ+Z&T__&M11X=#BIQ?5^ANa4HCi6aQ(3ttfDoA'
        'KuNsCXH)?<ActudEk}>*^TN@7ZtY^El*?vW>Z?^>j$1FExCwn%yhmV)v!f1b(V=zyOiFpe(}?0vl%z?P%$v7^X-i#<uO;tvJs`)p57+KR*SX1p(P?}{%vXDH'
        'dG{Us{U75r_Ba'
    ),
    'solutions/I002/002_train_small_1.json': (
        'c-p;I%Z}W}72ON)KNPqg%@m98cp0zb00z8q3q-N%vb!WUNfe8d84F${*+fWe81U9G{8-ov14h<{k)MekpOITdvPt%|G&8XvK*BWZaUbWNdu}~_?*SoRTk*Q{'
        '{y?7EFZ}-4pFi;P5_U>dfNOT=?67XMYVEa8rWG<@Ivl`#dbV0^x!J96x#d3v-r4bz?=4pzt?fu?xi-CqyalZqdD9cuT3zyL-e>Fm$4z0A`oPbZjy^lPB_IE8'
        '`S>^U3GSIsa7#YXseJ0bsutNyKWA?qTtaQ$Sh**vw)Qb&ehJk&5wFzE-fkXO%rlK!K1$r{4CZySI#8cT@ib+shD)%gjqc&t3h3>1UO?GsOHrRD=k(+eUK-GN'
        'BK6PdU8;RI4E)m=1h2s$IE6ucb_bdrFerJ|-2#G5@r@Y7@d|?z9O>)6o81k|6IR~G?6m^H-l;&adp4AROG5>BXsEX&5A65LLwHLz@oBkZYq@*(0>NI>9R8{1'
        '2=65jcW90*y-gs3w<!?pegYAm!XUYqK-?~pHp4eU5T*Z@KG;74US3l?24U2tbr;dmoz2qpmRMd1yi-L5`3`!mI-|q@h*vbd%h`6_u(IXt>bq%;+Ve`8>%7$s'
        'Qgu~#Pw-kQ$qjTl{x>jpf`|7Yuhd?dyaUnH(uNYmbcznR7Q1|LN&^?WBVu{FuicT^1m;IWnkFpEveb_m_2WTFynQ2~$~)1tP9D3a*8)hXu0Rs(=*B#38*R=='
        'iP;g2Ev_`~jK|#N5f)x;8?DUFk;-9&=g@zL)pj@&-Sh@7c-N_Iy~q9~Lptx1x<Sjb7a$)xi)03nh>ENI=t9-pS<1JT4G5sjO9ho&2!W@e!oq>WXkxHqo~pO&'
        '#lBuG+to)$ew=lSao5-ydLN;2fo>_g7!km1`aN`{hHa&`mM>(7<*m>x!M_M$scO655TpX;Xvi4hhz(b@d7qda;L0Jb@mKZm!w<+F3`eqXytl{0#6pI#NmBHN'
        '$ObJN!Yk|wYXl)3A{<I{J_3iLYYC@Z7SkiT#n_MA(YsVl<qkSbr*`u8{0d>{l<avm&}rH^v=Q!$X5aP$pQFVQ(R3!adrdv6_B@#@UNm}r-rm@8y+sIDu55d7'
        'EiIfQrH_WbM1X3U_qB3PrnfY9jYhm~u1{XZdDJab+nbBi<=9~2iOcFRZM+i=qI745l?$vnuZG`?*9O`&YTGw`Hx#T!ppho-5#q?wseOwCvIDtW+~c<Mkg7!X'
        'dZ>*%jj_QN%kE|&u^e7rvi*7i`xaYhkWM16Yra>aJF_?RHTmenKaxSqZURr7&XRFpUktiT4io+iL#?-!<M5PHQ8nVpG602mBO%eE6@tmI;4K%nvAG%J7+(X6'
        ';eLhfM_}qFo5@2fB2Ov@f~zum#>;#Qi+h!oRCDOFLw`H8EQn^O0VeG_5SL)4`)+)2JX%bMnFEf!6<F+Z6xT%)sTvudW0EY2twQ(^lq?g}FChxJlrb+NnQ`!;'
        'DB~=YoF;J)@*w4SP8NyuMN*V9!1Jk~FsqY+tA*LPOoKv(5yZYI5*j6uWJN?J1M~)h#-j9-k_wu}+?Nr{xSz&F60m}Yf#l)AY}ZtX+cMxJj0&2DG?S^|f(kzo'
        '0S1*N1ti>OX_7@g4MjnVASguU7ZH~w1<E)E0`y>6!=-}1EG#oW3`-tGRHQO1%QTK@5C$lof<?acS(JpLq%rtq!s9SWFisB4msuQT1utjI0;O!WJ8Q>_fB)^('
        'k3anP*B@Sf``69p)qlQx_1(W-e(}rm@BhBpJpb*h=g&TW`RpGrzW#Z$`LmsOo6U=#zI*=7KZk3Z4UO^<jcKf%x7Tk4k|SM0`EJb$^h`1=HkK`9H06olVV0If'
        ';U^KJVUcDGkP2xKNda*RDPyq=qQK`oLDF#P&!CT!evqi83lWx(L>Lv)s)QnDEGV-A5ce=)ag00+B-kfG!4r-_^H4<AXW}RLN?^%M#5X=k>;dd5E?3H0BN5yT'
        'SD!k;${U??l*DU%Mdfe>q913`a`f0f&n@kz*3Jh?*=&}jzF76;aP<7KozOSMdjKXsIqIO|Ev~L#Nmzk^Wt7q&O<BUG7p%AKbyKK(cr7`j>j62$eQ>+yZEGhB'
        'MyK!*F}Zf)^4<gd_doJU_mB'
    ),
    'solutions/I003/003_train_small_2.json': (
        'c-qZZ%Z}u>72O-~KM-2?bd%JBl4t2z+Xf7H;~EGQc~!+3l_XG9yW2(<u{SZC1Oc)Qf;e8p3j>DNMv$NJJU+vhdQ?f(H4htOBS1I0>XN*V!*kDNfA;oUgamCR'
        '>n?bQeCEI5_m9}|3x2(ZolzB_&97V>?9Q6jANzQ=kmI4l23)5XD{Cv=ZhdMnzZV7<rzRFGEf3dzG_=yX-a_7jHI2R-Nm^^JWp!NV>-9%X;fs2}^JSnvT)d(l'
        '_ImZOyY+;>u%7T0^~C4usr#y0R5O1(MhoB?YWLEcdu(d&A1jvEP^}9IO55!H;^~bAt{KcHg$JF(y6)Z%)MrXOPnoKb8vJf&dpPw1c6*x_P&U?6l+oytp4}o#'
        '2Nrjv?2^9DZNDA{>^uhH3or=JVUS$B2F(r_l(Onx0fH~_r5Ge)g~1t)^mX4I!;R({tKcL4LV@7Ft3dEy*ih`(2?YC11cLwe0ulXR3Iu;abFkk-ATs`n-VoWF'
        ')Cc|s^dWxJ`ru1^IR@-k>4X0>0v0sIBT&v<`*0DR!uc{??}-(ZAUji3knf<krgKJ(hy+E`4@G;Hj+U)#SKph~nZ2xxyUknMAXQgI2TIo3Xz8HK@z=poVFNq|'
        'd1dy-<sGP|);^Ump>uX1t=i>_T^6L;ouC@nz8<z5U0{8bXHgVWN*T>~!bLK+Ua)U8RC%YGcF@PJ>8%1%nj6pr8@h4#+QzyIQet_;Vuu@xE7P{&@Pv!3wv9Dz'
        'H_&PT3HM<F9a4S(n%Jgya3#CWZ0kKXFd6H)PwECe>t2DrH+UpR1c|Do*-s%%EeB8e*3$tI)Ol&3(hDUBEL3=NFn~03c;KF?w`*fxugu>1@FdRQ-GkgU{t|-^'
        '(YeB~lwVB<U^V?7I#R>7GFwj=vcvnW&@I8g2w`bzzupk!0@morl;MPpG_|`=+z!xkC~Nvu-FyE5*@KhF7K!KfxS4p!FgHz#-VxoPXGdg(ZQ-3Dq+^ET)m%=%'
        'q2_wVnW2jL72RU)r<xR8o2D8z4w%mU6zt^<!q6Gr%WCA)ymIIxTvyG$?MFgKi!G|@T<+JJdXnwqXs%?@*!6yYVkhkuAzX#>{UNRPa88^)nfe+5s&(GiW(YFR'
        'N^Bd8c-^(nQKoU!Eo3`5UQU-|hpERyRflmCoM{kaJ2zUc@Xlp5eqKB`(5ExozUjO1!fFH>X)?S*2C{T!-y(thJnk0fr0+bWD$%_i?`GJIxxp5%eHezsb9i~k'
        '_v;nxTWq0GJBhxn<=&|7!k@6W<iq#hC8L<#1)dB-OQv~!H3~C14EPI7wcb_(hv$-ts!@-Z2^hp135g!P5X_F1Y^CyzE!~vI^cYx7_Zw_K0&_q4O73|Pd0Y)3'
        '47ZGt@vz*&;#}o5)gAim(BA`E9z?gZ0JC--h)b~2eK$R99xg`2kplyJEAZIosIH49GBq+j$0B*0c!hva^HgLJ1C^GMk_lsir5Tqf8bW4anyErS$pwcvW1&uj'
        '&<T~LNW(AzCJyT4;AY`ADbujfQ49&g^E4K*=0!|3M^_mrny8YAk}8@elIfUdlBG!@LSD!y)G|7_?V1X4TX<$7iVK=XG}Eb)iYg{l$dt%L0YWlgOpO1tsDc(@'
        'Sg4E@vD766$|WWO^x)aTwSi9-o;i!6QpPb=sm{tWO%fVLA>yET%rxV%h*U|j=u*fe5(4v-z?sgHI4fj%^sG?Ij((5Y@$`q!pa18ZpML!2*}wj{**yQ>-=2T{'
        '=VyQY{>i_;*leEs_wP@>{L8a1|Mc`9-)%M@P?m(7&C_qce)7++#$%fejq?eOd8}Qww{HZJ6J0|2Zruv>Omjv3wMCq!QYaZ^X;~CZ#GFP2(gi3$8pc{dl0wRP'
        'qQf|3Qi_smso4?qY1EGrwG5%65=4wyrHYnNB%Ft3RsiB237#a9BHj?uR1{K3Oj<@N_Avz$f@gd|#FxHF{08hQsaMKcBN2ufZay6ZD{pKrQ4(+Q8I{8gsD7G7'
        '%hBWeJomJpTRR^q<*Qj<_0_5`$E}x-{Di(M-Xk#i*-;0TY|*-YCM9Vs828U4&N;U0ym{N(rZD;VS{j_L2jrOdA?#kZt)DEIoxw-M9C{F!x8K5_p8<5N^^E'
    ),
    'solutions/I004/004_test_sample_medium_1_instance.json': (
        'c-qBRO^@WZ5xpDme;{<8ogu03_!yt#00w+XF9eD#b#qrO2^2M+iQ$9oi;cuafLsm3Yafz>0V8L_$e+o6{EQSSsarkMv%PDN*T62OyGRzRUcGw7{^;$u2no7c'
        'G=1;~@{#+7-#=jcFZlHmHd@wzHn(!Nvs<G(ckC~-h3pUQHsCrvJFs@bZVpd*^PhNdcGJXyrRCwF9|fH-b}&$MV05c)-z1FDm!jUU^TYK=ZHdNasO!D?<Fgal'
        'uvg25-Oh%;W;Wr8Y~o|t1n;t93ERi>$NhZ)TtZ`CTDix%aW`Pj;u7k^RD#O1Teo<#Vu5YF`9|tNZ!xpm)q&<nlE*1iw?cv2U5UDfn{L3YuZt3@);NwbO3&%h'
        'Euykua7PxO(^o0@tAW6dgTU_qAv^{`a`p;L+ks%sZ~_CD;Y%S%=m7*rI5IRtzlVG@&rk&)@H+*9|8@cq{`LY9|E>ZNzGgPbiEJ1<t`Pi<DMWY=3X$BmLS&}|'
        'BBpOZAi_H^NRDB^_&qB`d<uhKDG=eE0ujE^7ew@$EyYi?RP^QqBKq|&i1<V{>2ZAsfA1GWbVqOSW4#gIw>~7NdL!cZsSnZXJs{#^7-aV>4=%%(LcsVh(g*iv'
        '#4BjaM<A`f^lvskL+;YFgJV`uf#`KvL$QIu=-z5MA`+DC;FET3H(J)BJNVvqR&PbE?RC+a7P)#*_&|zAX(cT51^%}_N;X0m;6W&Az16npLAH%@v4jbo!vkUD'
        'rdaGUAmru-wE{CVe#_nkCP?Ev4MR#P52KXQbkvey+bXDwUbdYV$i5wn1XAfMPy~CrwGX=1*fUaLdc<IpYlAD(Hh*}+MbzuoXuI*W@*v?pyuZhKd!&hJ2MZUX'
        '@AbObVh58kop(snqGvToP!GIEvPY1}TIlU`g>HoRRID8z5J6Q`8fvwWg1|tHl>?8_%wf+x-K-CdLvvtu)`vIl@!lQAed~%CypPT$UQ7AKgaBqUY@sI&tZTh?'
        'gdrQOZ;fsV{zV8Y-MICZAQv!4OQr}XY=my?JH&1PExWX)PxXWM-X&YG0@)()+!i+z2N}kuNI6)dTJ&s*sIf1c6NGe(a4gOF1RTn)W1RL`%)hfcjQwUq2A8_6'
        '{YH=J+)%+*Tp<j-R)eTVI?XG)M#6R3Zo6S3G+*qIZEp*=*fx`J?}u|O%GS3uUH)na<VKh^f_QM5YY<_S1JpTTyI)ef$*&NjMioP&{WbH?9c&zfklnV=*GxmH'
        'Ur2YbuTNiKkIBbAvE9fCj`WB&y&WwVSawm5pBGOK^l9~aXor5RS%X+3Q~XQB^QG6@4msqea=$nyT=OAYi5kpU9={u7gEdy(4@BZ<ygcMu_5!vYcG0MxL|r#x'
        't7U)YPMB-*{(FBUqn_PHo_Mh()6~8g#hL8J{27MYtZPr>Ii<30<>O@l8u3O>qDQ9%vtubbAzg0^JH;_Q2^JIn3OkU%+)^%+2Tn&G*B%64WxN>=i#06H)lOFJ'
        'uGMxe?$L4}+KmC2<!i@Xf|+jn>DBRYF(&pL@cga8VPBxWF8W9}NcsYk<Z<FeB2lsgr81_{GS1SF=SdYq4oajIOT&caQK_N?!U$D3%PZhvs#Kmxl|v~Y-3gS1'
        'tEJm23-MeG36o_?<1|*hjH%*K@f;*gBzmu?q*)@Eig_+rmXvsXDWXt`-JC~>uMxL}XO>2BNwbLNDw9G|$x<0IndWH;sbD-y^O(^{mb47RQs%6Tg{mk}E-(<F'
        'JI@9#HGH`6%vlswB95udR9;nClF%>;Q9mV*nPNOnBU#Y|Se1$-N>hwe0A~nBoR^~7dzPqXd%t`2c=n%9U;OL)|NZp+^KU;{tzP{1A1|K#{rOivKK<^q)#~Zb'
        '|9twzm(RcW{Mpw(tX6-fED2YuXa9ck^qaqp$5tyE7ZV!uWIOM!?*)<@x`Ybe*#ppX#U*uRi#W|hDn*oMRavq$<}@m^oC5{O!dOX2GRQbjR2YX$Ac?pVitRz4'
        'hW#i}%PVA5K^kLJnWPnz3Fl#zBQ+V1Ql2D&BHj?uEG<PUFlZ6U*xi}3H03#85b>q261M@nN_gx1Mh+Szf*<4huU@c<))WFI@fu%J1zdp~rg5~KKCaITNBg<8'
        'i;+?;n`Nml4*GK3dj7}_>D%Hx0#h8Fc2J8Bt%nb#EK0Dt?x7U(kcIiYc|Dl6)W!H<@=gzD<QVtv+O6n1H(4+`jqiy0YA-HtzlHz)4?c&=@B'
    ),
    'solutions/I005/005_train_medium_1.json': (
        'c-qBROK;@H5xyJne`xTmmHNS__n1A~0Sx$(SrE<c=1lK$NTS(Pq!>OVxx{c{81U6F{5aSL1BTB=kUx`s{0vt&$r*AqT1m0A5mwMlb$30!s`{$-<9FXdC}=BQ'
        'cfot;WA_cde?<0Q;On{CXi+JUxs#Kf+#21wXMdU`X#Z$;0nYKsLfUe>S-$e(_gQdqD5Ak!@^q<3s+Jqu8<n@p=tf?(#EsGCyxO0W<@vLw0Abx%)n5F`$qmtv'
        '+eJgKM#JtH4ZR^6b}X9U3CqdM&?nQ!y}dx4tJ=OXbI*0{EI`csTvf|Zg3>fwcX*hwz&2id5PHyAi0o>1RDC4K<0VryTq<|F<W;8*)hM&R%nMaE#?>gn^b{Yx'
        '!b__R+{oa<Z4!Pv5a@9b*fk)~V<3blx2Uuo2-fsBV36GeK@u$>I8q~h-FJJ)2k`_|@DaV1An3ypMELs&g51zj^mt3rWlKFAMTB>ZhusiQcniXNK!OPGMiAs!'
        'Z?HQN#C`Ne_7><Nyaobx41(xR^l%G~bRoVO1M>U$fnCcF?BVz!dU$^L|1J>GJueW~upN183q*7e{BZ9JM0QhiWb7>vM0A(^f!+81z;1vbW&aaDxIY74K~p?a'
        '!s>Hpjzyz67p3i8VFjh)oh~YsZ&Yt|XSEmr35uroF}toCBx~L-zBjGaTV82<nYX5aQeEUd5WJRJa;v%=eyw+sq{A6JRC%Sh+UA`SO)Z@-EXI?2iW{-XXSa;v'
        'VslVgf$3|1Wv>FCVw{mM3p4l$DT}it9`0@%sj9paP3!rwYkDITD)ohu2wJ+akJ`rA6I4QY$Uu*411IA(|9HfOSL?=TyYW@!L4tc=zk_spppj{MtIl}W>2<w@'
        '21Y|Tk5S!#X4wlRA9;;vk025i*W1yAuDREguU$C+f-*0)s^p9b0;4L(obnh=CG1O2*XyOQuNPt`eR^QWYj+rTjZ0$iAt)DM7Spp40f?sGst(m^UFo$e7_@=>'
        'R-hKaUx2XGwL5PR)B?n4(dglb4cE1OjO<2%WEa->se1Im6SP&9L$z>tw}s2dK?c4_RP+|f1~gm5D`*R+1Rxze98z;S0tc+?Do*<-rvGKP;QL`e2Isn|{6&xH'
        ')K9^dUjPi9mOZbAa+*$deFW#C*|z;q(7Tp$1>bZwcV|sK()NBdSG;J<^1geq;bsjGE=;-h;6^$)$C5sn`Vs)DW!~4?8<|K6y2b!rSLKtHaUgXw+79-~>2hc='
        '@!UtX8#lp`2GORogX9cy&a2_`Y~28zR<HY}?}mic05p_|-$Hz`bb8xD0lA6X&E9d>c~GiI_GZY9zYV^rHKg4SL*#0B{>b&~ncB9{LIZaqd0F$V7Tt+^VJ^{!'
        'AN&CgWOfyJ<cSuI6Z>o+X0#jeC*W$mu6zwoAr)04p3fc7fHxE*Xmms{DHgot!ZkLxqaWisFq`fd(0)iw{p2Ef<VfUs<w5XS2Fvi6uhr~b<v7*u`fS(V9xVr='
        '-58}N?%EYDf=IXBxN$t4jfi~>`0A~c!#)Rcoi&lJq2hB0l18y(2!dIbW+f{Kk-TIqVv11Axh%3Y;#pc`iX=%Hmqeyz$Ym085yo(nFq(*{*s+sU7c;eSnX*EL'
        'k&1~Z5*#Iwq(y`!RVB@oz_BPvQeuJAm=hV%jFU7j5=ILiGRb$_KJa@5xXm3-!l=M$h%=cAF0depU_>NYQmBLznkHF9a3~5~Fjk0+6cLvtR+w^dMB$xgqt3PZ'
        '^Gq`(VOa7g!XlMfS*CG}S;&Aq1&xR#G)h8I;#iR~;c=KG;3rp<$SjVsf|q;E0;p`Sch4O!fBD<%AHM(ZuiwA==C7;O>;HW5`rCiL`uyh?-~D~HdhzcsUwrzn'
        'SD*gl<ySwgR)54KW~<f9AHRL^^=HGg)e1-Xh{iP5PTR|Sf#iUffWBM106mjbV3)R#;*=+Xhgn({1xX@`!y?V7!b+tql0wC)N-2#cR1)DlDXHX=>_HzV{XkK3'
        '6Cx~C5`kB#z@;i;N?Dl|3UCh-8pj+1-YUdtQt*U>(>xTBvzb77(u^kiLVV*&;x0f}aW9>A!=Q#j@H1Th#S>QEn4AM8Ucwrcs|zLiaTd)-kL&Z?mHpJ(`A||W'
        'nt7_v7JWHfJ$>dT^i}d6fXR=JI#ux&q{}TS1w>*pZAo-DE7rYf3Y`zzl2^JMkb~blvs>P_ZnA)P8kUI3v?rH$-+_O>0e(lx@c'
    ),
    'solutions/I006/006_train_medium_2.json': (
        'c-p;J%Z}Vc6x}274<)ZBGv)G|EXkT6MPfroR=MiByAro;mCM5nhy}0#@emSQgm^4qfrMBi#Ltk&XK<@*ciTOkOeRW*CYtG6Rrhh~+;gixdh-oJytd+X=e<Qf'
        'vY+ttd;b0demsYb5*47$uAJ=bMyu8ydw;T!{h{3kT&E`sYs<}MdCHmJ3A~d-lkd$f_m_Sov|O8BL*9Z`jl3F(Ypu?CwO?n;^#@I1i@L+|d7zI^uBpd=v3mTg'
        '^#nJpC%C4b=y*N;vYzSBeLN4&p*GLGyN9Z_5wK={4%M<0uhh-fE*{>QXBuZdDBbG}R(AD%pgvOMane)`mtc1r-NT_5(Cf>*fU?n+q*-!GkM7{50gW4y=#;+5'
        'b-x${{&5I`XFw1fgCIV60iN9e0$bs8A&7zn1V<Rs*L~-rmAvX;Fi%i<@3ChJ1Un`WN11mlm@VxvR`ASN!Rr&F@M`n28#b^1a$*#`7BOO1>j_`67=_2`sr#z>'
        'f21fp-iPcNedzx$QWRb%McJ#AB6b{t@Fr3e-AIa@I9#Je*>xDum(n8pYXHn^iU%N!I=A6MI)<}ln%)x2D}i^as36}!uT^K17!dJ_rgueKmJXIRZx^4N)~GG7'
        'l)21X-5^yLMSFtRQb}&0%kjT)Nd|+Odw3A?N^O<NI}lARJGV%u^nh!z$!EJXaIran)zf|Lw(MPCfh=Va3p4!3vM3vb#M?F!s=O0T>(sGpdM$vI>H;Lec5ckA'
        'w$bK<lvo_m*xyRy%DBxP9#P@dy3xvP9H|^cxDTUuNO%V`(M@mQjCY+{*IR5~G8A*0)D3!;y#RU3c_e%Mh^V;Qjv-Xdou_<l$$<FDyi`!hnGSdwD!eyv2u%!j'
        '%v1GxY3%ET*;?-(#Bts&!d+vp(7T7u1%{>UY(xO7>9^348rGFsTe^@9-fo3%3I0Y1OI6$Th9DELMnlF7M{KyN&23^ffR<fZ<6qUSyLZSI3`eeTJh#Qo#6pI-'
        'NmBHN$Ob(d!YgbF>jWVkG90evbOa6+*YZudDyH{(i@6^vl6S6}%57W>TW`xR5Qa|4o>v2zrj=b6;kszHZ9mXCoNW<JXL7sN)T3zc2Xn=XMlbi<6C1AA2;m}>'
        'Z4R!bg>xkI!OWKkP%ZPmRxZdSRM;~b@w#fCqKw0+n~Ao!znm_|_7V?WRl8y19cd7yJ2P0$@XmQP{5^YYpiiULebaZth1Cc&(!{+%99cTGZIM8B8h5jE+;$#P'
        'mB?NXcjI<rZm`B{ccYM44$lwSem#S2i!C%LCy|#m-zw3a*c1Aa+`IcW8Kmqg@Wjb18K?ExAj@Po-cK;qdR;jVPbC#qBOcBZP>44Y5<OZWm>dh<a$y^rn=y~^'
        'DKMMu7ubFTrhc-O+_EC_uyP={TgJ$En6F`WuCj`1c73+%Z-<rz(QGupq+L7W60CIFjnA6<vjMT^fMah37W*8fb=E|xM#kq@B#UCJ5Q4GPk9{twPXk|MG0no1'
        '@<?V0jmsbvkfF>KQ4s`58nQ$H#7R_^Wk3ZJa`&~sGjK6;8<%NN$S{J~7ezv&B$BL%sAN#G3<Qlu=_e%>G>y40BbISLjf*5;1rGzsce5Pzy+Yh(p8X_@3YvyA'
        'ld0f>3O^B;c#<UrB;03dl0`lZML{v;LS%jsaamHJjAJ4|cb+wzEBIjMnfYN@@+hJrm04M)aZH0SK=BkT@}<wBBorl$!7mdYhe?8Ya$vs9;wUS4x%Vtk%JzQu'
        '+VS|$PoMt!%fEm9^5n-)R;#D~eEamLubzDK$D^M=Tdf}b{oSK4zJBt>=a0YteYJX*`f;#YJ^t;dM?ZWy99ykul#ggkW9_uPd?k<^=n~3zYZjnqk_l?BEo3z1'
        'iQr+DmPO$w5u;&|W(+7m8bne+oI=W2EQ2WUIZsL^`HUsgoF61=9zujAAh9T<f|gLkj0I&@0OB4dERH!vydk7%Qt*Uh(mWKAjhXmK!ZMcZiTK<HiQRx*#hrEf'
        'ZsOHQ1UJLghfc8aM&}$Q@e&_VIb49~$5}KVJ+{wtOZ%y{^MO*fn)y|qE&6iUdiual=&RyA0Fxgbbx`pZt&2AjOK29w_Kg%H4B_;E_13*^3Y8C!CFgTFABVJe'
        'QMbHp?O?&=6uu$m-%;@eia-AW00s=T'
    ),
    'solutions/I007/007_train_medium_3.json': (
        'c-qBS&yVal5x%dq|3j4Xycyex^MgIIXBKItz0gmQV^_NUUOI^qXP9Bd0l2VQKuBB>V%Y;6kPv5t_-A-O{tU`a(w*+kOwT~?Lz>ZaDt6iR)mL9t&zB#6<avHm'
        'imLO!=Y46P@c9e6f569E*l1Y-+U%RFo!zv$vD<z$S-kzG-2!}1t`4k?Fq^|&&isSGzdANie{Oks=tn^#TGO|XHPGr>ot`AxR^N*9!S}D~+y?b&kj)SJ>D8Hd'
        '=+ok%r||^OjEA0yhc3la^<_DWX8O24&4*j4%%homtt;yvBNn$%9tPqUZN0TGk2B_*+L@06_dA1eouUubLI}&0DQls?t~PBC$6laa-)A`#b!#a~NqkKfmx#hZ'
        'i!0LTnmi@jPs4yNV-P%m0bRm?T|I$jI}8d@c4t7aAwG&hk{)2Nz>&V{yZv#4dBV#7f;}h@?7I^Pep*oM!Ue^jP*4|=2X-1wcxvL$3@|#U7!ODwJCwlhP&D{*'
        '!La8PO!O?#ctXKYO3qcxMOA|>gAhIdLbL=z@+{Rjubjy_(TI{uLJ%%Pz#o7hS!^Ek!Wh^PAH^Vy{x{(a9u&^tg9<0TuyC?vS)m_lvU;vg24~_4|G$$Jf8J!Z'
        'D3Za2C##g6sf{@J0E5*-`VcHZz%M;m*$^MsNcLapgZ(oA=GXZvkVfA+IpX7SHcZo7V)+G#PUj_L8|Yiz87&7y{Jid6(3YixWi6V6=ejX^D@twdv!<<)ss};)'
        'QdCMSVW7+K*SJg4L3e%J2wADO+GHKbx>EKoK}4qOfoSC>o2_a=$juR~e%n`W$=(IFT^g_`3DY!9!jSMZ7?S31YXxQ2$+~g+*wuY2!7KC~C=Uy|HZPjGHCJAN'
        ';dw1qxNh;yxXf)HaS`RZZnfDsS~-w#9iHDI<sHyoTlWTTMAzwcwZ#JVhHyUdsv143UV?hzJbHTsJy{C99gonJaGtWYr2`_UvO+_tW=i0<P-5o5VKi~raZgw4'
        'Lt|eZn635Y(K*h$#ki|&68+E7xx`}$yBQI{X!<R5UIpt?uPtG`4d%B*w;ujQ2n$`=_qB&yz!;4;-f+Z5=*oQJnGK+27uNWxeDT?*-WH5Nwg}v}#l@b54DY7A'
        'yf>bz(X;VHiDhA(Af&?$htyn;z@g?^#%UMD^zVlT?|!UF{;jS{x6ola)sw#!cL+nLRWHhcPScxR9pQUfZ<~G~^sb~V;p@(1_FY|#vb}H3rO4~{aJ}8J5$zfw'
        'JUGghhiH|BbENc9*H;KorLw-#?vP2UuxeVw>(oA-GPa{`Cfoi#IbDVYCSSX#cJ0PrC=lItX0Y5~&P6$Vo{bym)97_y_uY`N3V}wNxGBVurPJF631s_mH`^y{'
        '<snr))we@#+-kfVtTFAb8G4q(^G&v1Z(!SC2@TrmsryQ7wd}6!j`rUB{Il<SgP5HH?>V9M#(sS>2(!0q@K<=%YF#=GPa)-HEnm+spb>8*Bzm+$Fgcc@5z-d6'
        'FylSOVPMwX@38zlnCi(!^1_P9>(YVXvWzF=X0e9ZzS3%{+11&uz8zW?M6+oDChgi0*TYD+-8k61oVAEO2ON7#u-IoPuCpT26*4}<AQ_LWLdYN%s!%*H@<QY^'
        '3V`K7qT(Q=lFB4uL{ctzfpSbaK#~LDVUlnNB!N^#J9RQ}H**^mNsz0MLqugB6CQKLa!wS3f~6oyBnuiBM3N*DRB@IHnnZaVuv~<J61y(}sP84>HuFs5kmn=`'
        'NvaYlBwjC;0hMtY=MW3Zk~rm*gfb_25acqYImZAA5GL><Kz5#6xYh9EnP*1Bun?RRnW(fVk|-iU7@&Ac#;Kx=$Du4p1hj}n6vi>$QvjnXjd+@iV((d^l<ocQ'
        'wd3vIfByc@-~Rg_-@g0f&sMAV|N8CwZ+`XeH-CHcr(djAZ~pnaH(&kw-B-VS`}@DHRzD<|iPh@uU%q+shp&fis}<qdh{n{`uABRdKysu@DBq1a06kR<(~W5h'
        '8A(JeMVKZ<p3|5!66Q(DfFL&lt|UYWB#cEW-~kmPE|?OE?m-_r{UA~EBV<@Wj68!xk^=IGv7ktEK-|NaMUfzgH-sdKa}f)?v<Ri;V-V9gW+{vJM0|84u?w)O'
        'gtJcHPW%dq;Ci_Ji4&}>ZZm<Bc#mUL26rI)u@}u-kFE2}(taxKY@n2lW}fPsgSs4+Uca&(`c%9JV6w$l2c>AxdN3t1nuJk8a7qf3l#^+M_1Aq{=Q<mPCFk?7'
        'KMvR4ow^lGV;c)zPU8$Qo$R#b<B#y?KUMAl`2'
    ),
    'solutions/I008/008_test_large_3.json': (
        'c-qBSO>gA55xp<4|3T2%W0RC9O4(!PoDHzRUeW`BB1_$zQA>h896O6WB)Md<Nf02{AjoD9$ss_Ha}eauWIldIid3sx-Im?%nI5lU!>uA&WW9RzSn97n{lxS9'
        'x{zh-|H%8wKH>A1boYRd*RV3G0JPbWi><wDOl_C_Y_xd0McWBDPA>MWwd_{=tDN~Kp?`5`qW;wKV&9L3S~gwZKw3j%Dt&h+*)--_7Q1n_KmM}H&{+0Gu`_>t'
        'aU>f0xM=9zXu=bt364a==c4hSvvdmE*W<_Cem-17**%!KSEjT(V9fFwiv3Xhys6f9@GxV3S2^=R=ziN_WOuUz<xG(Clqo8y!OqTQ(ZZn{XqLBW26@$3j#5f4'
        '$?O!FchKOBB)TMzN%-SHpz|Pv_ka-0fe>9hf@xb2x~4yZfsOD%2t=?4!3;<GvTt{g59Sdn|4VkSK(LP|5d3aQu@g&*zK=lo&%^zaI+H}OyYcWdOGNkx!TX2;'
        '!RKp(-BTO%!v*4aZBRmw6i3X@sSj)(1AdA=@RRi65h7_rd{`j(hY3V*uRsJ(DiHL{0zu~mBKRl*K|fp|*cm#arxyr%ia@Y43q%qh>mSGy^bhyx1ADwiet<qC'
        '<TQ;uSs%iC^&$Lt`Vf75eF*0Dfj*T!L?^}*9*HM9!y6NOvh0W>(IoTP;iqLMc(Ux!V=uJy2iEWC4Ei0OTff<{-sUOvJGuvga1H`-Zv7U=^qY%wVsIi2#2f~P'
        'T%Q+@6L?@ld=P_x|A0K8v)_i$`I|g=e<lRSI(^38>n6AV2FUy>dkLyD*TdV@$UGZq*ISM8bC9jc3P@MbH>T~38bI;0s&`>q!5S<}S?@hpb!XPHFx_ohHx;VZ'
        'Uevylr8Zi2(5Cp;xl__`s4*W`LRy%$>CzTdRcd>fAR^=WKsIWXPG&VA)#?CPzv)XiW#@uiau&xl4io(0LBfaEGk;xaDAHC{wd-Wss&5o{xw!%Dp}1Gwv$|@!'
        '3opm$yav_YG&r)E<`!>Yk;SrVOt*5xav0$}+`UE8JD|O$>N~iSZEKe08l~JDg89rVEA*^;1^Suu=<NXXR3XiJvxO<8^OP<v9S}gB<^~EqxfA>b3QQb0ghm!S'
        '?wNAAZ|uuGv$eiB*vEOd2)C8Zq5lOsSGX-<R~rN{ntlzfSHiL|OUoB;h3PHOt%v^+!rYX0yz-C=7-Q#cPPoBFnzH-M>sEl4ZCIO6#k0?!du!+<l11XWHBR;{'
        'WOz31Wqs%A3O#q8EU+xB6NGd);gFik4RCn<TEZC@#rTDJjb}epCI8w~g`4Ow9qY+o%NvBDHM*CDBhy%(yE?*gRjuoO!)G#?qpG$`?O;`IZtz_fUC69z4i?xY'
        'E7>d&#J$aIdB{dvKnF^bgAQFIM5Rvq(zsp5Zy>O08bs`_ecWZ!o3xWF+~1|AO|ih#D;L+c_3&p(#58R;SgtVZvKT&3UJcM^XO?}{w?oQGgc^zB-WVKRTC=W^'
        'Lbf|=C+noGJtV8A`)0_Fn~i6KB_`fAMxJHybdjytD_GZ9M1y*I`nHs7quL9*qPg|H`25G-pk{Z0_ng#vo969mkY;b&?p@$f%VptMJcg7Nm3lQjfI+;GlIYP&'
        '!RT1YS}I%GvfG?v(-}@Wy&Eh*55|hJkvy|9@~UtkxGdw&xL7V>vaYbA+HEUsTj35Z3u3ow07muNQrE*s*X^dweKENtb{uf@Ex=-*qPR}V$dt(W6oX_uvKqmO'
        'mNKVtK%!VF6%)Y&7E0g*AW33S0q7{mAyAS8nbJ%s0hC3#P?RJr+3HgVHxsu}9tW8YIYd-tf^fk#%Wy9SIZHs1Naa-IM3Fd>RCAU{8b_H3SSG_j%k2v)Dtv*s'
        'O*~T(@{GhGNp!5FB8mzXP$d$PfsmBNBH@&TDkE8d2To|lrOpWuCh;IZww@cfHt_R_XNI?0E;%PE)=8enQAC0e!zYSyswv|lR5^)&=0ZlH5O_`rjOrxfNhb51'
        'XN6+6^Scv|H~;$8yT5(^zkh%K_AkF&EZ+V15AVMF?c3k~^YveUy;!{d&mUiZ^Sig-{N~M{{;^p6l+Y+xEZ+S6yVrmIc38Gp5T0((7%#TV`t~f49Ox1Xc-`%R'
        'o@l0sO<TxFEQOL`66aY)1!pA8;)DUxB@Vb&5XBHP7U_ToR7#OEEj8VNzPafKiJESq!W;z0Q^ktpkVT9Id6EI*9tsvkk|5p?l2~L?NIbL*6}Ni|Dg;ZI*b(u;'
        'mc&lLs*=t+Hoks|L~ysb`Gpg#v}#g`l6Z@KR0=ns`ps=Ly?kt)r<V3(X{Q6FY&6qUU+vZ9F!l1Ky`%4n_W(>fd)YxDYqailNth532@DPi6Gid(=HoB>rpin@'
        'v`fzC{tY=Cd%Npe*0sG@@NfpZh;e79EuVgZzyAlkiCBm'
    ),
    'solutions/I009/009_train_large_1.json': (
        'c-qBS&5!Ij5x=jr|3j4Xycyg1aKawhGmEs+Ug)RDu`AtvFP%hAGR&~r18`xrfRMN%#IgrCAR*2O@z3x+{tU`a(w+45yq?+lSgA+TDcj|$Use68(qDf3k>~kM'
        'DXP~0k@uy2!sjpO{sA8^VWVXUD6=bPJ9%exV~_o8l6d<=yA8Nb&KA-}berWVC;my~pB;**KbO2*>QT@L)Aa_j28^!N&6|WV`cjnpb-G-CRp%(I`m)@MzdAeN'
        '4ZWK;^rkn_J-uNkya|qZ<A2JsIc#4|U-$R<a0ylS!N|SVmAwId7MD;iUGWQ3Z|&k?#Qd&y;se+HwnNWuMhB`RP99I0vK9*L?n0C;9I64czRq$eYGZShlJJ}y'
        '-6Dz(4DLvA!(9S?HxTG?5TaW^V8=iR&+d?EI}ke4pTHnJ1p$v25FE*ozUtdO<b!yE%Kw7hN)YVn2qJhmLC_N=#ePtN2=3`kaKfALI6=^7BZ%OB1VNA0M)24K'
        'kp?G<BVo_L55X-M1jjIl9+@AkhaZF>4j;x3!L9rdJRLv8PtOmxwA^r6QBTJZ@jd+sPxuob_a}HZhKL`5A;Nnx#2vb4e82AbGz1af0zr5T0{+MZ!B0UDJ#c^s'
        'ZzYKES>G_&^AJSzBm}{ZjSvrh?f71taWEr2|4Rq^K^f!Zy#1&n1-su!5k7pRxWib*PtFwlF);}4_u3UboHg%&fpzi2w3&V{+O+=$!2CLY1+vqZZj2-2b=J+U'
        'x5ecbAX=T5kZqthy6v<a5b^W6cTU?%9VBbfES~G8(_2yM?mBBsjpe#<+LxkIT8R$Y4F5W3Bn^k;^6?~OrQYf;YeCkPvc?24nd}2$<R+W#G9cvU09W7imD{pc'
        'LC#qercs=vX&Up05;jEA-_{Dstd(`++D2RVMuJ!9D^MPiTHU>9YSW#01-j=MWI1hcW!&ZtkGP0(T^rqPTv|Dha35aZV%a;OJyZ7`T!^;S>uQT6<_+F_;#D<j'
        'R=ouE!fEvO2zs&<dOKdBE8#R{Ynu*;pvnpjrJAv!Z=l4;frDtuVV8TlS}%otwGdnB%Y%EIb_;P^+aUU%qjHJY5_T~nfZp_5XuS&7rC!^F@irLW64iS6A0aGs'
        'W!GyDa{+zqywSoD8=<T26R+C<N_K9I-^v%Ced=wY6PPUm&uwwDXCXt|l$ZCNr)t#Pd7{L!uu2fp!NMUl=Ob{~cWlOK=f(8vWP`RJ^0I%a>(Xs>m`?TNZ^aeD'
        '&}!9-(q+?Bp8Gn&by;tlen{wKwnf%$m)W(t8e7+XVkt#lo8^9cVk68NAzWN#t3w!N;T$rW91KGW0jgBiSK3`NQ56=ALA-9tr(4FB+|F8;zYk8EVSUNh&Z}L^'
        '^^X*YHf=XZE->bz9KO${Fx1)Ubzk@G5U>h?#x!xmnM;;dZyQV?JEpX=bHY|0rmClUGsMR2M%!SGVRr+8XLERd$kyuxY#S`0fjd2QU5Txh?U_AcuD#Dc`>{8W'
        '*-hX*N3`BJvs?_s?Cpk}Gc>hYmoA4Vm-4cfujdA6#2XV5HCiH=6id+vX$xC)qaEWwG@Ed)u>3rj>dAWY!jj1A(t+Tjj5p(9v4+{X(sF9ItFv8wJG3l_-Npb+'
        '+_g(w4?W$s<8b$K)*|*f;Ig*_i+zUNIx8YwVa8|ZB#UCp5E2qd5`c(^f~Yh~Xh1{Ysgz36A_)}<Wf0{|rEwlg8O5ql97Ha|B1oc;@7Sq>tC`xkNP=925yVvH'
        'oJ2fQERTp{P_PsviDf}~K_p3HK~=<3L6bP=0n0@gD6xANKz=U~x0z<j!zd?7NK%zZA&I1122}Et=fDMJ2~V+Ggfb_25acqYc_dUpfG~lE0NH6aaH-+vGtCT}'
        'S|Or{$V8<@k;E|x!T`xrvWP0mA|A?u#6Sx!;*fK+QvjogOqAw`p1-d}1$(`F?s)sJU%mg^cmMnMckll4%hl@rfB*3Q+uy$X{XgIQ_1CM_oB#ar&DXzs_w{ey'
        '{^=j9)lUhHgVpNo-@kqH=Wm8%s}+f|5sj&>oj2Ey0?7d{A$>R90`ycdNo?3cMiRlL2-Bp<bIKz|!aPYC5P&3zl!O@biLqD(Q9y;@1ye%NJ?LYjA1G>m1tt{m'
        '2(3yaDIkv-3yL%c#69FJjs-!yAtVXU1s7<v2xVmN<dk!kvRNX2a3ZlAu&RWUPQUv46()k~;rbVju(H}@0x9tt$EXahK=xxVnztTX=b26WskE~prK~seP+u(S'
        'a@czQ%690R<UIhB9c^_`iUy^NAt?wbemEh7C0LK?G}-#=-qg9yhH1$uT{g(U?%lOp(KNQRpmiFDi0NuaE+2n{pZ^267S#p'
    ),
    'solutions/I010/010_train_large_2.json': (
        'c-p;KOK;@H5xyJne`xTmmAadcCgWp#jsqC*#j_xq-Nl*S<&Xp)ie$rw#1|X3g8;r7h8-W0Lx3RX!0?~RK7K~3o5LB-h|);Avl1j|SnRH@`ntZaO8Wf$_XzRo'
        'LYA%fJMy`G!sk!e?g1Y!VP#YSXtQt5w)U<uwcYmVXd$~z+XeWZp6yv{*{$|>IrATU@9faTy{YBtz8?*>Y`VUIw1&o1`sPWpY0RZ8Zhil(%FtN$MX@t~adspd'
        'cE4=+&20P!X2XtT!{)N_K4dAI9Q4Kbad(~vmr!<h-rRFj+7mEmc?rdSDqh}HYy0x>#=Nd_=7ZF|w!_SBq7UUv67wZfR8oUooy($yLpRVYuhR_js<Abi_~&$X'
        'h0Hr>a6ufM)BD`_{V?G382Gnfz~(UEXZI+yEe2iFAA!JTcqarR+=F1IMEbICcZd(>5i0K!eycw4cc%}*+v~$IMg{YX;`@wxcM1_aFrV;9KJk1${-Y^G@Gym#'
        'Wk>iRg*X8_!tfCUBDe*Da1Mgx!~$V6yb}T*yq!S!w+e*+?gS#bNho$=f$$%1fM7SXi5{3ua3q^(ULL|nlZR-Y8|)$S5S)5|V2mDNM-rb>AlN(z(JdeZb0CNl'
        '3xv(^?g=7(JAnvp6^P(b1>)2b1fQo=@K_VXLnXq0lZog+@E%_v9yCArC!QaYW6d+Bk1#*nCJ+AoM=18@8W|sxNWtDnAMCFIFt5s<f$GfV-f=d~uD6Bd<se&='
        '6_Bo=Z%o@6H6Y?;Rqv9vRXSLfvfg{H>dvfXVY=(IZYnI*y`()QOKr65piS|ob3w9TV1kD`AuY_>bZHB!Dzy#9kLVa5$VRQw$*KmVS{>l(HGS!p>|D@u&Y~m|'
        'BEc^f`@t~tdFx6;k+!O;ojkTx-zXrtxdKg)&sF!NuA1(Q<d_|4kl?1lH=AW{^9B}KEUU(JD_2zxBV324w^;EGXVO%C2N$w!&9Yo0f60){2c)dfv+fn>C(a|;'
        '0Z3FK&3bc$DW&t2E^Rd+fI7_$6nY{AUIPVQ95{r=5_Y9$%H_VXFZayW`t;x&=iMUQR`w3PkI}ipV=2GbAb{EQYiLOc%fc*ey^s}NZ-H(J{zeFMQ`+|x!BW5+'
        'JF<yzgN-z0_W|ivfR=4qn@`1)k3J-8=p+`4#C>aAOe|y=n<iP`5nZ9@j>rO8VVxkPLxjWCoNs_b$+ZP%To&Vh;cATiP?Ee$Qx$HZ!*ryRx0Y83Lu+&|3s+1d'
        'J9jj~_o`ag{ZP*n0(+`zyVSm`%8hF8I&&ejsyQUQr&h9AB7}QKS#romTR4Y;rUy-5BS582`_i~WMo~h}G>F$t`*_Nx8?_VF_I8)krbsXK+-0@xHr@<DOw)FQ'
        '<pS?q7Q^Ssw1GZ5v+S$B9WJayps`Hc5aNoZHR~D+$hPBlvQJv(VW|?`H^bey)fgKr@!DN4B({d9n=D^1U|l1H2I(aFx|D09+B3VOxh5Zf^m{UB*-hYy(^;}<'
        '*B65>lWl)L!%)j*;c9qHDJv@Vd>Vj3ys;qBqZNYDv68h^me{h}#IczLCe8f{=|^DXlg;Fb6_MwK1Hs)go{XF25+?f!E2-U<XIp+dv@D3-ssR|aYg@PkGhMfv'
        'x#sDlL+on6Rc`?n`xK>hLLyUQ#iy7g4<oA(EEKs08bu7W$OKOk83s}&pjDhv%{T*2Wh7)GBx9kDLmJa0i&-v(;5y!_QwLWQw^1JZnGQmTn92kVMW}feQq3Xf'
        '2`Cz=oQa$&8b^}pkSCJGQ6_wz$-vigJM*Hx7l_+5U=f5FjRTtKSV=_{6Ut{wBq9S0k;ftl84XlMGvCit!m?26oC4(%0|C1A+`y%QKTSMy>}k0SL#kq(<ar!L'
        ')DL_VPsKxqNQ5F#IgNnjLPmiQ7^eizbP|P0Ci9(Vg;KWjyVH)B|M|=7fBf>l|Nipor#~+iuYdd7>z}`U_1AyD`1_ZO#fx9RfARHqufG23<q!W_EdEGY<S!O4'
        '|M~NaAHNy4EfzFPH)xD)?YzD|2_y%)gz{Z?d!Q$pD{8MT;53#($smdIEMp?%G|1wF0|kivP%DUHh&hk6ANov6k#j9I+kw96^Mgc9k5EAlBE+a-MRUj^&iy>e'
        '0C5ilk0MDCZwP2CGASemEdv$WGX=vsOt{z;;++GDU4X2T&N}{a;+0qku7{h?oM5F@lS-7tYn-A|xB}I0deOA?Se~c0>_=*+LrK|erdNHj$ID^q`7_(0Z;JN-'
        'Ogh`@ppZ3M_h+Oei2cOJ5h?cZHpU6oTlP(rnRFPIoX`FKIE1}DbuH`KHWm!d;0!UI?6l?m_wf7wd+VGG'
    ),
}

_COMPONENTS = {
    'generator.py': _define_generator,
    '_shared/constraint_validation.py': _define__shared_constraint_validation,
    '_shared/seeded_driver.py': _define__shared_seeded_driver,
    '_shared/source_paths.py': _define__shared_source_paths,
    'solver_code/solver_repaired.py': _define_solver_code_solver_repaired,
}

"""Budget and incumbent bookkeeping for the standalone generators."""
import argparse as _budget_argparse
import hashlib as _budget_hashlib
import json as _budget_json
import math as _budget_math
import os as _budget_os
from pathlib import Path as _BudgetPath
import tempfile as _budget_tempfile
from time import monotonic as _budget_clock


class _ConstructiveBudget:
    clock = staticmethod(_budget_clock)

    def __init__(self, limit, input_sha, output, started=None):
        self.started = self.clock() if started is None else started
        absolute = float(_budget_os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC", "inf"))
        if not 0 < limit <= 3600 or _budget_math.isnan(absolute):
            raise ValueError("Expected a positive per-instance budget no larger than 3600 seconds")
        self.deadline = min(self.started + limit, absolute)
        self.supervised = _budget_os.environ.get("BENCHMARK_STRICT_REFERENCE_RUN") == "1"
        self.limit = limit
        self.seed = int(input_sha[:16], 16)
        self.input_sha = input_sha
        self.output = output
        self.trials = 0
        self.improvements = 0
        self.last_duration = 0.
        self.last_completed = None
        self.incumbent = None
        self.optimal = False
        self.last_checkpoint = self.started
        self.checkpoint_seconds = 0.
        self.finalization_seconds = 0.
        self.work = {}
        self.interrupted_candidate = None
        self.search_returned = None

    def remaining(self):
        return max(0., self.deadline - self.clock())

    def admit(self, anticipated=0.):
        return self.remaining() > anticipated + max(.025, self.checkpoint_seconds * 1.2)

    def active(self, anticipated=0.):
        return self.remaining() > (0 if self.supervised else anticipated + max(.025, self.checkpoint_seconds * 1.2))

    def evaluated(self, began, family=None):
        now = self.clock()
        self.trials += 1
        self.last_duration = now - began
        self.last_completed = now - self.started
        if family:
            self.work[family] = self.work.get(family, 0) + 1

    def cutoff(self, began, family):
        now = self.clock()
        self.interrupted_candidate = dict(family=family, started_elapsed_seconds=began - self.started,
                                          interrupted_elapsed_seconds=now - self.started,
                                          elapsed_seconds=now - began)

    def finish_search(self):
        self.search_returned = self.clock() - self.started

    def accept(self, incumbent, optimal=False, *, force=False):
        if not incumbent["validation"]["passed"]:
            raise ValueError("Rejected incumbent from original feasibility checker")
        self.incumbent = incumbent
        self.optimal = optimal
        self.improvements += 1
        if force or self.clock() - self.last_checkpoint >= 30:
            self.save("global_optimality_proven" if optimal else "search_in_progress")

    def save(self, reason, original_checker=None):
        began = self.clock()
        incumbent = self.incumbent
        if original_checker is not None:
            result = original_checker()
            if not result["passed"]:
                raise ValueError(("Original feasibility checker rejected the incumbent", result))
            incumbent["validation"] = result
        status = "optimal" if self.optimal else "feasible_not_proven_optimal"
        bound = incumbent.get("best_bound", incumbent.get("bound"))
        stats = dict(
            solved_status=status, scope="full_model", end_reason=reason,
            elapsed_seconds=began - self.started, nominal_limit_seconds=self.limit,
            effective_limit_seconds=max(0., self.deadline - self.started),
            search_returned_elapsed_seconds=self.search_returned,
            remaining_budget_seconds=max(0., self.deadline - began),
            last_distinct_candidate_completed_elapsed_seconds=self.last_completed,
            last_distinct_candidate_duration_seconds=self.last_duration if self.trials else None,
            distinct_candidates=self.trials, accepted_feasible_updates=self.improvements,
            candidate_families=self.work.copy(), best_bound=bound,
            interrupted_candidate=self.interrupted_candidate,
            last_search_abort_elapsed_seconds=(None if self.interrupted_candidate is None
                                               else self.interrupted_candidate["interrupted_elapsed_seconds"]),
        )
        incumbent.update(status=status, solved_status=status, scope="full_model", best_bound=bound,
                         input_sha256=self.input_sha, configured_time_limit_seconds=self.limit,
                         elapsed_seconds_current_entry=began - self.started, optimization_search=stats)
        incumbent.setdefault("solver_metadata", {})["budget_search"] = stats
        if self.output is not None:
            self.output.parent.mkdir(parents=True, exist_ok=True)
            tmp = None
            try:
                with _budget_tempfile.NamedTemporaryFile(
                    dir=self.output.parent, delete=False, mode="w", encoding="utf-8"
                ) as fp:
                    tmp = _BudgetPath(fp.name)
                    fp.write(_budget_json.dumps(incumbent, ensure_ascii=False, separators=(",", ":"), allow_nan=False))
                    fp.flush()
                    _budget_os.fsync(fp.fileno())
                _budget_os.replace(tmp, self.output)
            finally:
                if tmp is not None:
                    tmp.unlink(missing_ok=True)
        self.last_checkpoint = self.clock()
        self.checkpoint_seconds = max(self.checkpoint_seconds, self.last_checkpoint - began)
        print(_budget_json.dumps({"event": "incumbent", "objective": incumbent.get("objective", incumbent.get("objective_value")),
                                  **stats}, separators=(",", ":")), flush=True)


def _budget_api(problem):
    import base64
    import types
    import zlib

    if problem == "P0092":
        return types.SimpleNamespace(**globals())
    if problem in ("P0123", "P0154"):
        helper = types.ModuleType(LOCAL_TRANSIT_MODULE)
        exec(compile(zlib.decompress(base64.b64decode(LOCAL_TRANSIT_SOURCE)), LOCAL_TRANSIT_MODULE + ".py", "exec"),
             helper.__dict__)
        if problem == "P0123":
            helper.core = _load_component("solver_code/solver.py", "_full_budget_original_feeder")
        return helper
    if problem in ("P0158", "P0163", "P0204"):
        return _load_component("solver_code/solver_repaired.py", "_full_budget_original_" + problem)
    raise ValueError(problem)


def _budget_check(problem, api, data, candidate):
    if problem == "P0092":
        reference = getattr(api, "_budget_reference", None)
        if reference is None:
            api._budget_reference = reference = api.calendar_reference(data)
        return api.calendar_report(data, api.calendar_unpack(data, candidate["rail_primal"]),
                                   float(candidate["objective"]), reference)
    if problem == "P0123":
        return api.core._validation.check_solution(data, candidate)
    if problem == "P0154":
        return api.check(data, candidate)
    if problem == "P0158":
        return api._check.peak_rail_check(data, candidate)
    if problem == "P0163":
        return api.validate(data, candidate)
    return api.validate(data, candidate)


def _budget_enhance(problem, data, incumbent, budget, api):
    began = budget.clock()
    check = _budget_check(problem, api, data, incumbent)
    if not check["passed"]:
        raise ValueError(("The incumbent does not pass the original feasibility checker", check))
    incumbent["validation"] = check
    incumbent.setdefault("objective_value", incumbent.get("objective"))
    budget.incumbent = incumbent
    budget.save("search_in_progress")
    budget.finalization_seconds = budget.clock() - began
    _FULL_BUDGET_SEARCH[problem](data, incumbent, budget, api)
    if budget.search_returned is None:
        budget.finish_search()
    budget.save("global_optimality_proven" if budget.optimal else "time_limit")
    return budget.incumbent


def _budget_published(problem, argv, started):
    parser = _budget_argparse.ArgumentParser(description="Continue optimization on a frozen benchmark input.")
    parser.add_argument("--published-instance", type=_BudgetPath, required=True)
    parser.add_argument("--output", type=_BudgetPath, required=True)
    parser.add_argument("--incumbent", type=_BudgetPath)
    parser.add_argument("--time-limit", type=float, default=3600.)
    args = parser.parse_args(argv)
    incumbent_path = args.incumbent or args.published_instance.with_name("solution.json")
    if args.output.resolve() in (args.published_instance.resolve(), incumbent_path.resolve()):
        parser.error("--output must be separate from the frozen input and starting solution")
    raw = args.published_instance.read_bytes()
    input_sha = _budget_hashlib.sha256(raw).hexdigest()
    data = _budget_json.loads(raw)
    del raw
    incumbent = _budget_json.loads(incumbent_path.read_bytes())
    if incumbent.get("input_sha256", input_sha) != input_sha:
        raise ValueError("The starting solution belongs to a different frozen instance")
    budget = _ConstructiveBudget(args.time_limit, input_sha, args.output, started)
    _budget_enhance(problem, data, incumbent, budget, _budget_api(problem))
    return 0

def _electric_charge_slots(plan):
    for ev in plan["events"]:
        if ev["kind"] == "charge":
            for q in range(ev["start"], ev["end"]):
                yield ev["node"], q


def _electric_cost(plan, jobs, data):
    if plan["unused"]:
        return 0.
    cost = data["cost_parameters"]
    rate = data["charging_parameters"]["charging_rate_per_time_unit"]
    events = plan["events"]
    labor = cost["driver_cost_per_time_unit"] * (events[-1]["end"] - 1 - events[0]["start"])
    charging = rate * cost["charging_cost_per_energy_unit"] * sum(
        data["time_of_use_factors"][str(q)] for _, q in _electric_charge_slots(plan))
    late = 0.
    for trip in plan["trips"]:
        if trip["job"] is not None:
            job = jobs[trip["job"]]
            late += job["penalty_per_time_unit"] * max(0, trip["arrival_period"] - job["expected_delivery_time"])
    return labor + charging + late


def _electric_shift(plan, step):
    return dict(plan, trips=[dict(t, departure_period=t["departure_period"] + step,
                                  arrival_period=t["arrival_period"] + step) for t in plan["trips"]],
                events=[dict(e, start=e["start"] + step, end=e["end"] + step) for e in plan["events"]])


def _electric_same_itinerary_assignment(data, plans, jobs, vehicles, rng, group_size=None):
    # Transportation bookings remain sourced at their original terminals.
    # Conditioned on the existing one-haul itineraries an exact assignment
    # can optimize all compatible customer lateness terms jointly.
    import numpy as np
    from scipy.optimize import linear_sum_assignment

    groups = {}
    for vehicle in vehicles:
        trips = [t for t in plans[vehicle["id"]]["trips"] if t["job"] is not None]
        if len(trips) == 1:
            trip = trips[0]
            groups.setdefault((trip["path"][0], trip["path"][-1]), []).append((vehicle["id"], trip))
    edits = {}
    for group in groups.values():
        if group_size is not None and len(group) > group_size:
            indices = sorted(rng.choice(len(group), group_size, replace=False))
            group = [group[i] for i in indices]
        if len(group) < 2:
            continue
        due = np.array([jobs[t["job"]]["expected_delivery_time"] for _, t in group])
        unit_cost = np.array([jobs[t["job"]]["penalty_per_time_unit"] for _, t in group])
        unload = np.array([t["arrival_period"] for _, t in group])
        costs = np.maximum(0., unload[:,None]-due) * unit_cost
        rows, cols = linear_sum_assignment(costs)
        if costs[rows, cols].sum() >= np.trace(costs) - 1.e-9:
            continue
        for i,j in zip(rows,cols):
            vid, t = group[i]
            plan = plans[vid]
            job_id = group[j][1]["job"]
            if job_id != t["job"]:
                edits[vid] = dict(plan, trips=[dict(q, job=job_id) if q["trip"] == t["trip"] else q
                                               for q in plan["trips"]])
    return edits


def search_electric(data, incumbent, budget, api):
    from collections import Counter
    import hashlib
    import numpy as np

    plans = incumbent["plans"].copy()
    vehicles = data["vehicles"]
    by_id = {v["id"]: v for v in vehicles}
    group = {}
    for v in vehicles:
        group.setdefault((v["designated_depot"], v["designated_port"]), []).append(v)
    jobs = {x["unit_id"]: x for x in api.units_of(data)}
    if len(jobs) != len(data["transport_demands"]):
        raise ValueError("Expected one physical booking per original published request")
    chargers = {x["id"]: x["num_chargers"] for x in data["nodes"]}
    current = Counter(key for plan in plans.values() for key in _electric_charge_slots(plan))
    costs = {vid: _electric_cost(plan, jobs, data) for vid,plan in plans.items()}
    best = float(incumbent["objective"])
    if abs(sum(costs.values()) - best) > 1.e-6:
        raise ValueError("Electric truck objective disagrees with the original replay")
    rng = np.random.default_rng(budget.seed)
    seen = set()
    dirty = False
    attempt = 0

    def checkpoint():
        api.charging_decisions(data, plans, store=True)
        candidate = dict(incumbent, plans=plans.copy(), candidates_tested=budget.trials,
                         objective=None, objective_value=None,
                         algorithm="Exact compatible booking assignment, joint vehicle workloads, "
                                   "original route and time-of-use charging search with complete fleet replay.")
        report = api.validate(data, candidate)
        if not report["passed"] or abs(report["objective_recomputed"] - best) > 1.e-6:
            raise ValueError(("Electric truck control replay disagrees with the search", report["violations"]))
        value = report["objective_recomputed"]
        candidate.update(objective=value, objective_value=value, validation=report)
        meta = dict(candidate["solver_metadata"])
        grid = report["charging_grid_validation"]
        cargo = meta["selectable_first_trip_cargo_variables"]
        meta.update(variables_lower_bound=cargo+grid["variables_lower_bound"],
                    constraints_lower_bound=grid["constraints_lower_bound"])
        candidate["solver_metadata"] = meta
        budget.accept(candidate, force=True)

    def record_occupancy(after, updates):
        for vid, candidate in updates.items():
            after.subtract(_electric_charge_slots(plans[vid]))
            after.update(_electric_charge_slots(candidate))
        return after

    while budget.active(.003):
        if dirty and budget.clock() - budget.last_checkpoint >= 30 and budget.admit(3 * budget.finalization_seconds):
            checkpoint()
            dirty = False
        began = budget.clock()
        attempt += 1
        first = vehicles[int(rng.integers(len(vehicles)))]
        vid = first["id"]
        family, dirty_rows = None, {}
        active = budget.remaining()
        if (attempt == 1 and active > .8) or (attempt % 301 == 0 and active > .5):
            family = "compatible_booking_assignment"
            dirty_rows = _electric_same_itinerary_assignment(data, plans, jobs, vehicles, rng,
                                                              group_size=None if attempt == 1 else 96)
        elif attempt % 4 == 0:
            family = "charger_time_of_use_and_vehicle_start"
            selected = plans[vid]
            if not selected["trips"]:
                continue
            lo = first["available_from"] - selected["events"][0]["start"]
            hi = min(first.get("driver_shift_end", data["time_horizon"]), data["time_horizon"]) - selected["events"][-1]["end"]
            if lo == hi:
                continue
            shift = int(rng.integers(lo, hi+1)) if rng.random() < .34 else int(np.clip(rng.integers(-12,13),lo,hi))
            if shift:
                dirty_rows[vid] = _electric_shift(selected, shift)
        else:
            family = "joint_workload_route_and_charging"
            selected = [first]
            pool = group[first["designated_depot"], first["designated_port"]]
            if len(pool) > 1 and rng.random() < .45:
                second = rng.choice(pool)
                if second["id"] != vid:
                    selected.append(second)
            orders = [[jobs[t["job"]] for t in plans[v["id"]]["trips"] if t["job"] is not None] for v in selected]
            if len(orders) == 2:
                if orders[0] and orders[1] and rng.random() < .4:
                    i, j = int(rng.integers(len(orders[0]))), int(rng.integers(len(orders[1])))
                    orders[0][i], orders[1][j] = orders[1][j], orders[0][i]
                else:
                    src = 0 if orders[0] and (not orders[1] or rng.random() < .5) else 1
                    if orders[src]:
                        moved = orders[src].pop(int(rng.integers(len(orders[src]))))
                        orders[1-src].insert(int(rng.integers(len(orders[1-src])+1)), moved)
            after = current.copy()
            for truck in selected:
                after.subtract(_electric_charge_slots(plans[truck["id"]]))
            for truck, order in zip(selected, orders):
                if len(order) > 1 and rng.random() < .4:
                    rng.shuffle(order)
                latest = min(data["time_horizon"], truck.get("driver_shift_end", data["time_horizon"]))
                earliest = truck["available_from"]
                candidate_start = earliest + int(rng.choice((0, 0, 0, 1, 4, 11, 25, 55, 90)))
                vehicle = dict(truck, available_from=min(latest-1,candidate_start))
                rank = [int(rng.integers(2)) for _ in range(max(2,4*len(order)))]
                extra = int(rng.choice((0,0,0,0,1,2,4)))
                pause = int(rng.choice((0,0,0,1,4,9)))
                built = api.build_vehicle(data, vehicle, order, after, lambda trip: rank[trip % len(rank)],
                                          lambda trip, node: (extra if trip % 2 else 0, pause))
                if built is None:
                    dirty_rows = {}
                    break
                plan, after = built
                dirty_rows[truck["id"]] = plan
        if not dirty_rows:
            continue
        filtered = {}
        for key, new in dirty_rows.items():
            old = plans[key]
            simplified = lambda plan: [(t["path"],t["departure_period"],t["arrival_period"],t["job"]) for t in plan["trips"]]
            if old["events"] != new["events"] or simplified(old) != simplified(new):
                filtered[key] = new
        if not filtered:
            continue
        digest = hashlib.blake2b(digest_size=16)
        for key,new in sorted(filtered.items()):
            digest.update(repr((key, [(t["job"],t["path"]) for t in new["trips"]], new["events"])).encode())
        fingerprint = digest.digest()
        if fingerprint in seen:
            continue
        seen.add(fingerprint)
        after = record_occupancy(current.copy(), filtered)
        change = set(key for row in [*filtered.values(),*(plans[x] for x in filtered)] for key in _electric_charge_slots(row))
        if any(after[key] > chargers[key[0]] for key in change):
            budget.evaluated(began, family)
            continue
        new_costs = {vid: _electric_cost(plan,jobs,data) for vid,plan in filtered.items()}
        score = best + sum(new_costs[vid]-costs[vid] for vid in filtered)
        if budget.clock() >= budget.deadline:
            budget.cutoff(began, family)
            break
        budget.evaluated(began, family)
        if score < best - 1.e-8:
            plans.update(filtered)
            costs.update(new_costs)
            current, best, dirty = +after, score, True
    budget.finish_search()
    if dirty:
        checkpoint()


_FULL_BUDGET_SEARCH = {"P0163": search_electric}

def _run_followon_generated(problem, folder, data, incumbent, core, started, limit):
    if problem == "P0158" and not data.get("peak_day_boarding_layout"):
        return incumbent
    if problem == "P0163" and not data.get("fleet_dispatch"):
        return incumbent
    raw = (folder / "instance.json").read_bytes()
    budget = _ConstructiveBudget(limit, _budget_hashlib.sha256(raw).hexdigest(), folder / "solution.json", started)
    return _budget_enhance(problem, data, incumbent, budget, core)

if __name__ == '__main__' and '--published-instance' in _sys.argv:
    raise SystemExit(_budget_published("P0163", _sys.argv[1:], _budget_clock()))

if __name__ == '__main__':
    _key = 'generator.py'
    if len(_sys.argv) > 2 and _sys.argv[1] == '--_component':
        _key = _sys.argv[2]
        _sys.argv = [str(_SCRIPT)] + _sys.argv[3:]
    _load_component(_key, '__main__')
