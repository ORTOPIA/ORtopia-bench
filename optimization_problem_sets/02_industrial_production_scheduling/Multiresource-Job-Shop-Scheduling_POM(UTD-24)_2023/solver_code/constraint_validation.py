"""Explicit checks of every constraint stored in a Gurobi model.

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
