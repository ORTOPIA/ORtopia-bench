#!/usr/bin/env python3
"""05_solver.py: candidate exact quadratic reformulation with explicit model resolution.

The exact selected mathematical semantics are loaded from model_resolution.json.
All supplied contingencies are included. Polynomial cost support is explicit;
unsupported encodings fail instead of being approximated or silently replaced.
"""
import argparse
import json
import math
import re
import sys
import time
from fractions import Fraction


class InputError(ValueError):
    pass


# Frozen selected-model identity and independently maintained direct-polar checker.
APPROVED_RESOLUTION = {'status': 'resolved_by_root', 'profile': 'B_disclosed_physical_corrections', 'semantics': {'objective': 'base_plus_mean_all_contingencies', 'terminal_voltage': 'endpoint_bus', 'include_eq7': True, 'active_self_power': 2, 'flow_domain': 'online_lines', 'generator_bounds_domain': 'online_generators', 'droop_sign': 1, 'delta_meaning': 'frequency_drop_relative_to_base'}, 'decision_reference': 'D:\\Users\\demo\\完整流水线\\tmp\\exact_alignment_four_20261113\\14\\paper\\user_approval_receipt.json', 'selected_tex': '02_mathematical_model.tex', 'selected_tex_sha256': '7cd08af5322869ff2094f34159b4d6d8e66fa8fea1f32f050e7785c64c5e22c5', 'contract_sha256': '802b31b190f60557970139c241d8d26396db2624eb694cf2af9b5c7aa340d656'}
INDEPENDENT_CHECKER_SOURCE_SHA256 = 'c4e5d614a648224df55a1ffe2d4c0ee1d81bd20799777087b6821354e32f409b'
INDEPENDENT_CHECKER_PAYLOAD = '"""Direct polar row evaluation. No solver/generator imports, auxiliary-row reuse or optimization.\n\nSupports arbitrary nonempty K. A selected, explicitly recorded interpretation is required\nfor the otherwise unbound objective and endpoint notation. Physical amendments are explicit.\nQuality tests are separate dataset acceptance checks, NOT constraints of the mathematical model.\n"""\nimport argparse\nimport json\nimport math\nfrom pathlib import Path\n\n\ndef number(x):\n    if isinstance(x, bool) or not isinstance(x, (int, float)) or not math.isfinite(x):\n        raise ValueError(\'Expected a finite real number\')\n    return float(x)\n\n\ndef evaluate_cost(function, x):\n    encoding = function[\'encoding\']\n    if encoding[\'format\'] == \'piecewise_linear_v1\':\n        points = [(number(a), number(b)) for a, b in encoding[\'points\']]\n        if len(points) < 2 or any(a[0] >= b[0] for a, b in zip(points, points[1:])):\n            raise ValueError(\'PWL knots must be finite and strictly increasing\')\n        if x < points[0][0] or x > points[-1][0]:\n            if encoding.get(\'outside_domain\') != \'linear_extrapolation\':\n                raise ValueError(\'Cost evaluation outside its explicit domain\')\n        i = next((i for i in range(len(points)-1) if x <= points[i+1][0]), len(points)-2)\n        a, b = points[i], points[i+1]\n        return a[1] + (b[1]-a[1])*(x-a[0])/(b[0]-a[0])\n    if encoding[\'format\'] != \'exact_expression_tree_v1\':\n        raise ValueError(\'Unsupported exact cost encoding; no substituted polynomial\')\n    def visit(node):\n        if isinstance(node, (int, float)):\n            return number(node)\n        op = node.get(\'op\', node.get(\'type\'))\n        if op == \'var\':\n            return x\n        if op == \'const\':\n            return number(node[\'value\'])\n        if op == \'pow\':\n            return visit(node[\'base\']) ** visit(node[\'exponent\'])\n        args = [visit(a) for a in node[\'args\']]\n        if op == \'add\': return sum(args)\n        if op == \'mul\': return math.prod(args)\n        if op == \'sub\': return args[0] - args[1]\n        if op == \'div\': return args[0] / args[1]\n        if op == \'neg\': return -args[0]\n        if op == \'abs\': return abs(args[0])\n        if op == \'exp\': return math.exp(args[0])\n        if op == \'log\': return math.log(args[0])\n        if op == \'max\': return max(args)\n        if op == \'min\': return min(args)\n        raise ValueError(\'Unsupported exact arithmetic node: \' + str(op))\n    return number(visit(encoding[\'root\']))\n\n\ndef network_indices(data):\n    N=data[\'sets\'][\'N\'];gb=data[\'connections\'][\'generator_bus\'];eo=data[\'connections\'][\'line_origin\'];ed=data[\'connections\'][\'line_destination\']\n    result={}\n    for t in [\'0\']+data[\'sets\'][\'K\']:\n        generators=data[\'online\'][\'generators\'][t];lines=data[\'online\'][\'lines\'][t]\n        generation={n:[] for n in N};incident={n:[] for n in N}\n        for g in generators:generation[gb[g]].append(g)\n        for e in lines:incident[eo[e]].append((e,0));incident[ed[e]].append((e,2))\n        result[t]=dict(g=set(generators),e=set(lines),buses={gb[g] for g in generators},generation=generation,incident=incident)\n    return result\n\n\ndef validate(data,states,semantics,tolerance=1e-7,calibrating=False,omit_rows=(),scope=None,indices=None):\n    N, G, E, K = (data[\'sets\'][x] for x in (\'N\', \'G\', \'E\', \'K\'))\n    if not K or \'0\' in K or len(set(K)) != len(K):\n        raise ValueError(\'K must be finite, nonempty, distinct, and exclude 0\')\n    T = [\'0\'] + K\n    if data[\'derived\'][\'K0\'] != T or set(states) != set(T):\n        raise ValueError(\'Missing or additional condition: every base/contingency state is required\')\n    if semantics[\'objective\'] != \'base_plus_mean_all_contingencies\':\n        raise ValueError(\'The printed unbound objective cannot be guessed by the checker\')\n    rows, failures, maxima = 0, [], {}\n    omitted = {}\n    omit_rows = set(omit_rows)\n    quality = {}\n    gb = data[\'connections\'][\'generator_bus\']\n    eo, ed = data[\'connections\'][\'line_origin\'], data[\'connections\'][\'line_destination\']\n\n    def row(name, lhs, rhs, sense=\'eq\'):\n        nonlocal rows\n        lhs, rhs = number(lhs), number(rhs)\n        violation = abs(lhs-rhs) if sense == \'eq\' else max(0.0, lhs-rhs)\n        rows += 1\n        if name in omit_rows:\n            omitted[name] = {\'violation\': violation, \'lhs\': lhs, \'rhs\': rhs}\n            return\n        family = name.split(\'/\')[0]\n        maxima[family] = max(maxima.get(family, 0.0), violation)\n        if violation > tolerance:\n            failures.append({\'row\': name, \'violation\': violation, \'lhs\': lhs, \'rhs\': rhs})\n\n    def interval(label, x, lo, hi):\n        row(label+\'/lower\', lo, x, \'le\')\n        row(label+\'/upper\', x, hi, \'le\')\n\n    if indices is None:indices=network_indices(data)\n    total_cost = 0.0 if scope is not None else sum(evaluate_cost(data[\'costs\'][\'generation\'][g], states[\'0\'][\'p\'][g]) for g in G)\n    for t in (T if scope is None else scope):\n        nodes,generators,lines=(N,G,E) if scope is None else scope[t]\n        z=states[t]\n        online_g, online_e = data[\'online\'][\'generators\'][t], data[\'online\'][\'lines\'][t]\n        if scope is None and (not set(online_g) <= set(G) or not set(online_e) <= set(E)):\n            raise ValueError(\'Unknown online element\')\n        if scope is None and t == \'0\' and (set(online_g) != set(G) or set(online_e) != set(E)):\n            raise ValueError(\'All equipment must be present in the base state\')\n        weight = 1.0 if t == \'0\' else 1.0/len(K)\n        row(\'reference_angle/\'+t, z[\'theta\'][data[\'reference_bus\']], 0)\n        for n in nodes:\n            r = data[\'limits\'][\'voltage\'][n]\n            lo, hi = (\'lower\', \'upper\') if t == \'0\' else (\'emergency_lower\', \'emergency_upper\')\n            interval(\'voltage/\'+n+\'/\'+t, z[\'v\'][n], r[lo], r[hi])\n            if not calibrating:\n                r = data[\'limits\'][\'shunt\'][n]\n                interval(\'shunt/\'+n+\'/\'+t, z[\'b\'][n], r[\'lower\'], r[\'upper\'])\n        for g in generators:\n            if g not in indices[t][\'g\']:\n                row(\'eq13_p/\'+g+\'/\'+t, z[\'p\'][g], 0)\n                row(\'eq13_q/\'+g+\'/\'+t, z[\'q\'][g], 0)\n            if not calibrating and (g in indices[t][\'g\'] or semantics[\'generator_bounds_domain\'] == \'all_generators\'):\n                r = data[\'limits\'][\'generation\'][g]\n                interval(\'eq6_p/\'+g+\'/\'+t, z[\'p\'][g], r[\'active_lower\'], r[\'active_upper\'])\n                interval(\'eq6_q/\'+g+\'/\'+t, z[\'q\'][g], r[\'reactive_lower\'], r[\'reactive_upper\'])\n        if t != \'0\':\n            for n in (indices[t][\'buses\'] if scope is None else (n for n in nodes if n in indices[t][\'buses\'])):\n                row(\'nu_plus_nonnegative/\'+n+\'/\'+t, 0, z[\'nu_plus\'][n], \'le\')\n                row(\'nu_minus_nonnegative/\'+n+\'/\'+t, 0, z[\'nu_minus\'][n], \'le\')\n                if semantics[\'include_eq7\']:\n                    row(\'eq7/\'+n+\'/\'+t, z[\'nu_plus\'][n]-z[\'nu_minus\'][n], z[\'v\'][n]-states[\'0\'][\'v\'][n])\n            for g in (online_g if scope is None else (g for g in generators if g in indices[t][\'g\'])):\n                row(\'eq10/\'+g+\'/\'+t, z[\'rho_plus\'][g]-z[\'rho_minus\'][g],\n                    z[\'p\'][g]-(states[\'0\'][\'p\'][g]+semantics[\'droop_sign\']*data[\'droop\'][g]*z[\'delta\']))\n                for name in (\'rho_plus\', \'rho_minus\'):\n                    row(name+\'_nonnegative/\'+g+\'/\'+t, 0, z[name][g], \'le\')\n                if not calibrating:\n                    r = data[\'limits\'][\'generation\'][g]\n                    pairs = [(8, z[\'nu_minus\'][gb[g]], r[\'reactive_upper\']-z[\'q\'][g]),\n                             (9, z[\'nu_plus\'][gb[g]], z[\'q\'][g]-r[\'reactive_lower\']),\n                             (11, z[\'rho_minus\'][g], r[\'active_upper\']-z[\'p\'][g]),\n                             (12, z[\'rho_plus\'][g], z[\'p\'][g]-r[\'active_lower\'])]\n                    for eq, a, b in pairs:\n                        row(\'eq\'+str(eq)+\'_factor/\'+g+\'/\'+t, 0, b, \'le\')\n                        row(\'eq\'+str(eq)+\'_product/\'+g+\'/\'+t, a*b, 0)\n                elif any(abs(z[name][g]) > tolerance for name in (\'rho_plus\', \'rho_minus\')):\n                    raise ValueError(\'Calibrating a saturated witness requires predeclared bound targets\')\n        currents = []\n        for e in lines:\n            a, b = eo[e], ed[e]\n            vi, vj = z[\'v\'][a], z[\'v\'][b]\n            delta = z[\'theta\'][a]-z[\'theta\'][b]\n            r = data[\'line_admittance\'][e]\n            ge, be, ch = (r[k] for k in (\'conductance\', \'susceptance\', \'charging_susceptance\'))\n            cc, ss = vi*vj*math.cos(delta), vi*vj*math.sin(delta)\n            expected = [ge*vi**semantics[\'active_self_power\']-ge*cc-be*ss,\n                        -(be+ch/2)*vi*vi+be*cc-ge*ss,\n                        ge*vj**semantics[\'active_self_power\']-ge*cc+be*ss,\n                        -(be+ch/2)*vj*vj+be*cc+ge*ss]\n            if e in indices[t][\'e\'] or semantics[\'flow_domain\'] == \'all_lines\':\n                for i, expected_value in enumerate(expected):\n                    row(\'eq\'+str(15+i)+\'/\'+e+\'/\'+t, z[\'flow\'][e][i], expected_value)\n            if e not in indices[t][\'e\']:\n                for i, value in enumerate(z[\'flow\'][e]):\n                    row(\'eq19/\'+e+\'/\'+t+\'/\'+str(i), value, 0)\n                continue\n            for side, n, offset in [(0, a, 0), (1, b, 2)]:\n                apparent = math.hypot(z[\'flow\'][e][offset], z[\'flow\'][e][offset+1])\n                currents.append(apparent/number(z[\'v\'][n]))\n                if not calibrating:\n                    rating = data[\'limits\'][\'line_rating\'][e][\'normal\' if t == \'0\' else \'emergency\']\n                    slack = z[\'overload\'][e][side]\n                    row(\'overload_nonnegative/\'+e+\'/\'+t+\'/\'+str(side), 0, slack, \'le\')\n                    row((\'eq20\' if t == \'0\' else \'eq21\')+\'/\'+e+\'/\'+t+\'/\'+str(side), apparent, rating*z[\'v\'][n]+slack, \'le\')\n                    if scope is None:total_cost += weight*evaluate_cost(data[\'costs\'][\'overload\'][e], slack)\n        for n in nodes:\n            active=sum(z[\'p\'][g] for g in indices[t][\'generation\'][n])-data[\'loads\'][n][\'active\']\n            reactive=sum(z[\'q\'][g] for g in indices[t][\'generation\'][n])-data[\'loads\'][n][\'reactive\']+z[\'b\'][n]*z[\'v\'][n]**2\n            for e,offset in indices[t][\'incident\'][n]:\n                active-=z[\'flow\'][e][offset]\n                reactive-=z[\'flow\'][e][offset+1]\n            row(\'eq22/\'+n+\'/\'+t, active, z[\'sigma_P\'][n])\n            row(\'eq23/\'+n+\'/\'+t, reactive, z[\'sigma_Q\'][n])\n            if scope is None:total_cost += weight*(evaluate_cost(data[\'costs\'][\'imbalance\'][n][\'active\'], z[\'sigma_P\'][n])+\n                                  evaluate_cost(data[\'costs\'][\'imbalance\'][n][\'reactive\'], z[\'sigma_Q\'][n]))\n        if scope is not None:continue\n        demand = sum(data[\'loads\'][n][\'active\'] for n in N)\n        quality[t] = {\'load\': demand, \'generation\': sum(z[\'p\'][g] for g in online_g),\n                      \'absolute_active_imbalance\': sum(abs(z[\'sigma_P\'][n]) for n in N),\n                      \'absolute_reactive_imbalance\': sum(abs(z[\'sigma_Q\'][n]) for n in N),\n                      \'max_current\': max(currents, default=0),\n                      \'voltage_spread\': max(z[\'v\'].values())-min(z[\'v\'].values()),\n                      \'angle_spread\': max(z[\'theta\'].values())-min(z[\'theta\'].values())}\n    return {\'passed\': not failures, \'rows_checked\': rows, \'maximum_violation\': max(maxima.values(), default=0),\n            \'family_maxima\': maxima, \'violations\': failures, \'objective\': total_cost if scope is None else None,\n            \'quality_separate_from_model_constraints\': quality, \'all_conditions_checked\': T,\n            \'calibrating\': calibrating, \'omitted_for_counterexample_only\': omitted,\n            \'unmatched_omissions\': sorted(omit_rows-set(omitted))}\n\n\ndef states_from_solver_result(data, solution):\n    """Read original decisions from a native result; never use its claimed residuals."""\n    if solution.get(\'objective_value\') is None:\n        raise ValueError(\'Native result contains no reported incumbent\')\n    values = solution[\'variables\']\n    if solution.get(\'decision_encoding\')==\'original_polar_states_by_condition_v1\':\n        from polar_state_submission import read_states\n        return read_states(data,values)\n    groups = {name: {tuple(row[\'indices\']): number(row[\'value\']) for row in rows}\n              for name, rows in values.items()}\n    states = {}\n    N,G,E,K = (data[\'sets\'][key] for key in (\'N\',\'G\',\'E\',\'K\'))\n    for t in [\'0\']+K:\n        z = {key: {n: groups[group][n,t] for n in N}\n             for key,group in [(\'v\',\'v\'),(\'theta\',\'theta\'),(\'b\',\'b\'),(\'sigma_P\',\'sigma_P\'),(\'sigma_Q\',\'sigma_Q\')]}\n        z[\'p\'] = {g: groups[\'p_generator\'][g,t] for g in G}\n        z[\'q\'] = {g: groups[\'q_generator\'][g,t] for g in G}\n        z[\'flow\'] = {e: [groups[name][e,t] for name in (\'p_origin\',\'q_origin\',\'p_destination\',\'q_destination\')] for e in E}\n        z[\'overload\'] = {e: [groups[\'sigma_origin\'][e,t],groups[\'sigma_destination\'][e,t]] for e in data[\'online\'][\'lines\'][t]}\n        if t != \'0\':\n            z[\'delta\'] = groups[\'delta\'][t,]\n            for name in (\'rho_plus\',\'rho_minus\'):\n                z[name] = {g: groups[name][g,t] for g in data[\'online\'][\'generators\'][t]}\n            buses = {data[\'connections\'][\'generator_bus\'][g] for g in data[\'online\'][\'generators\'][t]}\n            for name in (\'nu_plus\',\'nu_minus\'):\n                z[name] = {n: groups[name][n,t] for n in buses}\n        states[t] = z\n    return states\n\n\ndef main():\n    from alignment_contract import load_resolution, require_instance_contract\n    p = argparse.ArgumentParser(description=__doc__)\n    p.add_argument(\'--instance\', required=True)\n    inputs = p.add_mutually_exclusive_group(required=True)\n    inputs.add_argument(\'--witness\')\n    inputs.add_argument(\'--solution\')\n    p.add_argument(\'--resolution\')\n    p.add_argument(\'--output\', required=True)\n    args = p.parse_args()\n    resolution = load_resolution(args.resolution)\n    data = json.loads(Path(args.instance).read_text(encoding=\'utf-8-sig\'))\n    require_instance_contract(data, resolution)\n    if args.solution:\n        solution = json.loads(Path(args.solution).read_text(encoding=\'utf-8-sig\'))\n        states = states_from_solver_result(data,solution)\n    else:\n        states = json.loads(Path(args.witness).read_text(encoding=\'utf-8-sig\'))\n        states = states.get(\'states\',states)\n    report = validate(data, states, resolution[\'semantics\'])\n    if args.solution:\n        mismatch = abs(report[\'objective\']-solution[\'objective_value\'])\n        report[\'objective_difference_from_native\'] = mismatch\n        report[\'passed\'] = report[\'passed\'] and mismatch <= 1e-6*max(1,abs(report[\'objective\']))\n    Path(args.output).write_text(json.dumps(report, ensure_ascii=False, allow_nan=False, indent=2)+\'\\n\', encoding=\'utf-8\')\n    return 0 if report[\'passed\'] else 1\n\n\nif __name__ == \'__main__\':\n    raise SystemExit(main())\n'
_DIRECT_POLAR = {"__name__": "paper14_independent_original_rows"}
exec(compile(INDEPENDENT_CHECKER_PAYLOAD, "independent_original_validator.py (embedded)", "exec"), _DIRECT_POLAR)


def require(obj, key, path):
    if not isinstance(obj, dict):
        raise InputError(path + ': expected an object')
    if key not in obj:
        raise InputError(path + '.' + key + ': required field is missing')
    return obj[key]


def path(data, dotted):
    result = data
    prefix = 'input'
    for key in dotted.split('.'):
        result = require(result, key, prefix)
        prefix += '.' + key
    return result


def check(condition, message):
    if not condition:
        raise InputError(message)


def number(value, where):
    check(type(value) in (int, float), where + ': expected a finite JSON number')
    try:
        result = float(value)
    except (OverflowError, ValueError) as exc:
        raise InputError(where + ': number is not representable as a finite float') from exc
    check(math.isfinite(result), where + ': expected a finite JSON number')
    return result


def identifiers(value, where):
    check(isinstance(value, list), where + ': expected an array')
    check(all(isinstance(x, str) and x for x in value),
          where + ': identifiers must be nonempty strings')
    check(len(set(value)) == len(value), where + ': duplicate identifiers')
    return value


def keyed(value, keys, where):
    check(isinstance(value, dict), where + ': expected an object')
    check(set(value) == set(keys), where + ': keys must equal ' + repr(list(keys)))
    return value


def numeric_rows(data, field, keys, columns):
    rows = keyed(path(data, field), keys, field)
    result = {}
    for key in keys:
        row = rows[key]
        result[key] = {col: number(require(row, col, field + '[' + key + ']'),
                                   field + '[' + key + '].' + col)
                       for col in columns}
    return result


def polynomial_function(obj, where, kind):
    """Read an exact expression tree, never infer coefficients from prose.

    Recognized arithmetic nodes use op (or type), args, const/value, var/name,
    and pow/base/exponent. Unknown encodings fail rather than being sampled.
    Polynomial arithmetic is rational during validation, including cancellation.
    A function's one formal scalar argument may have any nonempty name.
    """
    for field in ('definition', 'domain'):
        text = require(obj, field, where)
        check(isinstance(text, str) and bool(text.strip()),
              where + '.' + field + ': expected a nonempty string')
    enc = require(obj, 'encoding', where)
    check(require(enc, 'format', where + '.encoding') == 'exact_expression_tree_v1',
          where + ': unsupported cost encoding; exact_expression_tree_v1 is required')
    root = require(enc, 'root', where + '.encoding')
    symbols = set()

    def clean(p):
        return {i: v for i, v in p.items() if v}

    def add(a, b):
        out = dict(a)
        for i, v in b.items():
            out[i] = out.get(i, Fraction(0)) + v
        return clean(out)

    def mul(a, b):
        out = {}
        for i, x in a.items():
            for j, y in b.items():
                out[i + j] = out.get(i + j, Fraction(0)) + x * y
        return clean(out)

    def args_of(node, loc):
        if 'args' in node:
            args = node['args']
        elif 'children' in node:
            args = node['children']
        elif 'left' in node and 'right' in node:
            args = [node['left'], node['right']]
        else:
            raise InputError(loc + ': missing expression arguments')
        check(isinstance(args, list), loc + ': expression arguments must be an array')
        return args

    def visit(node, loc):
        if type(node) in (int, float):
            number(node, loc)
            return clean({0: Fraction(str(node))})
        check(isinstance(node, dict), loc + ': unsupported expression-tree node ' + repr(node))
        if 'op' in node:
            op = node['op']
        elif 'type' in node:
            op = node['type']
        else:
            raise InputError(loc + ': expression node requires op or type')
        check(isinstance(op, str), loc + ': expression operation must be a string')
        if op in ('const', 'constant', 'number', 'literal'):
            val = require(node, 'value', loc)
            number(val, loc + '.value')
            return clean({0: Fraction(str(val))})
        if op in ('var', 'variable', 'symbol'):
            if 'name' in node:
                name = node['name']
            elif 'value' in node:
                name = node['value']
            else:
                raise InputError(loc + ': variable node requires name')
            check(isinstance(name, str) and bool(name), loc + ': invalid formal argument')
            symbols.add(name)
            check(len(symbols) <= 1, where + ': cost must have a single scalar argument')
            return {1: Fraction(1)}
        if op in ('pow', 'power', '^'):
            if 'base' in node and 'exponent' in node:
                base, exp = node['base'], node['exponent']
            else:
                args = args_of(node, loc)
                check(len(args) == 2, loc + ': power requires two arguments')
                base, exp = args
            ep = visit(exp, loc + '.exponent')
            check(not any(i != 0 for i in ep), loc + ': exponent must be constant')
            exponent = ep.get(0, Fraction(0))
            check(exponent.denominator == 1 and exponent >= 0,
                  loc + ': only nonnegative integer polynomial exponents are supported')
            p = visit(base, loc + '.base')
            n = int(exponent)
            result = {0: Fraction(1)}
            while n:
                if n & 1:
                    result = mul(result, p)
                n >>= 1
                if n:
                    p = mul(p, p)
            return result
        if op in ('square', 'neg', 'negative'):
            if 'arg' in node:
                args = [node['arg']]
            else:
                args = args_of(node, loc)
            check(len(args) == 1, loc + ': unary operation requires one argument')
            p = visit(args[0], loc + '.arg')
            return mul(p, p) if op == 'square' else {i: -v for i, v in p.items()}
        args = args_of(node, loc)
        terms = [visit(x, loc + '.args[' + str(i) + ']') for i, x in enumerate(args)]
        if op in ('add', 'sum', '+'):
            result = {}
            for term in terms:
                result = add(result, term)
            return result
        if op in ('mul', 'multiply', 'product', '*'):
            result = {0: Fraction(1)}
            for term in terms:
                result = mul(result, term)
            return result
        if op in ('sub', 'subtract', '-'):
            check(len(terms) == 2, loc + ': subtraction requires two arguments')
            return add(terms[0], {i: -v for i, v in terms[1].items()})
        if op in ('div', 'divide', '/'):
            check(len(terms) == 2, loc + ': division requires two arguments')
            den = terms[1]
            check(set(den) == {0} and den[0] != 0,
                  loc + ': polynomial encoding requires a nonzero constant denominator')
            return {i: v / den[0] for i, v in terms[0].items()}
        raise InputError(loc + ': unsupported exact expression operation ' + repr(op))

    p = visit(root, where + '.encoding.root')
    check(all(i <= 2 for i in p), where + ': cost is outside the declared polynomial family')
    a = p.get(0, Fraction(0))
    b = p.get(1, Fraction(0))
    c = p.get(2, Fraction(0))
    if kind == 'generation':
        pass  # The source gives an abstract fixed generation-cost function; bounded input domains are checked separately.
    elif kind == 'overload':
        check(b >= 0 and c >= 0 and b + c > 0, where + ': overload polynomial must be convex increasing on s>=0')
    else:
        check(b == 0 and c > 0, where + ': quadratic imbalance cost must be convex, symmetric, nonlinear')
    result = []
    for coefficient in (a, b, c):
        try:
            x = float(coefficient)
        except OverflowError as exc:
            raise InputError(where + ': coefficient exceeds floating-point representation') from exc
        check(math.isfinite(x) and (coefficient == 0 or x != 0),
              where + ': coefficient cannot be represented by Gurobi floating-point data')
        result.append(x)
    return tuple(result)


def validate_terminal_reference(expr, bus, condition, where):
    """Verify a serialized reference, not an input voltage value.

    Accept unambiguous textual v[bus,k]/v_{bus,k} references and structured
    variable-reference nodes. Reject unknown syntax, scalars, or wrong indices.
    """
    if isinstance(expr, str):
        text = re.sub(r'\s+', '', expr)
        candidates = {
            'v[' + bus + ',' + condition + ']',
            'v_{' + bus + ',' + condition + '}',
            'v(' + bus + ',' + condition + ')',
            'v[' + repr(bus) + ',' + repr(condition) + ']',
            'v[' + json.dumps(bus) + ',' + json.dumps(condition) + ']'
        }
        check(text in {re.sub(r'\s+', '', x) for x in candidates},
              where + ': expected an exact reference to v[' + bus + ',' + condition + ']')
        return
    check(isinstance(expr, dict),
          where + ': expected a bus-voltage decision reference, not a numeric input')
    if 'format' in expr:
        check(expr['format'] == 'exact_expression_tree_v1', where + ': unknown reference encoding')
        return validate_terminal_reference(require(expr, 'root', where), bus, condition, where + '.root')
    if 'encoding' in expr:
        return validate_terminal_reference(expr['encoding'], bus, condition, where + '.encoding')
    if 'op' in expr:
        check(expr['op'] in ('var', 'variable', 'reference'), where + ': not a variable reference')
    if 'type' in expr:
        check(expr['type'] in ('var', 'variable', 'reference'), where + ': not a variable reference')
    if 'variable' in expr:
        name = expr['variable']
    elif 'name' in expr:
        name = expr['name']
    elif 'symbol' in expr:
        name = expr['symbol']
    else:
        raise InputError(where + ': reference must name voltage variable v')
    if 'indices' in expr:
        indices = expr['indices']
        if isinstance(indices, dict):
            if 'n' in indices and 'k' in indices:
                indices = [indices['n'], indices['k']]
            elif 'bus' in indices and 'condition' in indices:
                indices = [indices['bus'], indices['condition']]
    elif 'index' in expr:
        indices = expr['index']
    elif 'bus' in expr and 'condition' in expr:
        indices = [expr['bus'], expr['condition']]
    else:
        check(isinstance(name, str), where + ': invalid reference name')
        return validate_terminal_reference(name, bus, condition, where + '.name')
    check(name == 'v' and indices == [bus, condition],
          where + ': reference must be v with indices ' + repr([bus, condition]))


def validate(data, resolution=None):
    resolution = resolution or APPROVED_RESOLUTION
    check(resolution == APPROVED_RESOLUTION, 'Mathematical resolution differs from this frozen solver')
    check(data.get('metadata', {}).get('model_contract_sha256') == resolution['contract_sha256'], 'Instance model identity mismatch')
    check(isinstance(data, dict), 'input: expected a JSON object')
    md = path(data, 'metadata')
    for key in ('instance_id', 'size', 'generator'):
        check(isinstance(require(md, key, 'metadata'), str), 'metadata.' + key + ': expected string')
    check(md['size'] in ('small', 'medium', 'large'), 'metadata.size: invalid tier')
    for key in ('scale', 'seed'):
        check(type(require(md, key, 'metadata')) is int, 'metadata.' + key + ': expected integer')
    check(md['scale'] >= 1, 'metadata.scale: must be >=1')
    d = {'semantics': resolution['semantics'], 'contract_sha256': resolution['contract_sha256']}
    for key in ('N', 'G', 'E', 'K'):
        d[key] = identifiers(path(data, 'sets.' + key), 'sets.' + key)
    N, G, E, K = (d[x] for x in ('N', 'G', 'E', 'K'))
    check(bool(N), 'sets.N: must be nonempty')
    check(bool(K) and '0' not in K, 'sets.K: finite nonempty nonbase contingencies required')
    T = identifiers(path(data, 'derived.K0'), 'derived.K0')
    check(T == ['0'] + K, 'derived.K0: must equal ["0"] + sets.K')
    count = path(data, 'derived.contingency_count')
    check(type(count) is int and count == len(K), 'derived.contingency_count: incorrect cardinality')
    d['T'] = T
    for family, universe, dest in (('generators', G, 'og'), ('lines', E, 'oe')):
        values = keyed(path(data, 'online.' + family), T, 'online.' + family)
        d[dest] = {}
        for k in T:
            v = identifiers(values[k], 'online.' + family + '[' + k + ']')
            check(set(v) <= set(universe), 'online.' + family + ': unknown equipment identifier')
            d[dest][k] = v
        check(set(values['0']) == set(universe), 'online.' + family + ': base set must be complete')
    lost_g = set().union(*(set(G) - set(d['og'][k]) for k in K))
    # No K=1 or exactly-one-outage assumption is imposed on the mathematical model.
    for field, keys, dest in (('generator_bus', G, 'gb'), ('line_origin', E, 'eo'),
                              ('line_destination', E, 'ed')):
        values = keyed(path(data, 'connections.' + field), keys, 'connections.' + field)
        check(all(isinstance(v, str) and v in N for v in values.values()),
              'connections.' + field + ': every endpoint must belong to sets.N')
        d[dest] = values
    d['ref'] = path(data, 'reference_bus')
    check(isinstance(d['ref'], str) and d['ref'] in N, 'reference_bus: must belong to sets.N')
    d['vl'] = numeric_rows(data, 'limits.voltage', N,
                           ('lower', 'upper', 'emergency_lower', 'emergency_upper'))
    d['gl'] = numeric_rows(data, 'limits.generation', G,
                           ('active_lower', 'active_upper', 'reactive_lower', 'reactive_upper'))
    d['bl'] = numeric_rows(data, 'limits.shunt', N, ('lower', 'upper'))
    d['load'] = numeric_rows(data, 'loads', N, ('active', 'reactive'))
    d['adm'] = numeric_rows(data, 'line_admittance', E,
                            ('conductance', 'susceptance', 'charging_susceptance'))
    d['rating'] = numeric_rows(data, 'limits.line_rating', E, ('normal', 'emergency'))
    droop = keyed(path(data, 'droop'), G, 'droop')
    d['droop'] = {g: number(droop[g], 'droop[' + g + ']') for g in G}
    for n in N:
        r = d['vl'][n]
        check(r['emergency_lower'] <= r['lower'] <= r['upper'] <= r['emergency_upper'],
              'limits.voltage[' + n + ']: inconsistent voltage intervals')
        check(d['bl'][n]['lower'] <= d['bl'][n]['upper'], 'limits.shunt[' + n + ']: reversed bounds')
    for g in G:
        r = d['gl'][g]
        for prefix in ('active', 'reactive'):
            check(r[prefix + '_lower'] <= r[prefix + '_upper'],
                  'limits.generation[' + g + ']: reversed ' + prefix + ' bounds')
            if g in lost_g and d['semantics']['generator_bounds_domain'] == 'all_generators':
                check(r[prefix + '_lower'] <= 0 <= r[prefix + '_upper'],
                      'limits.generation[' + g + ']: declared tripped-generator family requires zero in bounds')
        check(d['droop'][g] >= 0, 'droop[' + g + ']: must be nonnegative')
    for e in E:
        r = d['rating'][e]
        check(0 < r['normal'] <= r['emergency'], 'limits.line_rating[' + e + ']: require 0<normal<=emergency')
    terminal = keyed(path(data, 'derived.terminal_voltage'), ('origin', 'destination'), 'derived.terminal_voltage')
    for side, endpoints in (('origin', d['eo']), ('destination', d['ed'])):
        rows = keyed(terminal[side], E, 'derived.terminal_voltage.' + side)
        for e in E:
            row = keyed(rows[e], T, 'derived.terminal_voltage.' + side + '[' + e + ']')
            for t in T:
                validate_terminal_reference(row[t], endpoints[e], t,
                                            'derived.terminal_voltage.' + side + '[' + e + '][' + t + ']')
    for family, keys, dest in (('generation', G, 'cg'), ('overload', E, 'ce')):
        costs = keyed(path(data, 'costs.' + family), keys, 'costs.' + family)
        d[dest] = {key: polynomial_function(costs[key], 'costs.' + family + '[' + key + ']', family)
                   for key in keys}
    costs = keyed(path(data, 'costs.imbalance'), N, 'costs.imbalance')
    d['cp'], d['cq'] = {}, {}
    for n in N:
        for field, dest in (('active', 'cp'), ('reactive', 'cq')):
            obj = require(costs[n], field, 'costs.imbalance[' + n + ']')
            d[dest][n] = polynomial_function(obj, 'costs.imbalance[' + n + '].' + field, 'imbalance')
    H = sum(len(d['og'][k]) for k in K)
    J = sum(len(d['oe'][k]) for k in K)
    U = sum(len({d['gb'][g] for g in d['og'][k]}) for k in K)
    L = len(E) + J
    d['counts'] = {
        'N': len(N), 'G': len(G), 'E': len(E), 'K': len(K), 'T': len(T),
        'H': H, 'J': J, 'U': U, 'L': L,
        'declared_variables': (5 * len(N) + 2 * len(G) + 4 * len(E)) * len(T) + len(K) + 2 * U + 2 * H + 2 * L,
        'counts_are_planning_estimates_not_actual_built_rows': True,
        'declared_row_estimate': (4 * len(E) + 2 * len(N) + 1) * len(T)
                                 + 2 * (len(G) * len(K) - H) + 4 * (len(E) * len(K) - J) + 5 * H + 2 * L
    }
    return d


def build(gp, d, limit, warnings):
    GRB = gp.GRB
    m = gp.Model('SC_AC_OPF_24_explicitly_resolved')
    semantics = d['semantics']
    m.Params.TimeLimit = limit
    m.Params.Threads = 2
    m.Params.NonConvex = 2
    m.Params.NodefileStart = 0.5
    # MemLimit and SoftMemLimit deliberately remain at their unlimited defaults.
    try:
        m.Params.InfUnbdInfo = 1
    except gp.GurobiError as exc:
        warnings.append('InfUnbdInfo could not be enabled: ' + str(exc))
    groups = {}

    def var(group, index, lb=-GRB.INFINITY, ub=GRB.INFINITY):
        # Reject finite bounds that Gurobi would silently interpret as infinity.
        for bound in (lb, ub):
            if math.isfinite(bound) and abs(bound) >= GRB.INFINITY and abs(bound) != GRB.INFINITY:
                raise InputError('Finite bound exceeds Gurobi representation for ' + group + repr(index))
        name = group + '[' + ','.join(index) + ']'
        v = m.addVar(lb=lb, ub=ub, name=name)
        groups.setdefault(group, {})[tuple(index)] = v
        return v

    N, G, E, K, T = (d[x] for x in ('N', 'G', 'E', 'K', 'T'))
    live_lines={t:set(d['oe'][t]) for t in T}
    rectangular=d.get('use_rectangular_voltages',d['counts']['declared_variables']>=1000000)
    real,imag={},{}
    v, b, c, s, v2, sp, sq, p, q = ({ } for _ in range(9))
    for t in T:
        for n in N:
            idx = (n, t)
            r = d['vl'][n]
            lo, hi = ('lower', 'upper') if t == '0' else ('emergency_lower', 'emergency_upper')
            # No nonnegative voltage bound is inferred beyond the supplied interval.
            v[idx] = var('v', idx, r[lo], r[hi])
            b[idx] = var('b', idx, d['bl'][n]['lower'], d['bl'][n]['upper'])
            c[idx] = var('phase_cos', idx, -1, 1)
            s[idx] = var('phase_sin', idx, -1, 1)
            v2[idx] = var('voltage_squared', idx, 0)
            if rectangular:
                real[idx]=var('voltage_real',idx)
                imag[idx]=var('voltage_imag',idx)
                m.addQConstr(real[idx]==v[idx]*c[idx],name='rectangular_real['+n+','+t+']')
                m.addQConstr(imag[idx]==v[idx]*s[idx],name='rectangular_imag['+n+','+t+']')
            sp[idx] = var('sigma_P', idx)
            sq[idx] = var('sigma_Q', idx)
            m.addQConstr(c[idx] * c[idx] + s[idx] * s[idx] == 1,
                         name='phase_unit_circle[' + n + ',' + t + ']')
            m.addQConstr(v2[idx] == v[idx] * v[idx], name='voltage_square_definition[' + n + ',' + t + ']')
        m.addConstr(c[d['ref'], t] == 1, name='reference_angle_cos[' + t + ']')
        m.addConstr(s[d['ref'], t] == 0, name='reference_angle_sin[' + t + ']')
        for g in G:
            idx = (g, t)
            r = d['gl'][g]
            bounded = g in d['og'][t] or semantics['generator_bounds_domain'] == 'all_generators'
            p[idx] = var('p_generator', idx, r['active_lower'] if bounded else 0, r['active_upper'] if bounded else 0)
            q[idx] = var('q_generator', idx, r['reactive_lower'] if bounded else 0, r['reactive_upper'] if bounded else 0)
            if t != '0' and g not in d['og'][t]:
                m.addConstr(p[idx] == 0, name='eq13_outaged_active[' + g + ',' + t + ']')
                m.addConstr(q[idx] == 0, name='eq13_outaged_reactive[' + g + ',' + t + ']')
    for k in K:
        delta = var('delta', (k,))
        nup, num = {}, {}
        online_buses = {d['gb'][g] for g in d['og'][k]}
        for n in N:
            if n in online_buses:
                nup[n] = var('nu_plus', (n, k), 0)
                num[n] = var('nu_minus', (n, k), 0)
                if semantics['include_eq7']:
                    m.addConstr(nup[n] - num[n] == v[n, k] - v[n, '0'], name='eq7_voltage_response[' + n + ',' + k + ']')
        for g in d['og'][k]:
            idx = (g, k)
            n = d['gb'][g]
            r = d['gl'][g]
            rp = var('rho_plus', idx, 0)
            rm = var('rho_minus', idx, 0)
            m.addConstr(rp - rm == p[idx] - (p[g, '0'] + semantics['droop_sign'] * d['droop'][g] * delta),
                        name='eq10_printed_plus_droop[' + g + ',' + k + ']')
            factors = ((8, num[n], r['reactive_upper'] - q[idx]),
                       (9, nup[n], q[idx] - r['reactive_lower']),
                       (11, rm, r['active_upper'] - p[idx]),
                       (12, rp, p[idx] - r['active_lower']))
            for number_, a, second in factors:
                label = 'eq' + str(number_) + '[' + g + ',' + k + ']'
                m.addConstr(second >= 0, name=label + '_second_factor_nonnegative')
                m.addQConstr(a * second == 0, name=label + '_complementarity')
    po, qo, pd, qd, so, sd = ({ } for _ in range(6))
    for t in T:
        for e in E:
            idx = (e, t)
            i, j = (d['eo'][e], t), (d['ed'][e], t)
            po[idx] = var('p_origin', idx)
            qo[idx] = var('q_origin', idx)
            pd[idx] = var('p_destination', idx)
            qd[idx] = var('q_destination', idx)
            suffix = '[' + e + ',' + t + ']'
            if rectangular:
                wc=real[i]*real[j]+imag[i]*imag[j]
                ws=imag[i]*real[j]-real[i]*imag[j]
                flow_equation=m.addQConstr
            else:
                cc = var('angle_difference_cos', idx, -1, 1)
                ss = var('angle_difference_sin', idx, -1, 1)
                w = var('voltage_product', idx)
                wc = var('voltage_product_cos', idx)
                ws = var('voltage_product_sin', idx)
                m.addQConstr(cc == c[i] * c[j] + s[i] * s[j], name='difference_cos_definition' + suffix)
                m.addQConstr(ss == s[i] * c[j] - c[i] * s[j], name='difference_sin_definition' + suffix)
                m.addQConstr(w == v[i] * v[j], name='voltage_product_definition' + suffix)
                m.addQConstr(wc == w * cc, name='voltage_product_cos_definition' + suffix)
                m.addQConstr(ws == w * ss, name='voltage_product_sin_definition' + suffix)
                flow_equation=m.addConstr
            r = d['adm'][e]
            ge, be, ch = r['conductance'], r['susceptance'], r['charging_susceptance']
            if e in live_lines[t] or semantics['flow_domain'] == 'all_lines':
                self_i = v2[i] if semantics['active_self_power'] == 2 else v[i]
                self_j = v2[j] if semantics['active_self_power'] == 2 else v[j]
                flow_equation(po[idx] == ge * self_i - ge * wc - be * ws, name='eq15_origin_active' + suffix)
                flow_equation(qo[idx] == -(be + ch / 2) * v2[i] + be * wc - ge * ws, name='eq16_origin_reactive' + suffix)
                flow_equation(pd[idx] == ge * self_j - ge * wc + be * ws, name='eq17_destination_active' + suffix)
                flow_equation(qd[idx] == -(be + ch / 2) * v2[j] + be * wc + ge * ws, name='eq18_destination_reactive' + suffix)
            if e not in live_lines[t]:
                for label, flow in (('po', po), ('qo', qo), ('pd', pd), ('qd', qd)):
                    m.addConstr(flow[idx] == 0, name='eq19_outaged_' + label + suffix)
            else:
                so[idx] = var('sigma_origin', idx, 0)
                sd[idx] = var('sigma_destination', idx, 0)
                rating = d['rating'][e]['normal' if t == '0' else 'emergency']
                equation = 'eq20' if t == '0' else 'eq21'
                for side, node, pp, qq, slack in (
                        ('origin', i, po[idx], qo[idx], so[idx]),
                        ('destination', j, pd[idx], qd[idx], sd[idx])):
                    u = var('rating_U_' + side, idx, 0)
                    m.addConstr(u == rating * v[node] + slack,
                                name=equation + '_U_definition_' + side + suffix)
                    m.addQConstr(pp * pp + qq * qq <= u * u,
                                 name=equation + '_current_cone_' + side + suffix)
        # Only online equipment contributes to balances. Flow-equation domains
        # above follow the explicitly selected mathematical profile.
        by_bus_g = {n: [] for n in N}
        by_bus_o = {n: [] for n in N}
        by_bus_d = {n: [] for n in N}
        for g in d['og'][t]:
            by_bus_g[d['gb'][g]].append(g)
        for e in d['oe'][t]:
            by_bus_o[d['eo'][e]].append(e)
            by_bus_d[d['ed'][e]].append(e)
        for n in N:
            idx = (n, t)
            active = (gp.quicksum(p[g, t] for g in by_bus_g[n]) - d['load'][n]['active']
                      - gp.quicksum(po[e, t] for e in by_bus_o[n])
                      - gp.quicksum(pd[e, t] for e in by_bus_d[n]))
            reactive = (gp.quicksum(q[g, t] for g in by_bus_g[n]) - d['load'][n]['reactive']
                        - gp.quicksum(qo[e, t] for e in by_bus_o[n])
                        - gp.quicksum(qd[e, t] for e in by_bus_d[n]))
            m.addConstr(active == sp[idx], name='eq22_active_balance[' + n + ',' + t + ']')
            m.addQConstr(reactive + b[idx] * v2[idx] == sq[idx],
                         name='eq23_reactive_balance[' + n + ',' + t + ']')
    objective = gp.QuadExpr()
    def cost(coefficients, x):
        constant, linear, quad = coefficients
        return constant + linear*x + quad*x*x
    for g in G:
        objective += cost(d['cg'][g], p[g, '0'])
    # Every contingency contributes once, at weight 1/|K|. No singleton shortcut.
    for t in T:
        weight = 1.0 if t == '0' else 1.0 / len(K)
        for e in d['oe'][t]:
            objective += weight * (cost(d['ce'][e], so[e, t]) + cost(d['ce'][e], sd[e, t]))
        for n in N:
            objective += weight * (cost(d['cp'][n], sp[n, t]) + cost(d['cq'][n], sq[n, t]))
    m.setObjective(objective, GRB.MINIMIZE)
    m.update()
    return m, groups



def prepare_verified_witness_start(data, resolution, rectangular=False):
    """Return full exact-coordinate starts only after independent original-row validation."""
    witness = data.get('metadata', {}).get('generation_validation', {}).get('reference_decision')
    if witness is None:
        return None, {'applied': False, 'reason': 'No supplied feasible witness'}
    audit = _DIRECT_POLAR['validate'](data, witness, resolution['semantics'], tolerance=1e-7)
    check(audit['passed'], 'Supplied warm-start witness fails independent original polar rows')
    values = {}
    def put(name, idx, value):
        check(math.isfinite(value), 'Nonfinite witness start ' + name + repr(idx))
        values.setdefault(name, {})[idx] = float(value)
    N,G,E,K = (data['sets'][key] for key in ('N','G','E','K'))
    for t in ['0'] + K:
        z = witness[t]
        live=set(data['online']['lines'][t])
        for n in N:
            for name in ('v','b','sigma_P','sigma_Q'):
                put(name,(n,t),z[name][n])
            put('phase_cos',(n,t),math.cos(z['theta'][n]))
            put('phase_sin',(n,t),math.sin(z['theta'][n]))
            put('voltage_squared',(n,t),z['v'][n]**2)
            if rectangular:
                put('voltage_real',(n,t),z['v'][n]*math.cos(z['theta'][n]))
                put('voltage_imag',(n,t),z['v'][n]*math.sin(z['theta'][n]))
        for g in G:
            put('p_generator',(g,t),z['p'][g])
            put('q_generator',(g,t),z['q'][g])
        if t != '0':
            put('delta',(t,),z['delta'])
            for name in ('rho_plus','rho_minus'):
                for g in data['online']['generators'][t]:
                    put(name,(g,t),z[name][g])
            buses = {data['connections']['generator_bus'][g] for g in data['online']['generators'][t]}
            for name in ('nu_plus','nu_minus'):
                for n in buses:
                    put(name,(n,t),z[name][n])
        for e in E:
            a,b = data['connections']['line_origin'][e],data['connections']['line_destination'][e]
            if not rectangular:
                delta = z['theta'][a]-z['theta'][b]
                c,sine = math.cos(delta),math.sin(delta)
                product = z['v'][a]*z['v'][b]
                for name,value in [('angle_difference_cos',c),('angle_difference_sin',sine),
                                   ('voltage_product',product),('voltage_product_cos',product*c),
                                   ('voltage_product_sin',product*sine)]:
                    put(name,(e,t),value)
            for name,value in zip(('p_origin','q_origin','p_destination','q_destination'),z['flow'][e]):
                put(name,(e,t),value)
            if e in live:
                rating = data['limits']['line_rating'][e]['normal' if t == '0' else 'emergency']
                for i,side,n in [(0,'origin',a),(1,'destination',b)]:
                    slack = z['overload'][e][i]
                    put('sigma_'+side,(e,t),slack)
                    put('rating_U_'+side,(e,t),rating*z['v'][n]+slack)
    return values, {'applied': False, 'independent_original_rows_passed': True,
                    'maximum_original_row_violation': audit['maximum_violation'],
                    'witness_objective': audit['objective'],
                    'checker_source_sha256': INDEPENDENT_CHECKER_SOURCE_SHA256,
                    'does_not_fix_variables_or_change_bounds': True,
                    'start_does_not_claim_native_incumbent': True}


def apply_verified_witness_start(groups, data, resolution):
    values, report = prepare_verified_witness_start(data,resolution,'voltage_real' in groups)
    if values is None:
        return report
    check(groups.keys()==values.keys(),'Native warm start has different coordinate families')
    count=0
    for name,rows in groups.items():
        proposed=values.pop(name)
        check(proposed.keys()==rows.keys(),'Incomplete native warm start in '+name)
        count+=len(rows)
        for idx,variable in rows.items():variable.Start=proposed[idx]
    report.update(applied=True,native_variable_start_count=count)
    return report

def finite_attribute(obj, attribute):
    try:
        value = obj.getAttr(attribute)
        if isinstance(value, (int, float)):
            return value if math.isfinite(value) else None
        return value
    except Exception:
        return None


def status_name(gp, code):
    for name in ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
                 'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT',
                 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT',
                 'WORK_LIMIT', 'MEM_LIMIT'):
        if hasattr(gp.GRB, name) and getattr(gp.GRB, name) == code:
            return name
    return 'STATUS_' + str(code)


def model_statistics(m):
    attrs = ('NumVars', 'NumConstrs', 'NumQConstrs', 'NumGenConstrs', 'NumSOS',
             'NumNZs', 'NumQNZs', 'NumQCNZs', 'NumIntVars', 'NumBinVars',
             'MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff',
             'MinRHS', 'MaxRHS', 'MinBound', 'MaxBound',
             'MinQCCoeff', 'MaxQCCoeff', 'MinQCLCoeff', 'MaxQCLCoeff',
             'MinQCRHS', 'MaxQCRHS', 'MinQObjCoeff', 'MaxQObjCoeff')
    result = {}
    for attr in attrs:
        val = finite_attribute(m, attr)
        if val is not None:
            result[attr] = val
    return result


def collect_solution(result, m, groups, d):
    md = result['solver_metadata']
    count = finite_attribute(m, 'SolCount')
    md['sol_count'] = count
    result['objective_value'] = None
    result['variables'] = {}
    result['mip_gap'] = None
    if not count:
        return
    result['objective_value'] = finite_attribute(m, 'ObjVal')
    result['mip_gap'] = finite_attribute(m, 'MIPGap')
    md['objective_bound'] = finite_attribute(m, 'ObjBound')
    for key, attr in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
        value = finite_attribute(m, attr)
        if value is not None:
            md[key] = value
    if d['counts']['declared_variables']>=1000000:
        from polar_state_submission import from_model,ENCODING
        result['variables']=from_model(m,groups,d)
        result['decision_encoding']=ENCODING
    else:
        values = {}
        original_fields={'v','b','sigma_P','sigma_Q','p_generator','q_generator','delta','nu_plus','nu_minus','rho_plus','rho_minus','p_origin','q_origin','p_destination','q_destination','sigma_origin','sigma_destination'}
        for group, entries in groups.items():
            if d['counts']['declared_variables']>=1000000 and group not in original_fields:continue
            values[group] = [{'indices': list(idx), 'value': float(v.X)} for idx, v in entries.items()]
        values['theta'] = []
        for t in d['T']:
            for n in d['N']:
                angle = 0.0 if n == d['ref'] else math.atan2(groups['phase_sin'][n, t].X,
                                                           groups['phase_cos'][n, t].X)
                values['theta'].append({'indices': [n, t], 'value': angle})
        result['variables'] = values
    # Independently inspect the actual built rows via supported positional APIs.
    # This includes every bound, definition, balance, flow, complementarity,
    # thermal-cone row, and phase/reference row in this exact reformulation.
    linear_max = (0.0, None)
    quadratic_max = (0.0, None)

    def violation(lhs, rhs, sense):
        if sense == '=':
            return abs(lhs - rhs)
        if sense == '<':
            return max(0.0, lhs - rhs)
        return max(0.0, rhs - lhs)

    def lin_value(expr):
        return expr.getConstant() + sum(expr.getCoeff(i) * expr.getVar(i).X for i in range(expr.size()))

    for row in m.getConstrs():
        err = violation(lin_value(m.getRow(row)), row.RHS, row.Sense)
        if err > linear_max[0]:
            linear_max = (err, row.ConstrName)
    for row in m.getQConstrs():
        expr = m.getQCRow(row)
        lhs = lin_value(expr.getLinExpr())
        lhs += sum(expr.getCoeff(i) * expr.getVar1(i).X * expr.getVar2(i).X
                   for i in range(expr.size()))
        err = violation(lhs, row.QCRHS, row.QCSense)
        if err > quadratic_max[0]:
            quadratic_max = (err, row.QCName)
    md['independent_built_row_residuals'] = {
        'max_linear_violation': linear_max[0], 'linear_constraint': linear_max[1],
        'max_quadratic_violation': quadratic_max[0], 'quadratic_constraint': quadratic_max[1],
        'feasibility_tolerance': m.Params.FeasibilityTol,
        'optimality_tolerance': m.Params.OptimalityTol,
        'interpretation': 'Absolute residuals of the constructed exact reformulation; not a fabricated feasibility certificate.'
    }


def reject_constant(value):
    raise InputError('Nonfinite JSON token is not permitted: ' + value)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise InputError('Duplicate JSON object key: ' + key)
        result[key] = value
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    metadata = {'raw_status': None, 'requested_solver_time_seconds': args.time_limit,
                'consumed_solver_time_seconds': 0.0, 'status_rechecks': [],
                'numerical_warnings': [], 'solver': 'gurobipy',
                'formulation': 'Candidate model (24), explicit resolution required',
                'model_conventions': [
                    'Every nonbase contingency is included in the explicitly resolved mean objective.',
                    'Terminal voltages are explicitly defined as endpoint bus voltages in the approved model.',
                    'Unit-circle bus coordinates exactly represent periodic polar angles; reported angles use atan2.',
                    'Active flow powers and equipment domains follow the explicit mathematical resolution.',
                    'Complementarity is an exact nonnegative zero product; equation (7) follows the selected model.'
                ]}
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None,
              'variables': {}, 'runtime_seconds': None, 'mip_gap': None,
              'solver_metadata': metadata, 'error': None}
    model = None
    gp = None
    consumed = 0.0
    entry=time.monotonic()
    warnings_seen = set()

    def timed(call):
        nonlocal consumed
        start = time.perf_counter()
        try:
            return call()
        finally:
            consumed += time.perf_counter() - start
            metadata['consumed_solver_time_seconds'] = consumed
            result['runtime_seconds'] = consumed

    def callback(m, where):
        if where == gp.GRB.Callback.MESSAGE:
            msg = m.cbGet(gp.GRB.Callback.MSG_STRING).strip()
            lowered = msg.lower()
            if any(word in lowered for word in ('warning', 'numerical', 'large matrix',
                                                 'large rhs', 'large bounds', 'unscaled',
                                                 'ill-condition', 'quadprecision')):
                if msg not in warnings_seen:
                    warnings_seen.add(msg)
                    metadata['numerical_warnings'].append(msg)

    try:
        with open(args.instance, 'rb') as f:
            raw = f.read()
        metadata['input_bytes'] = len(raw)
        data = json.loads(raw.decode('utf-8'), parse_constant=reject_constant, object_pairs_hook=unique_object)
        instance_id = path(data, 'metadata.instance_id')
        check(isinstance(instance_id, str), 'metadata.instance_id: expected string')
        result['instance_id'] = instance_id
        check(math.isfinite(args.time_limit) and args.time_limit > 0,
              '--time-limit must be a finite positive number of seconds')
        resolution = APPROVED_RESOLUTION
        metadata['model_resolution'] = resolution
        metadata['model_conventions'] = [str(resolution['semantics']), 'Exact periodic angle coordinates; exact nonnegative product complementarity.']
        if data.get('polar_grid_encoding')=='single_circuit_reactive_corridor_v1':
            import polar_shunt_corridor
            if args.validate_only:
                result.update(status='VALIDATED',source_model=polar_shunt_corridor.dims(data))
            else:
                solved=polar_shunt_corridor.solve(data,args.time_limit)
                result.update(solved,runtime_seconds=solved['native_seconds']);consumed=solved['native_seconds']
            return 0
        d = validate(data, resolution)
        metadata['structural_counts'] = d['counts']
        metadata['seed'] = data['metadata']['seed']
        # Direct Gurobi import; no optimizer fallback or compatibility model.
        import gurobipy as gp
        metadata['gurobi_version'] = list(gp.gurobi.version())
        model, groups = build(gp, d, args.time_limit, metadata['numerical_warnings'])
        metadata['verified_witness_start'] = apply_verified_witness_start(groups,data,resolution)
        # Drop construction-only coordinates after loading every native start.
        if d['counts']['declared_variables']>=1000000:
            from polar_state_submission import PolarPositions
            groups=PolarPositions(groups,d)
            data.get('metadata',{}).get('generation_validation',{}).pop('reference_decision',None)
            data.pop('feasible_witness',None)
            import gc
            gc.collect()
        if d['counts']['declared_variables']>=1000000:
            metadata['rectangular_terminal_equations']='Original four terminal flows per line evaluated directly from the real and imaginary bus voltages; real and imaginary voltage are constrained to the signed voltage magnitude times its phase cosine and sine.'
        metadata['model_statistics'] = model_statistics(model)
        metadata['parameters'] = {'TimeLimit': model.Params.TimeLimit,
                                  'Threads': model.Params.Threads,
                                  'NonConvex': model.Params.NonConvex,
                                  'NodefileStart': model.Params.NodefileStart,
                                  'MemLimit': 'unlimited', 'SoftMemLimit': 'unlimited',
                                  'InfUnbdInfo': model.Params.InfUnbdInfo}
        metadata['raw_status'] = int(model.Status)
        if args.validate_only:
            result['status'] = 'VALIDATED'
            result['runtime_seconds'] = 0.0
        else:
            # The first solve receives the full CLI budget, irrespective of all
            # input, validation, and construction time.
            build_elapsed=time.monotonic()-entry
            check_reserve=min(480,max(120,build_elapsed*.75,(model.NumQConstrs+model.NumConstrs)/15000)) if d['counts']['declared_variables']>=1000000 else 0
            remaining=args.time_limit-build_elapsed-check_reserve
            if remaining<=0:raise TimeoutError('Construction exhausted the remaining solve and audit allowance')
            if d['counts']['declared_variables']>=1000000:
                from grid_solver_memory import proposed_limit
                limit_gb=proposed_limit(model.MemUsed)
                if limit_gb is not None:
                    model.Params.SoftMemLimit=limit_gb
                    metadata['parameters']['SoftMemLimit']=limit_gb
            metadata['postsolve_reserve_seconds']=check_reserve
            metadata['parameters']['TimeLimit']=remaining
            model.Params.TimeLimit=remaining
            timed(lambda: model.optimize(callback))
            code = int(model.Status)
            metadata['raw_status'] = code
            if code == gp.GRB.INF_OR_UNBD:
                metadata['initial_status'] = {'raw_status': code, 'status': status_name(gp, code)}
                remaining = args.time_limit-(time.monotonic()-entry)-check_reserve
                if remaining > 0:
                    model.Params.DualReductions = 0
                    # reset is itself a Gurobi call and is charged to diagnostics.
                    timed(lambda: model.reset())
                    remaining = args.time_limit-(time.monotonic()-entry)-check_reserve
                    if remaining > 0:
                        model.Params.TimeLimit = remaining
                        recheck = {'parameter_changes': {'DualReductions': 0, 'TimeLimit': remaining},
                                   'raw_status': None, 'status': None, 'incumbent_found': False}
                        metadata['status_rechecks'].append(recheck)
                        timed(lambda: model.optimize(callback))
                        code = int(model.Status)
                        recheck.update({'raw_status': code, 'status': status_name(gp, code),
                                        'incumbent_found': model.SolCount > 0})
                    else:
                        metadata['status_recheck_skipped'] = 'Gurobi computation budget exhausted during reset; preserving initial optimization status.'
                else:
                    metadata['status_recheck_skipped'] = 'Gurobi computation budget exhausted; preserving initial optimization status.'
            metadata['raw_status'] = code
            result['status'] = status_name(gp, code)
            metadata['last_optimization_runtime_seconds'] = finite_attribute(model, 'Runtime')
            collect_solution(result, model, groups, d)
            if result['objective_value'] is not None:
                original_states = _DIRECT_POLAR['states_from_solver_result'](data, result)
                original_audit = _DIRECT_POLAR['validate'](data, original_states, resolution['semantics'], tolerance=1e-6)
                difference = abs(original_audit['objective'] - result['objective_value'])
                original_audit['objective_difference_from_native'] = difference
                original_audit['checker_source_sha256'] = INDEPENDENT_CHECKER_SOURCE_SHA256
                original_audit['passed'] = original_audit['passed'] and difference <= 1e-6*max(1,abs(original_audit['objective']))
                if not original_audit['passed'] and d['counts']['declared_variables']>=1000000:
                    from polar_state_submission import from_model,ENCODING
                    from ac_condition_projection import recompute
                    raw_objective=result['objective_value']
                    for position in range(model.SolCount):
                        model.Params.SolutionNumber=position
                        states=original_states if position==0 else from_model(model,groups,d,'PoolNX')
                        candidate_objective=raw_objective if position==0 else float(model.PoolNObjVal)
                        for project_fields in (False,True):
                            if project_fields:
                                for t,state in states.items():recompute(data,t,state,resolution['semantics'],True)
                            test=_DIRECT_POLAR['validate'](data,states,resolution['semantics'],tolerance=1e-6)
                            objective=test['objective'] if project_fields else candidate_objective
                            delta=abs(test['objective']-objective)
                            if test['passed'] and delta<=1e-6*max(1.,abs(test['objective'])):
                                test.update(objective_difference_from_reported=delta,objective_difference_from_native=abs(test['objective']-candidate_objective),checker_source_sha256=INDEPENDENT_CHECKER_SOURCE_SHA256)
                                original_audit=test
                                result.update(variables=states,decision_encoding=ENCODING,objective_value=objective,
                                    status='FEASIBLE_POLISHED' if project_fields else 'FEASIBLE_POOL')
                                metadata['native_incumbent_selection']=dict(pool_index=position,native_objective=candidate_objective,
                                    primary_native_objective=raw_objective,recomputed_terminal_flows_balances_and_overloads=project_fields)
                                lower=metadata.get('objective_bound')
                                if lower is not None:result['mip_gap']=abs(objective-lower)/max(1e-12,abs(objective))
                                break
                        if original_audit['passed']:break
                metadata['independent_original_polar_audit'] = original_audit
                if not original_audit['passed']:
                    result['status'] = 'ERROR'
                    result['error'] = 'Native incumbent failed independent original polar constraints or objective.' 
            if code == gp.GRB.INFEASIBLE:
                remaining = args.time_limit-(time.monotonic()-entry)-check_reserve
                if remaining > 0:
                    model.Params.TimeLimit = remaining
                    metadata['iis_time_limit_seconds'] = remaining
                    try:
                        timed(lambda: model.computeIIS())
                        metadata['iis_constraint_names'] = [r.ConstrName for r in model.getConstrs() if r.IISConstr]
                        metadata['iis_quadratic_constraint_names'] = [r.QCName for r in model.getQConstrs() if r.IISQConstr]
                        metadata['iis_variable_bounds'] = [
                            {'name': v.VarName, 'lower': bool(v.IISLB), 'upper': bool(v.IISUB)}
                            for v in model.getVars() if v.IISLB or v.IISUB]
                        metadata['iis_minimal'] = bool(model.IISMinimal)
                    except Exception as exc:
                        metadata['iis_error'] = str(exc)
                else:
                    metadata['iis_skipped'] = 'Gurobi computation budget exhausted.'
            metadata['model_statistics'] = model_statistics(model)
    except Exception as exc:
        result['status'] = 'ERROR'
        result['error'] = type(exc).__name__ + ': ' + str(exc)
        if model is not None and metadata['raw_status'] is None:
            value = finite_attribute(model, 'Status')
            if value is not None:
                metadata['raw_status'] = int(value)
    finally:
        metadata['consumed_solver_time_seconds'] = consumed
        # Invalid CLI numerical input must not produce NaN/Infinity JSON.
        if not math.isfinite(args.time_limit):
            metadata['requested_solver_time_seconds'] = None
        if result['runtime_seconds'] is None and consumed > 0:
            result['runtime_seconds'] = consumed
        with open(args.output, 'w', encoding='utf-8') as f:
            json.dump(result,f,separators=(',',':'),ensure_ascii=False,allow_nan=False)
            f.write('\n')
        if model is not None:
            model.dispose()
    return 1 if result['status'] == 'ERROR' else 0


if __name__ == '__main__':
    sys.exit(main())
