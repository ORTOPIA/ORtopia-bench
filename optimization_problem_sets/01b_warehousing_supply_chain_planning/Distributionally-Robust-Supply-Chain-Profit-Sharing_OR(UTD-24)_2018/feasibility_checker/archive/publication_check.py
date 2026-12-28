import hashlib
import importlib.util
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def module(filename, name):
    spec = importlib.util.spec_from_file_location(name, ROOT / filename)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

def read(path):
    return json.loads(Path(path).read_bytes())

def require(condition, message):
    if not condition:
        raise ValueError(message)

def input_key(data):
    serialized = json.dumps(data, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False)
    return hashlib.sha256(serialized.encode('utf-8')).hexdigest()

def check(instance_path, solution_path):
    raw = Path(instance_path).read_bytes()
    import independent_rows as verifier
    inp = verifier.load_bytes(raw)
    out = read(solution_path)
    require(out['instance_id']==inp['metadata']['instance_id'], 'Wrong instance')
    native=module('05_solver.py','m8_native')
    c,_=native.validate_instance(inp)
    values = out['variables']['model_variables']
    residuals = verifier.residuals(c, values)
    require(residuals['maximum_normalized_violation']<=1.1e-9
            and min(residuals['nonnegative_bound_values'].values())>=-1e-9,
            'Lifted row or variable domain exceeds native arithmetic tolerance')
    require(math.isclose(values['v'], out['objective_value'], abs_tol=1.1e-9,rel_tol=1.1e-9), 'Objective (21) differs')
    m, d, f, mu, beta = [float(c[x]) for x in ('m','d','f','mu','beta')]
    expected={'alpha':values['alpha'],'w':m-values['alpha'],'Q':values['q'],'gamma':1-values['r'],
              'w_0':m-values['x'],'w_u':m-values['x'],'w_l':f,'wholesale_price_threshold':values['U'],
              'Q_l':values['q0'],'Pi':values['p'],'Q_u':mu+values['s']*d/math.sqrt(beta-d*d)}
    recovered=out['variables'].get('recovered',expected)
    require(set(recovered)==set(expected) and all(math.isclose(recovered[k], v, rel_tol=1.1e-9,abs_tol=1.1e-9)
            for k,v in expected.items()), 'Recovered contracts must follow equations (18), (21), (22)')
    # This archive contains no reference bounds. Only certify primal feasibility.
    require(out.get('status','FEASIBLE') in ('OPTIMAL','OPTIMAL_IMPLICIT_EXACT','FEASIBLE','FEASIBLE_CERTIFIED','SUBOPTIMAL','TIME_LIMIT','INTERRUPTED'), 'Invalid incumbent status')
    return dict(passed=True,objective_recomputed=values['v'],retailer_profit=values['v'],native_global_upper=None,optimality_checked=False,
                max_normalized_violation=residuals['maximum_normalized_violation'])


_original_contract_check=check
def check(instance_path,solution_path):
    data=read(instance_path)
    if data.get("ambiguity_support",{}).get("format")!="rank-two-contact-probabilities-v1":
        return _original_contract_check(instance_path,solution_path)
    from moment_market import moment_reference_check
    try:
        outer=_original_contract_check(instance_path,solution_path)
    except (ValueError,KeyError,TypeError) as exc:
        return dict(passed=False,state="rejected",check_completed=True,optimization_executed=False,violations=[str(exc)])
    submission=read(solution_path)
    vars=submission['variables']
    if 'worst_case_law' not in vars and 'probabilities_f64z' in vars:
        # Recover only a deterministic score from the submitted weights;
        # all probabilities, moments and the independent lower bound are
        # still evaluated by the same validation code below.
        from moment_market import moment_unpack, moment_atoms
        import numpy as np
        q=vars['model_variables']['q']
        weights=moment_unpack(data,vars);axes=moment_atoms(data,q)
        gross=float(weights@(axes['price']*np.minimum(q,axes['demand'])))
        vars['worst_case_law']=dict(probabilities_f64z=vars['probabilities_f64z'],
                                    gross_revenue=vars.get('gross_revenue',gross))
    report=moment_reference_check(data,outer,submission)
    if report.get('passed') and report['details']['inner_optimal_at_submitted_Q']:
        report.update(objective=outer['retailer_profit'],objective_verified=True)
    if report['passed'] and submission.get('status')=='OPTIMAL_IMPLICIT_EXACT':
        from exact_sharing import exact_sharing
        native=module('05_solver.py','m9_exact')
        expected=exact_sharing(data,native)[0]
        same_input=hashlib.sha256(Path(instance_path).read_bytes()).hexdigest()==submission.get('input_sha256')
        if not same_input or submission.get('exact_solution')!=expected:
            return dict(passed=False,state='rejected',check_completed=True,optimization_executed=False,
                        violations=['Incorrect exact global sharing certificate or input digest'])
        report.update(verified_objective_interval=expected['retailer_profit_enclosure'],
                      optimality_checked=True,global_optimum_verified=True,exact_solution_encoding=expected['encoding'],
                      numeric_objective_semantics='The reported binary64 objective refers to the independently checked numeric companion')
    return report
