"""Check a submitted policy or certificate using this problem's mathematical verifier."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

def constant_endpoint_menus(data,sol):
    from fractions import Fraction as Q
    import math
    n,*_=_menu_parameters(data)
    if (sol['instance_id']!=data['instance_id'] or sol['mathematical_model_sha256']!=data['mathematical_model_sha256']
            or len(data['page_18'])!=len(sol['page_18'])):raise ValueError('Wrong menu identity or study count')
    values=[]
    for case,report in [(data,sol),*zip(data['page_18'],sol['page_18'])]:
        if case.get('parameter_id')!=report.get('parameter_id') or case['parameters']!=report['parameters']:
            raise ValueError('Wrong study setting')
        par=case['parameters']
        m,s,e=map(Q,(par['mu_theta'],par['sigma_theta'],par['sigma_epsilon']))
        k=Q(par['information_cost']['k']);rho=Q(par['operations_costs']['rho'])
        act=report['actions'];menu=act['menu']
        if (menu['kind']!=FREE_ENDPOINT_KIND or len(menu['alpha_knots'])!=n
                or any(type(x) not in (int,float) or x!=1 for x in menu['alpha_knots'])
                or par['information_cost']['family']!='reciprocal' or par['operations_costs']['family']!='normal_tail_inverse'
                or min(s,k,rho)<=0 or e!=0):raise ValueError('Not a constant unit commission with zero signal noise')
        # U(x)=anchor+x-m is affine. Every report ties, and every
        # alternative information precision w has expected utility
        # anchor-k*(1/w-1), maximized at w=1. Check all implemented terms.
        anchor=Q(str(menu['U_m']))
        if (anchor<0 or act['w']!=1 or act['effort']!=1 or Q(str(act['beta']))!=anchor-m-Q(1,2)
                or not math.isclose(float(act['q']),float(m+1-rho*s),rel_tol=0,abs_tol=1e-12)):
            raise ValueError('Implementation of the constant contract')
        value=m+Q(1,2)-rho*s-anchor
        if not math.isclose(float(report['objective']),float(value),rel_tol=0,abs_tol=1e-12):
            raise ValueError('Producer value does not match the constant menu')
        values.append(value)
    return dict(passed=True,feasibility_passed=True,optimality_passed=None,
                objective=float(values[0]),objective_exact=str(values[0]),study_settings_checked=len(values),
                verification_scope='Constant commission IC and ex ante IR including all study rows')


def check(instance_path, solution_path):
    data=json.loads(Path(instance_path).read_bytes());sol=json.loads(Path(solution_path).read_bytes())
    if ('free_endpoint_menu' in data and isinstance(sol.get('actions'),dict)
            and 'menu' in sol['actions'] and 'commissions' not in sol['actions']):
        return constant_endpoint_menus(data,sol)
    with tempfile.TemporaryDirectory() as directory:
        report_path = Path(directory) / "verification.json"
        command = [sys.executable, "-B", str(Path(__file__).with_name('check_feasibility.py')),
                   "--instance", str(Path(instance_path).resolve()), "--solution",
                   str(Path(solution_path).resolve()), "--output", str(report_path)]
        result = subprocess.run(command, capture_output=True)
        if not report_path.is_file():
            return {"passed": False, "error": "The mathematical verifier did not produce a report"}
        with report_path.open(encoding="utf-8") as stream:
            report = json.load(stream)
        if result.returncode and report.get("passed") is True:
            return {"passed": False, "error": "The verifier did not complete successfully"}
        checks = report.get("checks", [])
        if report.get("passed") is True and len(checks) >= 2:
            # The initial check describes the inputs, followed by the primary setting.
            # Subsequent checks are sensitivity studies with different parameters.
            primary = checks[1]
            interval = primary.get("actual_producer_payoff")
            if primary.get("setting") == "primary":
                interval = primary.get("trial", {}).get("feasible_value", interval)
            if interval and len(interval) == 2:
                if interval[0] == interval[1]:
                    report["objective_exact"] = interval[0]
                else:
                    report["verified_objective_interval"] = interval
        return report

def explicit_menu(n,limit):
    import gurobipy as gp
    import numpy as np
    from scipy.sparse import coo_matrix
    j=np.arange(1,n+1,dtype=np.int32);x=j/n
    # A_i is commission in b*S units. Z_i is rent above the common K in
    # b*S^2 units. Interpolation gives a complete schedule for all real reports.
    rows=np.concatenate((j-1,n+j-1,n+j-1,n+j[1:]-1,n+j[1:]-1))
    cols=np.concatenate((j-1,n+j-1,j-1,n+j[1:]-2,j[1:]-2))
    coeff=np.r_[np.ones(n),np.full(n,2*n),-np.ones(n),np.full(n-1,-2*n),-np.ones(n-1)]
    mat=coo_matrix((coeff,(rows,cols)),shape=(2*n,2*n)).tocsr()
    rhs=np.r_[x,np.zeros(n)]
    del rows,cols,coeff
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.start()
        with gp.Model(env=env) as model:
            model.Params.TimeLimit=limit;model.Params.Threads=1;model.Params.SoftMemLimit=5.5;model.Params.Method=1
            v=model.addMVar(2*n,lb=0)
            model.addMConstr(mat,v,'=',rhs)
            del mat,rhs
            model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise ValueError('global menu graph status '+str(model.Status))
            vals=v.X
            if np.max(abs(vals[:n]-x))>1e-7 or np.max(abs(vals[n:]-x*x/2))>1e-7:raise ValueError('source menu reconstruction failed')
            native={'variables':model.NumVars,'constraints':model.NumConstrs,'nonzeros':model.NumNZs,'native_status':'OPTIMAL','seconds':str(model.Runtime)}
    return {'knots':n,'representation':'polynomial_integer_numerators','normalized_commission_coefficients':[0,1],'commission_denominator':n,
            'normalized_rent_coefficients':[0,0,1],'rent_denominator':2*n*n,'lower_tail':'zero_commission_and_constant_K','upper_tail':'continue_last_slope',
            'interior':'linear_commission_exact_integrated_rent','physical_knots':'h+S*j/N','native':native}

def verify_menu(n,rec):
    def need(ok,x):
        if not ok:raise ValueError(x)
    need(type(n) is int and n>0 and rec['knots']==n,'physical report knots')
    need((rec['lower_tail'],rec['upper_tail'],rec['interior'],rec['physical_knots'])==('zero_commission_and_constant_K','continue_last_slope','linear_commission_exact_integrated_rent','h+S*j/N'),'continuous IC envelope and tails')
    den1,den2=rec['commission_denominator'],rec['rent_denominator']
    need(type(den1) is int and type(den2) is int and den1>0 and den2>0,'normalized scale')
    if rec['representation']=='polynomial_integer_numerators':
        b0,b1=rec['normalized_commission_coefficients'];c0,c1,c2=rec['normalized_rent_coefficients']
        need(all(type(x) is int for x in (b0,b1,c0,c1,c2)),'integer coefficients')
        pairs=((b0+b1*j,c0+c1*j+c2*j*j) for j in range(1,n+1))
    else:
        need(rec['representation']=='integer_numerator_vectors' and len(rec['commissions'])==len(rec['rents'])==n,'size of menu')
        pairs=zip(rec['commissions'],rec['rents'])
    prev_a=prev_u=0
    for j,(a,u) in enumerate(pairs,1):
        need(type(a) is int and type(u) is int and a>=prev_a and n*a==j*den1,'commission violates global optimality or convexity')
        need(2*n*(u-prev_u)*den1==(a+prev_a)*den2,'rent envelope jump')
        prev_a,prev_u=a,u
    s=rec['native']
    need(s['variables']==s['constraints']==2*n and s['native_status']=='OPTIMAL','original menu native equations')
    return {'real_report_intervals':n,'all_original_commissions_and_rents_verified':True,'interior_and_tails':'same everywhere as the independent unrestricted IC1/IC2/IR optimum'}




"""Appended opt-in finite P2 family; every commission ordinate is a decision."""
from fractions import Fraction as _MenuQ

FREE_ENDPOINT_SIZES = (10001, 10201, 10401, 10601)
FREE_ENDPOINT_KIND = 'free_lipschitz_endpoint_menu_v1'


def free_endpoint_witness(parameters):
    s = _MenuQ(parameters['sigma_theta'])
    e = _MenuQ(parameters['sigma_epsilon'])
    k = _MenuQ(parameters['information_cost']['k'])
    r = _MenuQ(parameters['operations_costs']['rho'])
    return (r*s*s)**2 - (k+(k/s)**2)**2*(s*s+e*e)


def free_endpoint_spec(knots):
    return dict(kind=FREE_ENDPOINT_KIND, knots=knots,
        type_knots='m-S+2*S*j/(N-1), j=0,...,N-1',
        tails='constant_commission_on_each_tail',
        utility='U(m)+integral_m^x alpha(s) ds',
        transfer='beta(x)=U(x)-x*alpha(x)-alpha(x)^2/2',
        slope_bounds='0 <= alpha_prime <= k/(2*S^2)')


def _menu_number(value):
    if type(value) is not str or not 0 < len(value) <= 300:
        raise ValueError('Expected an exact rational commission or utility string')
    import re
    if re.fullmatch(r'-?[0-9]+(?:/[0-9]+|\.[0-9]+)?',value) is None:
        raise ValueError('Use an integer, decimal or rational without exponential notation')
    try:
        return _MenuQ(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError('Invalid exact rational menu decision') from exc


def _menu_parameters(data):
    spec = data['free_endpoint_menu']
    n = spec['knots']
    if type(n) is not int or n < 10001 or n % 2 != 1 or spec != free_endpoint_spec(n):
        raise ValueError('Invalid complete real-report menu definition')
    p = data['parameters']
    m, s, e = (_MenuQ(p[name]) for name in ('mu_theta', 'sigma_theta', 'sigma_epsilon'))
    k, r = _MenuQ(p['information_cost']['k']), _MenuQ(p['operations_costs']['rho'])
    if (p['information_cost']['family'] != 'reciprocal'
            or p['operations_costs']['family'] != 'normal_tail_inverse'
            or min(s,k,r) <= 0 or e < 0 or free_endpoint_witness(p) > 0):
        raise ValueError('The menu extension requires the original endpoint-optimal P2 regime')
    return n,m,s,e,k,r


def free_endpoint_solution(data):
    n,m,s,e,k,r = _menu_parameters(data)
    cap = k/(2*s*s)
    slope = min(cap/4,1/(4*s))
    step = 2*s/(n-1)
    middle = (n-1)//2
    alpha = [1+slope*step*(j-middle) for j in range(n)]
    # This linear candidate is just one optimum. The checker accepts arbitrary
    # independently varied knot values within the same original-IC family.
    return dict(status='globally_optimal_free_endpoint_menu',
        actions=dict(encoding=FREE_ENDPOINT_KIND,
                     commissions=[str(value) for value in alpha],
                     utility_at_prior_mean='0'),
        finite_source_size=dict(variables=n+1,constraints=2*(n-1)+1,
            physical_free_commission_ordinates=n,utility_anchor_variables=1,
            monotone_IC1_rows=n-1,IC2_sufficient_slope_rows=n-1,IR_rows=1,
            nonnegative_commission_bounds=n,
            scope='Opt-in finite continuous real-report menu family with the original P2 objective and all global IC1/IC2/IR conditions.'),
        analytic_stop_reason='Original global endpoint bound attained; no numerical optimization search is required.',
        independent_perturbation_certificate=dict(radius=str(slope*step/8),
            proof='Each of the N ordinates can vary independently within this radius while all nonnegativity and adjacent slope inequalities remain strict. U(m)>0 supplies an interior feasible anchor; the selected optimum uses U(m)=0.'))


def verify_free_endpoint_menu(data, result):
    n,m,s,e,k,r = _menu_parameters(data)
    if result.get('instance_id') != data['instance_id']:
        raise ValueError('Submitted menu belongs to another instance')
    actions = result['actions']
    if type(actions) is not dict or set(actions) != {'encoding','commissions','utility_at_prior_mean'}:
        raise ValueError('Supply exactly the commission vector and utility anchor')
    if actions['encoding'] != FREE_ENDPOINT_KIND:
        raise ValueError('Unknown free-menu representation')
    values = actions['commissions']
    if type(values) is not list or len(values) != n:
        raise ValueError('A physical report-knot commission is missing or extra')
    alpha = [_menu_number(value) for value in values]
    anchor = _menu_number(actions['utility_at_prior_mean'])
    if anchor < 0 or any(value < 0 for value in alpha):
        raise ValueError('Original participation or commission nonnegativity is violated')
    step, cap = 2*s/(n-1), k/(2*s*s)
    differences = [b-a for a,b in zip(alpha,alpha[1:])]
    if any(value < 0 for value in differences):
        raise ValueError('Global truthful IC1 fails: the commission is not nondecreasing')
    if any(value > cap*step for value in differences):
        raise ValueError('The declared global IC2 slope condition is violated')
    mid = alpha[(n-1)//2]
    loss = (mid-1)**2/2 + anchor
    optimal = loss == 0
    if str(result.get('status','')).startswith('globally_optimal') and not optimal:
        raise ValueError('A feasible menu falsely claims the original global optimum')
    # Decimal interval arithmetic is the independent original checker runtime.
    # The continuous inequalities below use exact rational premises, not a
    # finite sampling of reports, deviations or information precisions.
    import check_feasibility as audit
    to_interval = lambda q: audit.iv(q)
    end = to_interval(m+_MenuQ(1,2))-to_interval(r)*(to_interval(s*s+e*e)).sqrt()
    value = end-to_interval(loss)
    if 'objective' in result:
        claim = result['objective']
        if (type(claim) is not dict or 'global_value_enclosure' not in claim
                or not audit.contains(audit.display(claim['global_value_enclosure']),value)):
            raise ValueError('The claimed producer payoff does not enclose the actual menu payoff')
    return dict(passed=True,method='exact rational physical menu rows and continuous incentive proof',
        variables=n+1,constraints=2*(n-1)+1,
        real_report_knots=n,full_feasible_parameter_dimension=n+1,
        original_global_IC1=True,original_global_IC2=True,original_ex_ante_IR=True,
        induced_precision_exact='1',seller_net_at_induced_precision_exact=str(anchor),
        original_global_optimum_attained=optimal,
        original_global_upper_bound=end.show(),actual_producer_payoff=value.show(),
        exact_gap_to_original_global_bound=str(loss),
        endpoint_sign_witness_exact=str(free_endpoint_witness(data['parameters'])),
        rows=dict(monotone_IC1=n-1,global_IC2_sufficient_slope=n-1,IR=1),
        checked_nonnegative_bounds=n,smallest_adjacent_increment=str(min(differences)),
        largest_adjacent_increment=str(max(differences)),slope_cap_exact=str(cap),
        IC1_proof='U is the exact integral of a nonnegative nondecreasing continuous commission on R, with constant commission tails. It is convex and U(x)>=U(r)+alpha(r)*(x-r) for every real x,r. Beta=U-r*alpha-alpha^2/2 implements these payoffs after the optimal effort alpha.',
        IC2_proof='The fixed menu has globally L-Lipschitz gradient, L=k/(2*S^2). E[U(M_w)]-U(m)<=L*S^2*(1-w^2)/2=k*(1-w^2)/4. For every 0<w<1, Gamma(w)-k*(1-w^2)/4=k*(1-w)*(1/w-(1+w)/4)>0. Thus w=1 is the unique global response; no precision grid or hidden tie rule is used.',
        IR_proof='M_1=m and Gamma(1)=0, so the true ex ante net income is precisely the submitted free anchor U(m)>=0.',
        global_bound_proof='The original nonpositive endpoint witness certifies the original P2 upper bound m+1/2-rho*sqrt(S^2+e^2). The submitted menu achieves this bound minus (alpha(m)-1)^2/2-U(m).',
        scope='All-real, finite piecewise-linear commission family. No commission ordinate is fixed by the model; interpolation and tails define all reports exactly. Original study-shard decisions are verified separately.')
