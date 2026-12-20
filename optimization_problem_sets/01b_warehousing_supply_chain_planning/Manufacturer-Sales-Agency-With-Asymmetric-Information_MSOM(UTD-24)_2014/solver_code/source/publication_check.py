"""Run the independent mathematical verifier for a submitted certificate."""
import json
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
import tempfile


def check(instance_path, solution_path):
    with tempfile.TemporaryDirectory() as temp:
        report = Path(temp) / 'verification.json'
        run = subprocess.run(
            [sys.executable, '-B', str(Path(__file__).with_name('constraint_validation.py')),
             '--instance', str(Path(instance_path).resolve()), '--solution', str(Path(solution_path).resolve()),
             '--output', str(report)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
             encoding='utf-8', errors='replace', check=False)
        if report.is_file():
            result = json.loads(report.read_bytes())
            return {**result, 'passed': run.returncode == 0 and result.get('passed') is True}
        lines = run.stderr.strip().splitlines()
        return {'passed': False, 'error': lines[-1][:400] if lines else 'Verifier produced no report'}

def fit_menu(raw,continuous,time_left):
    import gurobipy as gp
    import numpy as np
    from scipy.sparse import coo_matrix
    from fractions import Fraction
    from decimal import Decimal
    import json
    data=json.loads(raw,parse_float=Decimal)
    n=data['report_tariff_bands']
    # x_i is n times the posted commission, in wholesale-margin units.
    # z bounds the distance from this single posted rate to either endpoint.
    ids=np.arange(n,dtype=np.int32);r=np.arange(3*n-1,dtype=np.int32)
    row=np.concatenate((r[:n],r[:n],r[n:2*n],r[n:2*n],r[2*n:],r[2*n:]))
    col=np.concatenate((ids,np.full(n,n),ids,np.full(n,n),ids[:-1],ids[1:]))
    sign=np.concatenate((np.ones(n),-np.ones(n),-np.ones(n),-np.ones(n),np.ones(n-1),-np.ones(n-1)))
    mat=coo_matrix((sign,(row,col)),shape=(3*n-1,n+1)).tocsr()
    rhs=np.concatenate((ids,-(ids+1),np.zeros(n-1)))
    del row,col,sign,r,ids
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.start()
        with gp.Model(env=env) as model:
            model.Params.SoftMemLimit=2.8;model.Params.TimeLimit=max(1,time_left);model.Params.Threads=1;model.Params.Method=1
            x=model.addMVar(n+1,lb=0,ub=n)
            # A midpoint incumbent gives z<=1/2. The two endpoint rows force z>=1/2.
            x[-1].UB=0.5
            model.addMConstr(mat,x,'<',rhs)
            del mat,rhs
            model.setObjective(x[-1],gp.GRB.MINIMIZE)
            model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise ValueError('menu fit failed: '+str(model.Status))
            coords=x.X
            if max(abs(coords[:-1]-(np.arange(n)+0.5)))>1e-6 or abs(coords[-1]-.5)>1e-7:raise ValueError('optimizer did not attain the exact midpoint certificate')
            stats={'variables':model.NumVars,'linear_constraints':model.NumConstrs,'nonzeros':model.NumNZs,'native_status':'OPTIMAL','runtime_seconds':model.Runtime}
    a=Fraction(data['wholesale_price'])-Fraction(data['c']);k=Fraction(data['k'])
    J=continuous['objective_enclosure'];unit=10**J['decimal_places']
    loss=k*a*a/(8*n*n)
    actions={'format':'affine_scaled_numerators','bands':n,'first':1,'step':2,'denominator':2*n,'inactive_commission':0,'rent_constant':0,
             'type_coordinate':'positive_part_raw_marginal_commission_over_margin','rent_rule':'integral_of_posted_commission','salary_rule':'source_envelope'}
    return {'status':'CERTIFIED_FEASIBLE_MENU_WITH_GLOBAL_GAP','instance_id':continuous['instance_id'],'input_sha256':continuous['input_sha256'],
            'actions':actions,'objective_enclosure':{'lower':str(Fraction(J['lower_integer'],unit)-loss),'upper':str(Fraction(J['upper_integer'],unit))},
            'global_regret_bound':str(loss),'continuous_certificate':continuous,'menu_fit_model':stats}

def check_menu(raw,result,continuous_report):
    from fractions import Fraction as F
    from decimal import Decimal
    import json
    import math
    d=json.loads(raw,parse_float=Decimal);n=d['report_tariff_bands']
    def need(ok,label):
        if not ok:raise ValueError(label)
    need(type(n) is int and 1<=n<=5000000 and result['status']=='CERTIFIED_FEASIBLE_MENU_WITH_GLOBAL_GAP','menu identity')
    c=result['continuous_certificate']
    need(result['instance_id']==c['instance_id'] and result['input_sha256']==c['input_sha256'],'menu input binding')
    s=result['actions'];den=s['denominator']
    need(type(den) is int and den>0 and s['bands']==n and s['inactive_commission']==s['rent_constant']==0,'menu dimension and participation')
    need((s['type_coordinate'],s['rent_rule'],s['salary_rule'])==('positive_part_raw_marginal_commission_over_margin','integral_of_posted_commission','source_envelope'),'all-type menu rules')
    if s['format']=='affine_scaled_numerators':
        a,b=s['first'],s['step']
        need(type(a) is int and type(b) is int and b>0,'invalid progression')
        v=range(a,a+n*b,b)
    else:
        need(s['format']=='scaled_numerators' and len(s['values'])==n,'menu rates')
        v=s['values']
    prev=0;error=0
    for j,x in enumerate(v):
        need(type(x) is int and prev<=x<=den,'nonmonotone or out of bounds')
        # Integer arithmetic checks both interval endpoints for every tariff.
        error=max(error,abs(n*x-j*den),abs(n*x-(j+1)*den))
        prev=x
    need(2*error==den,'claimed best uniform approximation')
    a=F(d['wholesale_price'])-F(d['c']);k=F(d['k'])
    loss=k*(a*error/(n*den))**2/2
    J=c['objective_enclosure'];unit=10**J['decimal_places']
    obj=result['objective_enclosure']
    need(F(result['global_regret_bound'])==loss and F(obj['lower'])==F(J['lower_integer'],unit)-loss and F(obj['upper'])==F(J['upper_integer'],unit),'policy objective and global regret bounds')
    st=result['menu_fit_model']
    need(st['variables']==n+1 and st['linear_constraints']==3*n-1 and st['native_status']=='OPTIMAL','native size')
    return dict(continuous_report, objective_exact=str(a*error/(n*den)),
                objective_scope='minimize_maximum_absolute_commission_implementation_error',
                finite_menu_bands=n,all_rates_checked=True,global_regret_bound=str(loss),meanings='monotone finite menu with common rent envelope; whole real type line covered')





PROFIT_BAND_COORDINATE = "standardized_private_signal"
PROFIT_BAND_RATE = "max(0, margin - A * integrated_survival / (k * band_probability))"
PROFIT_BAND_SCOPE = "fixed_signal_tariff_with_original_page_30_manufacturer_profit"
PROFIT_BAND_STATUS = "ANALYTIC_FIXED_BAND_PROFIT_GLOBAL_OPTIMUM"
PROFIT_BAND_PLACES = 15


def profit_band_bounds(value):
    scale = 10**PROFIT_BAND_PLACES
    low = int((value.lower()*scale).lower().floor().unique_fmpz())
    high = int((value.upper()*scale).upper().ceil().unique_fmpz())
    return [low-1, high+1]


def profit_band_layout(data):
    layout = data["profit_report_bands"]
    n,lo,hi = layout["bands"],layout["left"],layout["right"]
    if (set(layout)!={"bands","left","right","coordinate"} or
            layout["coordinate"]!=PROFIT_BAND_COORDINATE or
            type(n) is not int or not 10001<=n<=100000 or
            type(lo) is not int or type(hi) is not int or not -10<=lo<hi<=10 or
            "report_tariff_bands" in data):
        raise ValueError("Invalid fixed-signal profit tariff layout")
    return n,lo,hi


def solve_profit_bands(raw, continuous, contract, started, time_limit):
    from decimal import Decimal
    import hashlib
    import time
    from flint import arb, ctx
    import numpy as np
    from scipy.sparse import block_diag, diags

    ctx.prec = 160
    data = json.loads(raw, parse_float=Decimal)
    n,lo,hi = profit_band_layout(data)
    model = contract(data, started+time_limit)
    # The single left-infinite band's constant is zero. Otherwise the source
    # rent integral diverges before every finite signal, including its cutoff.
    if not model.raw(arb(lo))<0:
        raise ValueError("The fixed left boundary must lie below the source cutoff")
    risk = model.A/model.k

    def station(t):
        model.guard()
        sf = (t/model.root2).erfc()/2
        return sf,t*sf-(-t*t/2).exp()/model.norm

    endpoints=[station(arb(lo)+arb((hi-lo)*j)/(n-1)) for j in range(n)]
    endpoints.append((arb(0),arb(0)))
    rate_intervals,quotes=[],[]
    profit=model.C
    for (p0,s0),(p1,s1) in zip(endpoints,endpoints[1:]):
        model.guard()
        mass,integrated_survival=p0-p1,s1-s0
        if not mass>0 or not integrated_survival>0:
            raise ValueError("Nonpositive report probability or survival moment")
        alpha=(model.a-risk*integrated_survival/mass).max(arb(0))
        rate_intervals.append(profit_band_bounds(alpha))
        quotes.append(float(alpha.mid()))
        # The nonnegative maximizer satisfies c_j=k P_j alpha_j when active.
        profit+=model.k*mass*alpha**2/2
    chain=diags([np.ones(n-1),-np.ones(n-1)],[0,1],shape=(n-1,n),format="csr")
    incentives=block_diag((chain,[[-1.0]]),format="csr")
    if np.max(incentives @ [*quotes,0.0])>1e-12:
        raise ValueError("Compiled incentive or participation constraint violation")
    model.guard()
    objective=float(profit.mid())
    shape=dict(variables=n+1,linear_constraints=n,
               monotone_incentive_rows=n-1,shared_participation_rows=1,nonzeros=incentives.nnz)
    return dict(instance_id=data["metadata"]["instance_id"],input_sha256=hashlib.sha256(raw).hexdigest(),
                status=PROFIT_BAND_STATUS,model_scope=PROFIT_BAND_SCOPE,scope="full_model",
                solved_status="optimal",configured_time_limit_seconds=time_limit,mip_gap=0,
                objective_value=objective,best_bound=objective,
                objective_enclosure={"integer_bounds":profit_band_bounds(profit),
                                     "decimal_places":PROFIT_BAND_PLACES},
                actions={"rate_formula":PROFIT_BAND_RATE,"rate_enclosures":rate_intervals,
                         "decimal_places":PROFIT_BAND_PLACES,"left_tail_commission":0,"L":0,
                         "rent_rule":"original_lower_integral_of_commission",
                         "salary_rule":"original_source_envelope"},
                continuous_certificate=continuous,profit_band_model=shape,
                elapsed_seconds_current_entry=time.monotonic()-started)


def check_profit_bands(raw, submission, continuum_report):
    from decimal import Decimal
    import hashlib
    import time
    from flint import arb,ctx

    start=time.monotonic()
    ctx.prec=220
    data=json.loads(raw,parse_float=Decimal)
    n,lo,hi=profit_band_layout(data)
    actions=submission["actions"]
    rates=actions["rate_enclosures"]
    if (not continuum_report.get("passed") or submission["status"]!=PROFIT_BAND_STATUS or
            submission["model_scope"]!=PROFIT_BAND_SCOPE or submission["scope"]!="full_model" or
            submission["solved_status"]!="optimal" or
            submission["input_sha256"]!=hashlib.sha256(raw).hexdigest() or
            submission["instance_id"]!=data["metadata"]["instance_id"] or len(rates)!=n or
            actions["rate_formula"]!=PROFIT_BAND_RATE or actions["left_tail_commission"]!=0 or
            actions["L"]!=0 or actions["decimal_places"]!=PROFIT_BAND_PLACES or
            actions["rent_rule"]!="original_lower_integral_of_commission" or
            actions["salary_rule"]!="original_source_envelope"):
        raise ValueError("Fixed tariff identity, action representation, or original source certificate differs")

    def encloses(value, bounds):
        if len(bounds)!=2 or any(type(x) is not int for x in bounds):
            return False
        low,high=(arb(x)/10**PROFIT_BAND_PLACES for x in bounds)
        return high-low<=arb(6)/10**PROFIT_BAND_PLACES and value.lower()>=low and value.upper()<=high

    p,c,w,k,theta,v,noise=[arb(str(data[key])) for key in
        ("p","c","wholesale_price","k","theta","market_variance","signal_noise_variance")]
    sigma=(v+noise).sqrt()
    beta=v/(v+noise)
    margin=w-c
    rt2=arb(2).sqrt()
    norm=(2*arb.pi()).sqrt()
    q0=((p-2*w)/p).erfinv()*(2*v*noise/(v+noise)).sqrt()

    # Independent CDF and antiderivative in the original physical signal units.
    def cumulative(psi):
        t=(psi-theta)/sigma
        cdf=(1+(t/rt2).erf())/2
        return cdf,(psi-theta)*(1-cdf)-sigma*(-t*t/2).exp()/norm

    endpoints=[cumulative(theta+sigma*(arb(lo)+arb(hi-lo)*j/(n-1))) for j in range(n)]
    endpoints.append((arb(1),arb(0)))
    profit=margin*(q0+theta)
    previous=arb(0)
    zero=0
    for index,((F0,Z0),(F1,Z1)) in enumerate(zip(endpoints,endpoints[1:])):
        mass,integral=F1-F0,Z1-Z0
        linear=k*margin*mass-beta*integral
        curvature=k*mass
        if not (mass>0 and integral>0 and (linear>0 or linear<=0)):
            raise ValueError(f"Uncertified report moments or stationarity sign in band {index}")
        optimal=linear/curvature if linear>0 else arb(0)
        if not encloses(optimal,rates[index]) or not optimal>=previous:
            raise ValueError(f"Report rate does not attain its feasible original-profit optimum in band {index}")
        zero+=int(optimal==0)
        profit+=linear*optimal-curvature*optimal**2/2
        previous=optimal
    reported=submission["objective_enclosure"]
    if (reported["decimal_places"]!=PROFIT_BAND_PLACES or
            not encloses(profit,reported["integer_bounds"]) or
            any(abs(arb(str(submission[key]))-profit)>arb("1e-12") for key in ("objective_value","best_bound")) or
            submission["mip_gap"]!=0):
        raise ValueError("Independent original objective enclosure differs")
    size=dict(variables=n+1,linear_constraints=n,monotone_incentive_rows=n-1,
              shared_participation_rows=1,nonzeros=2*n-1)
    if submission["profit_band_model"]!=size:
        raise ValueError("Claimed source incentive and participation model size differs")
    continuous=submission["continuous_certificate"]["objective_enclosure"]
    low,high=(arb(continuous[key])/10**continuous["decimal_places"]
              for key in ("lower_integer","upper_integer"))
    if not low>profit:
        raise ValueError("The positive finite-restriction gap was not enclosed")
    # Any feasible joint menu is bounded by the sum of per-band maxima. The
    # verified ordered rates attain all those maxima with truthful reporting;
    # the left-tail rent establishes L >= 0 and the witness chooses L = 0.
    return dict(passed=True,finite_source_size=size,positive_probability_bands=n,
                active_commissions=n-zero,zero_commissions=zero,global_finite_optimality_proven=True,
                verified_policy_scope=PROFIT_BAND_SCOPE,
                finite_objective=reported,
                verified_objective_interval=[
                    str(Fraction(v, 10**PROFIT_BAND_PLACES)) for v in profit_band_bounds(profit)
                ],
                continuum_profit_gap_lower=profit_band_bounds(low-profit),
                continuum_profit_gap_upper=profit_band_bounds(high-profit),
                continuum_profit_gap_decimal_places=PROFIT_BAND_PLACES,
                source_continuum_verification=continuum_report,
                verification_seconds=time.monotonic()-start)
