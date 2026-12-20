"""Check the reported scenario plans and exact global value using an independent clock DP."""
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path
from case_domain import setup
from period_dp import solve as solve_dp

def need(test, reason):
    if not test: raise ValueError(reason)
def read(path): return json.loads(path.read_bytes())
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def q(value): return F(str(value))*8
def verify(raw,inp):
    x=read(inp);v=read(raw);name=x['metadata']['instance_id'];setup(x); opt=solve_dp(x); standard={'objective':opt['objective'], 'gap':opt['gap']}
    primitive={k:value for k,value in x.items() if k!='metadata'}
    primary_bytes=(json.dumps(primitive,ensure_ascii=False,indent=2,allow_nan=False)+'\n').encode()
    standard['input_sha256']=hashlib.sha256(primary_bytes).hexdigest()
    z=v['variables'];O=x['orders'];tt=x['travel_times'];T=8*x['operation_horizon'];tc=q(x['capture_horizon']);crews=x['resources']['cooks_by_food_type'];vs=x['sets']['vehicles'];cs=x['sets']['cooks'];P=range(2,T//8+1)
    if 'status' in v:
        need(v['status']=='OPTIMAL' and z and v['solver_metadata']['raw_status']==2 and v['solver_metadata']['sol_count']>0 and v['mip_gap']==0,'expected a native optimum')
        need(v['instance_id']==name and v['solver_metadata']['input_sha256']==sha(inp),'input binding')
        need(abs(F(v['solver_metadata']['solver_reported_best_bound'])-F(opt['objective']))<=F(1,10**6),'bound')
    eps=F(1,10**7);worst=F(0);comparisons=0;hist=set();cost=F(0);plans={};active=0
    def le(a,b):
        nonlocal worst,comparisons
        err=F(a)-F(b);worst=max(worst,err);comparisons+=1;need(err<=eps,'native row residual '+str(err))
    def eq(a,b):
        nonlocal comparisons
        comparisons+=1
        need(F(a)==F(b),'exact rational field differs: '+str(a)+' versus '+str(b))
    masses={tuple(e['orders']):F(e['probability']['numerator'],e['probability']['denominator']) for e in x['stochastic_information']['histories']}
    for e in z['observed_histories_and_plans']:
        h=tuple(e['orders']);need(h not in hist and h in masses,'history identity');hist.add(h)
        if 'probability' in e: eq(F(e['probability']),masses[h])
        s=e['start_cook_and_period'];d=e['dispatch_vehicle_and_period']
        a=e.get('arrival_eighths',e.get('native_arrivals_eighths'))
        if a is None:
            a={i:8*d[i][1]+q(tt['0'][i]) for i in h}
        rr=e.get('return_eighths',e.get('native_returns_eighths'))
        if rr is None:
            rr={vehicle:[max([tc]+[F(a[i])+q(tt[i]['0']) for i in h if d[i]==[vehicle,t]]) for t in P] for vehicle in vs}
        need(set(s)==set(h)==set(d)==set(a) and set(rr)==set(vs) and all(len(rr[vv])==len(P) for vv in vs),'native dimensions')
        fz=frozenset(i for i in h if s[i][1]==1);common='|'.join(i for i in h if q(O['placement_time'][i])<8) or '(empty)'
        need(fz==set(z['common_period_one_starts'][common]),'nonanticipativity')
        val=F(0)
        for i in h:
            c,st=s[i];vv,dt=d[i];release=q(O['placement_time'][i]);need(type(st)==type(dt)==int and 1<=st<=T//8 and 2<=dt<=T//8 and vv in vs and [c]==crews[O['food_type'][i]],'start/depart')
            le(release,8*st);le(8*(st+1),8*dt);le(a[i]-8*(st+1),q(x['freshness'][O['food_type'][i]]));le(tc,a[i]);le(a[i],T)
            val+=max(F(0),F(8*dt)-release-q(x['delivery_promise']))/8
            for t in P:
                for vehicle in vs:
                    y=int((vv,dt)==(vehicle,t));rvt=rr[vehicle][t-2]
                    le((y-1)*T+F(a[i])+q(tt[i]['0']),rvt);le(8*t*y+q(tt['0'][i]),a[i])
                    for u in range(2,t):le(rr[vehicle][u-2],y*8*t+(1-y)*T)
                for u in range(2,t):le(sum(8*(u+1) for j in h if s[j]==[c,u]),T+int(st==t)*8*(t-T//8))
                for j in h:
                    if i!=j:le(q(tt[i][j])-T,F(a[j])-F(a[i]))
        for t in P:
            for vehicle in vs:
                load=sum(d[i]==[vehicle,t] for i in h);le(load,x['vehicle_capacity']);le(load,1);le(tc,rr[vehicle][t-2]);le(rr[vehicle][t-2],T)
            for c in cs:le(sum(s[i]==[c,t] for i in h),1)
        for c in cs:le(sum(s[i]==[c,1] for i in h),1)
        if 'terminal_cost' in e: eq(val,F(e['terminal_cost']))
        cost+=val*masses[h];plans[h]=(val,fz)
    need(hist==set(masses),'missing histories')
    common_keys={'|'.join(i for i in h if q(O['placement_time'][i])<8) or '(empty)' for h in masses}
    need(set(z['common_period_one_starts'])==common_keys,'unexpected first-period policy key')
    for h,(val,frozen) in plans.items():
        if h and q(O['placement_time'][h[-1]])>8:
            need(plans[h[:-1]][1]==frozen,'physical frozen start differs at an observed late branch')
            active+=len(frozen)
        # Prior-prefix stop plan is a feasible action at that instant. Native arrivals
        # and unused returns are terminal auxiliary values; equivalent earlier-clock
        # witnesses use a_i=d+b_i, used R=a_i+g_i and idle/no departure at current time.
        equation3=sum(plans[h[:j]][0]-(plans[h[:j-1]][0] if j else 0) for j in range(len(h)+1))
        eq(equation3,val);active+=len(frozen)
    if 'exact_incumbent_objective' in z: eq(cost,F(z['exact_incumbent_objective']))
    le(F(standard['objective']),cost)
    if 'objective_value' in v: le(abs(F(v['objective_value'])-cost),F(1,10**6))
    return {'feasibility_passed':True,'optimality_passed':cost==F(standard['objective']),'objective':float(cost),'instance_id':name,'exact_incumbent_objective':str(cost),'independent_clock_optimum':standard['objective'],'matches_exact_optimum':cost==F(standard['objective']),'strict_information_value':standard['gap'],'checked_scenario_count':len(plans),'vehicle_return_and_timing_checks':comparisons,'worst_raw_residual_eighth_time_units':str(worst),'frozen_orders_across_state_checks':active,'original_input_sha256':standard['input_sha256'],'standard_input_sha256':sha(inp),'source_rows':'A1–A21 with documented scope; active/inactive timing and chronological A16, complete common information'}


def check(instance_path, solution_path):
    return {'passed': True, **verify(Path(solution_path), Path(instance_path))}
