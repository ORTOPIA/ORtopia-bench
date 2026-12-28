"""Independent check of source chance constraints, queue counts and cost enclosure."""
from fractions import Fraction as F
from pathlib import Path
import json

def agrees(reported,exact):
    import math
    if isinstance(exact,list):
        return isinstance(reported,list) and len(reported)==len(exact) and all(agrees(x,y) for x,y in zip(reported,exact))
    if type(reported) is float:
        return math.isfinite(reported) and math.isclose(reported,float(exact),rel_tol=1e-12,abs_tol=1e-13)
    return isinstance(reported,str) and F(reported)==exact or type(reported)is int and reported==exact

def verify_cost(cost,lo,hi):
    if isinstance(cost,dict):
        a,b=F(cost['lower']),F(cost['upper'])
        if not (a<=lo<=hi<=b and b-a<=F(1,10**12)):raise ValueError('Incorrect objective enclosure')
    elif not agrees(cost,(lo+hi)/2):raise ValueError('Reported scalar cost disagrees with recomputation')

def exp_bracket(x):
    if not 0<x<1:
        raise ValueError('Unsupported emission kernel argument')
    term=total=F(1)
    for j in range(1,23):
        term*=x/j
        total+=term
    return total,total+term*x/23/(1-x/24)

def check_deployment_ring(data,submission):
    import base64,hashlib,zlib
    from fractions import Fraction as F
    import numpy as np
    table=data['site_attributes'];K=len(table);n=data['sites']
    if (K!=32 or type(n) is not int or n<3 or data['max_chargers']!=2 or data['classes']!=['EV','gasoline']
        or data['site_index_law']!='SHAKE256(seed), one byte modulo 32 per physical site'):raise ValueError('ring topology or charger domain')
    attributes=np.frombuffer(hashlib.shake_256(('charging-ring/'+str(data['metadata']['seed'])).encode()).digest(n),dtype=np.uint8)%K
    pair=np.roll(attributes,1).astype(np.int32)*K+attributes
    frequency=np.bincount(pair,minlength=K*K)
    alpha=F(data['alpha']);support=data['R_uniform_upper']
    if any(not (F(x['length'],support)<alpha) for x in table) or min(x['length'] for x in table)*2<=alpha*support:
        raise ValueError('route risk does not force all intermediate stations to open')
    if submission['instance_id']!=data['metadata']['instance_id']:raise ValueError('different ring')
    packed=submission['chargers']
    if isinstance(packed,list):
        if len(packed)!=n or any(type(v) is not int or v not in (1,2) for v in packed):raise ValueError('invalid station choice')
        chosen=np.array(packed,dtype=np.uint8)
    else:
        chosen=np.frombuffer(zlib.decompress(base64.b64decode(packed,validate=True)),dtype='u1')
    if len(chosen)!=n or not np.all((chosen==1)|(chosen==2)):raise ValueError('missing or invalid station choice')
    # The sole path for each OD fixes both class flows before costs
    # or choice of the number of chargers can be evaluated.
    if 'class_flows' in submission:
        routes=submission['class_flows']
        if not isinstance(routes,list) or len(routes)!=n:raise ValueError('OD count')
        for j,row in enumerate(routes):
            record=table[int(attributes[j])]
            expected=[record['ev'],record['gas']]
            if not isinstance(row,list) or len(row)!=2 or any(type(x) not in (int,float) for x in row):
                raise ValueError('Invalid two-class OD row')
            if row!=expected:return dict(passed=False,feasibility_passed=False,
                reason=f'Class demand violation at OD {j}: {row} vs required {expected}')
    # The two-link paths meet at the sites of a single cycle. Local inputs depend
    # on both the previous OD and the current one, including their shared link flow.
    lo=hi=F(0);scale=10**31
    low_ticks=high_ticks=0;optimal=True
    n2=np.bincount(pair[chosen==2],minlength=K*K)
    # If supplied, independently verify each reported path and station observable.
    fields=('station_open','class_flows','arrivals','route_chance_with_without','link_flows',
            'gas_link_flows','station_cost_options','link_times','waits')
    observables={}
    if any(f in submission for f in fields):
        if any(len(submission[f])!=n for f in fields if f in submission):raise ValueError('Site count')
        for j,key in enumerate(pair):observables.setdefault(int(key),[]).append(j)
    for key,frequency0 in enumerate(frequency):
        count=int(frequency0)
        if not count:continue
        a,b=table[key//K],table[key%K];lam=a['ev'];mu=lam+b['service_margin']
        if not (0<lam<mu and all(0<t<=data['max_path_flow'] for t in (a['ev'],b['ev'],a['gas'],b['gas']))):
            raise ValueError('route throughput or queue stability')
        q=a['ev']+a['gas']+b['ev']+b['gas'];gas=a['gas']+b['gas']
        fee=F(3*b['free'],20*b['capacity']**4);travel=b['free']+fee*q**4+6*fee*b['center']**2*q
        hours=data['value_of_time'];option=[b['unit']+hours*lam/(F(mu-lam)),2*b['unit']+hours*lam*F(4*mu,4*mu*mu-lam*lam)]
        for j in observables.get(key,()):
            delay=[F(1,mu-lam),F(4*mu,4*mu*mu-lam*lam)][int(chosen[j])-1]
            k=(j-1)%n
            for f,index,expected in (
                    ('station_open',j,1),('class_flows',k,[a['ev'],a['gas']]),('arrivals',j,lam),
                    ('route_chance_with_without',k,[F(max(a['length'],b['length']),support),min(1,F(a['length']+b['length'],support))]),
                    ('link_flows',j,q),('gas_link_flows',j,gas),('station_cost_options',j,option),
                    ('link_times',j,travel),('waits',j,delay)):
                if f in submission and not agrees(submission[f][index],expected):
                    raise ValueError(f'Incorrect {f} at index {index}')
        best=min(option)
        nums=[count-int(n2[key]),int(n2[key])]
        if any(num and cost>best for num,cost in zip(nums,option)):optimal=False
        x=F(8493,1000000)*b['length']/travel
        if not 0<x<1:raise ValueError('emission interval')
        # A longer expansion with a tighter enclosure is independently used in checking.
        order=20 if submission is None else 27
        term=partial=F(1)
        for degree in range(1,order+1):
            term=term*x/degree;partial+=term
        rem=term*x/(order+1)/(1-x/(order+2))
        factor=F(data['co_unit_cost'])*gas*F(11063927,10**6)*travel
        common=count*(b['site']+hours*q*travel+factor*partial)+sum(v*w for v,w in zip(nums,option))
        top=common+count*factor*rem
        low_ticks+=common.numerator*scale//common.denominator
        high_ticks+=-(-top.numerator*scale//top.denominator)
    low,high=F(low_ticks,scale),F(high_ticks,scale)
    status=submission.get('status','feasible')
    if status not in ('feasible','optimal','globally_optimal_charger_plan'):raise ValueError('Unknown deployment status')
    if 'objective' in submission:
        verify_cost(submission['objective'],low,high)
    return dict(passed=True,feasibility_passed=True,optimality_passed=optimal,
                verified_objective_interval=[str(low),str(high)],optimal_integer_plan=optimal,sites=n,reachable_OD_paths=n)
def check(instance_path,solution_path):
    d=json.loads(Path(instance_path).read_bytes())
    s=json.loads(Path(solution_path).read_bytes())
    if d.get('layout')=='two_link_route_ring':return check_deployment_ring(d,s)
    n=len(d['directed_nodes'])
    if (s['instance_id']!=d['metadata']['instance_id'] or s['status'] not in ('feasible','optimal','globally_optimal_charger_plan')
            or d['classes']!=['EV','gasoline'] or any(node!=idx for idx,node in enumerate(d['directed_nodes']))
            or d['max_chargers']!=2 or len(d['paths'])!=n or any(path!=[j,(j+1)%n,(j+2)%n] for j,path in enumerate(d['paths']))
            or len(s['station_open'])!=n or any(u!=1 for u in s['station_open']) or len(s['chargers'])!=n):
        raise ValueError('Invalid topology or station decisions')
    arrivals=[0]*n;flows=[0]*n;gasflows=[0]*n
    per_site=('route_chance_with_without','class_flows','link_times','station_cost_options','waits')
    if any(len(s[key])!=n for key in per_site):raise ValueError('Invalid dimensions in submitted site arrays')
    alpha=F(str(d['alpha']));r=d['R_uniform_upper']
    for o,m,e in d['paths']:
        h,k=d['link_lengths'][o],d['link_lengths'][m]
        risk_open=min(F(1),F(max(h,k),r));risk_closed=min(F(1),F(h+k,r))
        ev,gas=d['ev_demand'][o],d['gas_demand'][o]
        assert risk_open<alpha<risk_closed and 0<ev<=d['max_path_flow'] and 0<gas<=d['max_path_flow']
        # The intermediate station is the sole feasible predecessor before destination.
        arrivals[m]+=ev
        for link in (o,m):
            flows[link]+=ev+gas
            gasflows[link]+=gas
        if not agrees(s['route_chance_with_without'][o],[risk_open,risk_closed]) or s['class_flows'][o]!=[ev,gas]:
            raise ValueError('Incorrect site chance or vehicle class flow')
    big=n>=250000
    lo=hi=0 if big else F(0)
    optimal=True
    for k,u in enumerate(s['chargers']):
        assert type(u) is int and 1<=u<=2
        load=arrivals[k];rate=d['station_service_rates'][k];assert 0<load<rate
        # M/M/c residence time from the standard Erlang-C busy probability.
        sojourn=[]
        for count in (1,2):
            from math import factorial
            offered=F(load,rate);rho=offered/count
            busy=offered**count/(factorial(count)*(1-rho))
            pbusy=busy/(sum(offered**j/factorial(j) for j in range(count))+busy)
            sojourn.append(F(1,rate)+pbusy/(count*rate-load))
        opt=[(j+1)*d['charger_costs'][k]+d['value_of_time']*load*delay for j,delay in enumerate(sojourn)]
        optimal &= opt[u-1]==min(opt)
        fee=F(3*d['free_flow_minutes'][k],20*d['link_capacities'][k]**4)
        t=d['free_flow_minutes'][k]+fee*flows[k]**4+6*fee*d['taylor_centers'][k]**2*flows[k]
        if not (agrees(s['link_times'][k],t) and (agrees(s['station_cost_options'][k],opt) or agrees(s['station_cost_options'][k],[v+d['site_costs'][k] for v in opt])) and agrees(s['waits'][k],sojourn[u-1])):
            raise ValueError('Incorrect link time, charger option or wait')
        c=d['site_costs'][k]+opt[u-1]+flows[k]*d['value_of_time']*t
        mult=F(str(d['co_unit_cost']))*gasflows[k]*F(11063927,10**6)*t
        a,b=exp_bracket(F(8493,10**6)*d['link_lengths'][k]/t)
        lower=c+mult*a;upper=c+mult*b
        if big:
            lo+=lower.numerator*10**30//lower.denominator
            hi+=-(-upper.numerator*10**30//upper.denominator)
        else:
            lo+=lower;hi+=upper
    if big:
        lo,hi=F(lo,10**30),F(hi,10**30)
    expected={'arrivals':arrivals,'link_flows':flows,
              'gas_link_flows':gasflows,
              'full_count_plans_compared':(f'2^{n}' if big or s.get('full_count_plans_compared')==f'2^{n}' else 2**n),'number_of_lower_feasible_flows':1}
    if any(s[k]!=v for k,v in expected.items()):
        raise ValueError('Reported allocation, costs or flow disagrees with source conditions')
    verify_cost(s['objective'],lo,hi)
    return dict(passed=True,feasibility_passed=True,optimality_passed=optimal,optimal_integer_plan=optimal,
                verified_objective_interval=[str(F(lo*10**25//1,10**25)),str(F(-(-hi*10**25//1),10**25))])
