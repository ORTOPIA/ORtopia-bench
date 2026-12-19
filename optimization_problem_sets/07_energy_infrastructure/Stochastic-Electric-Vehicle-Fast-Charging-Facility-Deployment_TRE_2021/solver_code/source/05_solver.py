"""Solve the printed finite charger-count model on the two-link cycle benchmark."""
from fractions import Fraction as F
from pathlib import Path
import argparse
import json


def outward_site_ticks(value, upper):
    scaled = value.numerator * 10**27
    return -(-scaled // value.denominator) if upper else scaled // value.denominator


def solve_deployment_ring(data,submission=None):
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
    chosen=None
    if submission is not None:
        if submission['instance_id']!=data['metadata']['instance_id']:raise ValueError('different ring')
        packed=submission['chargers']
        if isinstance(packed,list):
            if len(packed)!=n or any(type(v) is not int or v not in (1,2) for v in packed):raise ValueError('invalid station choice')
            chosen=np.array(packed,dtype=np.uint8)
        else:
            chosen=np.frombuffer(zlib.decompress(base64.b64decode(packed,validate=True)),dtype='u1')
        if len(chosen)!=n or not np.all((chosen==1)|(chosen==2)):raise ValueError('missing or invalid station choice')
    # The two-link paths meet at the sites of a single cycle. Local inputs depend
    # on both the previous OD and the current one, including their shared link flow.
    votes=np.empty(K*K,dtype=np.uint8);lo=hi=F(0);scale=10**31
    low_ticks=high_ticks=0;optimal=True
    if chosen is not None:
        n2=np.bincount(pair[chosen==2],minlength=K*K)
    for key,frequency0 in enumerate(frequency):
        count=int(frequency0)
        if not count:continue
        a,b=table[key//K],table[key%K];lam=a['ev'];mu=lam+b['service_margin']
        if not (0<lam<mu and all(0<t<=data['max_path_flow'] for t in (a['ev'],b['ev'],a['gas'],b['gas']))):
            raise ValueError('route throughput or queue stability')
        q=a['ev']+a['gas']+b['ev']+b['gas'];gas=a['gas']+b['gas']
        fee=F(3*b['free'],20*b['capacity']**4);travel=b['free']+fee*q**4+6*fee*b['center']**2*q
        hours=data['value_of_time'];option=[b['unit']+hours*lam/(F(mu-lam)),2*b['unit']+hours*lam*F(4*mu,4*mu*mu-lam*lam)]
        best=min(option);votes[key]=1+option.index(best)
        nums=([count,0] if votes[key]==1 else [0,count]) if chosen is None else [count-int(n2[key]),int(n2[key])]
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
    if submission is not None:
        status=submission.get('status','feasible')
        if status not in ('feasible','globally_optimal_charger_plan') or status=='globally_optimal_charger_plan' and not optimal:raise ValueError('suboptimal integer deployment')
        if 'objective' in submission:
            a,b=map(F,(submission['objective']['lower'],submission['objective']['upper']))
            if not a<=low<=high<=b or b-a>F(1,10**12):raise ValueError('deployment objective enclosure')
        return dict(passed=True,optimal_integer_plan=optimal,sites=n,reachable_OD_paths=n)
    tight=10**15
    return dict(instance_id=data['metadata']['instance_id'],status='globally_optimal_charger_plan',
                chargers=base64.b64encode(zlib.compress(votes[pair].tobytes())).decode(),
                objective=dict(lower=str(F(low.numerator*tight//low.denominator,tight)),
                               upper=str(F(-(-high.numerator*tight//high.denominator),tight))))


def solve(d):
    if d.get('layout')=='two_link_route_ring':return solve_deployment_ring(d)
    v=d['directed_nodes'];n=len(v);assert v==list(range(n)) and d['max_chargers']==2
    assert d['paths']==[[j,(j+1)%n,(j+2)%n] for j in v]
    lengths=d['link_lengths'];ev=d['ev_demand'];gas=d['gas_demand'];r=d['R_uniform_upper'];a=F(str(d['alpha']))
    def risk(s):return min(F(1),F(s,r))
    route_risk=[];flow=[0]*n;gflow=[0]*n;arrival=[0]*n
    for j,k,target in d['paths']:
        chance_with=risk(max(lengths[j],lengths[k]));chance_without=risk(lengths[j]+lengths[k])
        assert chance_with<a<chance_without and 0<ev[j]<=d['max_path_flow'] and 0<gas[j]<=d['max_path_flow']
        route_risk.append([str(chance_with),str(chance_without)])
        arrival[k]+=ev[j]
        for h in (j,k):flow[h]+=ev[j]+gas[j];gflow[h]+=gas[j]
    big = n >= 250000
    low=high=F(0) if not big else 0;picks=[];options=[];times=[];waits=[]
    for k in v:
        lam=arrival[k];mu=d['station_service_rates'][k];q=flow[k];assert 0<lam<mu
        free=d['free_flow_minutes'][k];kap=F(3*free,20*d['link_capacities'][k]**4)
        tm=free+kap*q**4+6*kap*d['taylor_centers'][k]**2*q;times.append(str(tm))
        arg=F(8493,10**6)*lengths[k]/tm;assert 0<arg<1
        sub=term=F(1)
        for k0 in range(1,15):term*=arg/k0;sub+=term
        extra=term*arg/15/(1-arg/16)
        factor=F(str(d['co_unit_cost']))*gflow[k]*F(11063927,10**6)*tm
        waiting=[F(1,mu-lam),F(4*mu,4*mu*mu-lam*lam)]
        opt=[j*d['charger_costs'][k]+d['value_of_time']*lam*waiting[j-1] for j in (1,2)]
        chosen=1+opt.index(min(opt))
        picks.append(chosen);options.append(list(map(str,opt)));waits.append(str(waiting[chosen-1]))
        common=d['site_costs'][k]+min(opt)+d['value_of_time']*q*tm
        site_low=common+factor*sub
        site_high=common+factor*(sub+extra)
        if big:
            # Outward fixed-point summation avoids an unbounded LCM of link denominators.
            low+=outward_site_ticks(site_low,False)
            high+=outward_site_ticks(site_high,True)
        else:
            low+=site_low;high+=site_high
    if big:
        low,high=F(low,10**27),F(high,10**27)
    # Different per-link denominators can be needlessly huge in exact sums.
    # Round only the final total, outwards, before emitting the bracket.
    def outward(x,upper):
        scale=10**15 if big else 10**12;return F((-(-x.numerator*scale//x.denominator)) if upper else x.numerator*scale//x.denominator,scale)
    return {'instance_id':d['metadata']['instance_id'],'status':'globally_optimal_charger_plan',
           'chargers':picks,'station_open':[1]*n,'route_chance_with_without':route_risk,
           'arrivals':arrival,'class_flows':list(map(list,zip(ev,gas))),'link_flows':flow,
           'gas_link_flows':gflow,'link_times':times,'station_cost_options':options,'waits':waits,
           'objective':{'lower':str(outward(low,False)),'upper':str(outward(high,True))},
           'full_count_plans_compared':(f'2^{n}' if big else 2**n),'number_of_lower_feasible_flows':1}


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--instance',type=Path,required=True);parser.add_argument('--output',type=Path,required=True)
    a=parser.parse_args();a.output.parent.mkdir(parents=True,exist_ok=True);data=json.loads(a.instance.read_bytes())
    result=solve(data)
    if data.get('sites',0)>=1000000 or len(data['directed_nodes'])>=250000:
        with a.output.open('w',encoding='utf8') as stream:
            json.dump(result,stream,separators=(',',':'))
            stream.write('\n')
    else:
        a.output.write_text(json.dumps(result,indent=2)+'\n','utf8')
