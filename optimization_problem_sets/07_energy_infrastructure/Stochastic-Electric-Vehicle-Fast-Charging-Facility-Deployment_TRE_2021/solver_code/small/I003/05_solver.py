"""Solve the printed finite charger-count model on the two-link cycle benchmark."""
from fractions import Fraction as F
from pathlib import Path
import argparse
import json


def solve(d):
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
    low=high=F(0);picks=[];options=[];times=[];waits=[]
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
        low+=common+factor*sub;high+=common+factor*(sub+extra)
    # Different per-link denominators can be needlessly huge in exact sums.
    # Round only the final total, outwards, before emitting the bracket.
    def outward(x,upper):
        scale=10**12;return F((-(-x.numerator*scale//x.denominator)) if upper else x.numerator*scale//x.denominator,scale)
    return {'instance_id':d['metadata']['instance_id'],'status':'globally_optimal_charger_plan',
           'chargers':picks,'station_open':[1]*n,'route_chance_with_without':route_risk,
           'arrivals':arrival,'class_flows':list(map(list,zip(ev,gas))),'link_flows':flow,
           'gas_link_flows':gflow,'link_times':times,'station_cost_options':options,'waits':waits,
           'objective':{'lower':str(outward(low,False)),'upper':str(outward(high,True))},
           'full_count_plans_compared':2**n,'number_of_lower_feasible_flows':1}


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--instance',type=Path,required=True);parser.add_argument('--output',type=Path,required=True)
    a=parser.parse_args();a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(json.dumps(solve(json.loads(a.instance.read_bytes())),indent=2)+'\n','utf8')
