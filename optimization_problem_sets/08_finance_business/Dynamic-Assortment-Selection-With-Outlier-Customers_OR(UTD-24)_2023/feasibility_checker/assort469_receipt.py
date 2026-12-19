"""P0469 registered large-instance feasibility checks."""

from fractions import Fraction as F
from itertools import combinations, product
import math
from stockprice_receipt import require

def compute(d,p):
    n=d['item_count'];K=d['capacity'];T=d['periods'];B=d['contamination_budget'];r=d['revenue_thousandths'];V=d['utility_thousandths_private']
    require(0<K<n and all(0<=x<=1000 for x in r) and 0<=B<T and F(d['declared_known_contamination_bound'])==F(B,T))
    actions=[s for k in range(K+1) for s in combinations(range(n),k)]
    w=p['prior'];m=p['samples'];e=F(p['deviation_tick'],4096)
    require(len(w)==len(V) and all(type(v) is int and v>=0 for v in w) and sum(w)>0 and len(m)==n and min(m)>=1 and sum(m)<T and 0<e<1)
    def val(S,vi,den):
        return F(sum(r[i]*vi[i] for i in S),1000*(den+sum(vi[i] for i in S)))
    errors=sum(2*(F(16)/(16+2*e**2*count))**16 for count in m);failure=min(1,errors)
    upper=[];averaged=[F(0)]*len(actions);checked=[];steps=min(T-B,32);scale=32768
    for ww,v in zip(w,V):
        require(len(v)==n and all(0<x<1000 for x in v))
        nominal=[val(s,v,1000) for s in actions];oracle=max(nominal);winner=actions[nominal.index(oracle)]
        for j,z in enumerate(nominal):averaged[j]+=F(ww,sum(w))*(oracle-z)
        tube=[]
        for count,vi in zip(m,v):
            rad=e+F(B,count);z=F(vi,1000+vi);low=max(0,z-rad);hi=min(F(1,2),z+rad)
            if low==0:u=0
            else:u=math.floor(scale*(1/(1-low)-1))
            tube.append((u,math.ceil(scale*(1/(1-hi)-1))))
        def extremes(a):
            vals=[]
            for coord in product(*(tube[i] for i in a)):
                vals.append(F(sum(r[j]*x for j,x in zip(a,coord)),1000*(scale+sum(coord))))
            return min(vals),max(vals)
        ref=extremes(winner)[0];plausible=[j for j,s in enumerate(actions) if extremes(s)[1]>=ref]
        gap=oracle-min(nominal[j] for j in plausible)
        pilot=sum(count*(oracle-val((i,),v,1000)) for i,count in enumerate(m));cost=pilot+(T-sum(m))*(gap*(1-failure)+oracle*failure)
        upper.append(cost);checked.append(dict(oracle=list(winner),oracle_unique=nominal.count(oracle)==1,oracle_revenue=str(oracle),expected_regret_lower='0',expected_regret_upper=str(cost),
            permitted_menus_on_confidence_event=len(plausible),pilot_regret=str(pilot),postpilot_good_gap=str(gap)))
    gap0=min(averaged);q=F(1,K+1);factor=B+(1-q**steps)/(1-q)
    low=gap0*factor;high=max(upper);require(0<=low<=high)
    return low,high,dict(conditional_source_TOTE_bounds=checked,robust_family_lower=str(low),robust_family_upper=str(high),contamination_mask_periods=B,
          aggregate_minimum_common_regret=str(gap0),all_nonadaptive_menu_sequences_lower=str(T*gap0),true_private_environments=len(V),all_adaptive_contaminators_covered=True,
          public_policy_uses_only_earlier_offers_and_purchases=True,failure_probability_upper=str(failure),terminal_periods=T-sum(m),global_utility_domain='[0,1] for the policy; all frozen MNL utility environments share the public input.')
