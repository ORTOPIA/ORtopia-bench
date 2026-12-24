"""Exact certificates for (7), Algorithm 2, the optimal Online DP and conditional Offline."""
from fractions import Fraction as F
import json, collections
from pathlib import Path
import numpy as np
import highspy

def mean(v,p):return sum(x*y for x,y in zip(v,p))
def solve(data):
    cs=data['classes']; total=data['training_retained_lines'];groups=[]
    for j in cs:
        (low,lc),(high,hc)=j['outcomes'];m=lc+hc;q=F(hc,m);z=F(2*m,total)
        amounts=((F(0),F(0),F(0)),(F(1),F(0),low+(high-low)*q),(q,F(1),q*high))
        groups.append((z,amounts))
    # Per-class reject, accept, inspect & accept high; original primal/dual
    # feasibility and equality are checked against all seven original variables.
    n=len(cs);lp=highspy.Highs();lp.setOptionValue('output_flag',False);lp.setOptionValue('threads',1)
    lp.setOptionValue('solver','simplex');lp.setOptionValue('primal_feasibility_tolerance',1e-9);lp.setOptionValue('dual_feasibility_tolerance',1e-9)
    inf=highspy.kHighsInf
    z=[float(v[0]) for v in groups]
    lp.addRows(n+2,[-inf,-inf]+z,[1.,1.]+z,0,[0]*(n+3),[],[])
    costs=[];starts=[0];rows=[];coef=[]
    for j,(_,pat) in enumerate(groups):
        for h,b,y in pat:
            costs.append(float(y))
            for row,value in ((0,h),(1,b),(2+j,1)):
                if value:rows.append(row);coef.append(float(value))
            starts.append(len(rows))
    lp.addCols(3*n,costs,[0.]*(3*n),[inf]*(3*n),len(rows),starts,rows,coef)
    lp.changeObjectiveSense(highspy.ObjSense.kMaximize);lp.run()
    assert lp.getModelStatus()==highspy.HighsModelStatus.kOptimal
    sol=lp.getSolution();lh,mb=sol.row_dual[:2]
    active=[];weights=[];switch=[];cons=[F(0),F(0)]
    for j,(mass,pat) in enumerate(groups):
        ix=[k for k,x in enumerate(sol.col_value[3*j:3*j+3]) if x>1e-10]
        assert ix
        active.append(ix);base=ix[0];weights.append([mass if k==base else F(0) for k in range(3)])
        for k in ix[1:]:switch.append((j,base,k))
        for b in range(2):cons[b]+=mass*pat[base][b]
    def intersection(u,v):
        a,b,c=u;d,e,f=v;det=a*e-b*d
        return None if not det else ((c*e-b*f)/det,(a*f-c*d)/det)
    assert len(switch)<=2
    equations=[]
    for b in range(2):
        equations.append(([groups[j][1][k][b]-groups[j][1][base][b] for j,base,k in switch],1-cons[b]))
    numeric=[sol.col_value[3*j+k] for j,_,k in switch]
    if len(switch)==2:
        amounts=intersection((*equations[0][0],equations[0][1]),(*equations[1][0],equations[1][1]))
    elif switch:
        opts=[right/row[0] for row,right in equations if row[0]]
        amounts=[min(opts,key=lambda x:abs(float(x)-numeric[0]))]
    else:amounts=[]
    for (j,base,k),x in zip(switch,amounts):
        weights[j][base]-=x;weights[j][k]+=x
    # Locate exact dual prices on supporting lines. Verification uses the native dual.
    constraints={(F(1),F(0),F(0)),(F(0),F(1),F(0))}
    for (z,pat),ix in zip(groups,active):
        for k in ix:
            for other in range(3):
                row=tuple(pat[k][t]-pat[other][t] for t in range(3))
                if row[0] or row[1]:constraints.add(row)
    closest=sorted(constraints,key=lambda row:(abs(float(row[0])*lh+float(row[1])*mb-float(row[2])),row))[:20]
    original=sum(w[k]*patterns[k][2] for (z,patterns),w in zip(groups,weights) for k in range(3))
    chosen=None
    for i,u in enumerate(closest):
        for v in closest[i+1:]:
            pt=intersection(u,v)
            if pt is None or min(pt)<0:continue
            l,m=pt
            if l+m+sum(z*max(y-h*l-b*m for h,b,y in patterns) for z,patterns in groups)==original:
                chosen=pt;break
        if chosen:break
    assert chosen is not None
    den=data['training_retained_lines']
    future=original*0+sum(F(sum(g*k for g,k in c['outcomes']),den) for c in cs)
    online=F(0);policy=F(0);masses=[];by_sku={}
    for j,(c,(z,patterns),weight) in enumerate(zip(cs,groups,weights)):
        price=[x[0] for x in c['outcomes']]; cnt=[x[1] for x in c['outcomes']];m=sum(cnt)
        scores={'r':weight[0],'p':weight[2],'a':weight[1]}
        action=max(scores,key=scores.get);by_sku[c['sku']]=(j,action)
        optimal_first=sum(F(k,den)*max(r,future) for r,k in c['outcomes'])
        online+=optimal_first
        if action=='p':val=F(cnt[1],m)*price[1]+F(cnt[0],m)*future
        else:val=patterns[1][2] if action=='a' else future
        policy+=z*val/2
        masses.append([str(v) for v in weight])
    trace=[];hire=probe=1;realized=0
    for t,obs in zip((2,1),data['heldout_trace']):
        j,first=by_sku[obs['sku']];g=obs['gross_pence']
        if t==1:first='a' if hire else 'r'
        second=None
        if first=='p':
            assert probe;probe-=1;second='a' if g==cs[j]['outcomes'][1][0] else 'r'
        if first=='a' or second=='a':assert hire;hire-=1;realized+=g
        trace.append(dict(t=t,sku=obs['sku'],observed_reward_pence=g,first=first,second=second,remaining_slots=[hire,probe]))
    # Enumerate the two observed types with all their unseen second-stage outcomes.
    c1,c2=[cs[by_sku[o['sku']][0]] for o in data['heldout_trace']]
    last=F(sum(g*k for g,k in c2['outcomes']),sum(k for _,k in c2['outcomes']))
    conditional=sum(F(k,sum(v for _,v in c1['outcomes']))*max(g,last) for g,k in c1['outcomes'])
    # Before the public sequence is drawn, Offline knows the second SKU when
    # inspecting the first reward. Aggregate its conditional values over the law.
    from bisect import bisect_right
    ordered=sorted((F(sum(v*k for v,k in c['outcomes']),sum(k for _,k in c['outcomes'])),
                    sum(k for _,k in c['outcomes']),sum(v*k for v,k in c['outcomes'])) for c in cs)
    thresholds=[row[0] for row in ordered];prefix_n=[0];prefix_value=[0]
    for _,count,merch in ordered:
        prefix_n.append(prefix_n[-1]+count);prefix_value.append(prefix_value[-1]+merch)
    numerator=0
    for c in cs:
        for reward,count in c['outcomes']:
            split=bisect_right(thresholds,reward)
            numerator+=count*(reward*prefix_n[split]+prefix_value[-1]-prefix_value[split])
    offline=F(numerator,den*den)
    return dict(unconditional_offline_pence=str(offline),expected_algorithm2_regret_vs_offline_pence=str(offline-policy),first_lp=dict(value_pence=str(original),resource_price=str(chosen[0]),probe_price=str(chosen[1]),weights_reject_accept_probe=masses),
        last_lp='Accept all classes unprobed when a fulfillment slot remains; otherwise reject all.',realized_pence=realized,trace=trace,
        expected_algorithm2_pence=str(policy),optimal_online_pence=str(online),optimal_online_rule=dict(first='inspect, accept iff gross reward >= continuation_pence',continuation_pence=str(future),last='accept if capacity remains'),conditional_offline_optimal_pence=str(conditional))
if __name__=='__main__':
    import os,sys,ctypes
    sys.stdout.flush();saved=os.dup(1)
    try:
        os.dup2(2,1)
        result=solve(json.loads(Path('instance.json').read_bytes()))
    finally:
        sys.stdout.flush();ctypes.CDLL(None).fflush(None);os.dup2(saved,1);os.close(saved)
    print(json.dumps(result,separators=(',',':')))
