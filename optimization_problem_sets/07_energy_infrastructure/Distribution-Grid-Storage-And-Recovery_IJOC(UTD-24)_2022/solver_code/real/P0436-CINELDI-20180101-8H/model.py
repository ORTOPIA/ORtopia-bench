from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0436-CINELDI-20180101-8H'
ANSWER=PROJECT/'solutions'/'real'/'P0436-CINELDI-20180101-8H'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0436'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)
"""CINELDI fixed inventory / inverter sizing. No edits to the parent case or its checker.
Run with Python 3.12, passing the P0436 parent directory and the CINELDI source folder.
"""
from pathlib import Path as P
import os, sys, json, csv, math, hashlib, runpy, copy, itertools
from decimal import Decimal as D, localcontext
from collections import defaultdict
from math import fsum, hypot, sqrt
if not __debug__: raise RuntimeError('checks require assertions')
def event_probabilities(model):
    """Sum path weights over histories with the same active event and hour."""
    horizon = model["T"]
    renewals = [0.0] * (horizon + 1)
    renewals[1] = 1.0
    occupied = {}
    for t in range(1, horizon + 1):
        for delay, p in enumerate(model["wait_probability"], 1):
            start = t + delay
            if start > horizon:
                break
            for event, q in enumerate(model["omega_probability"]):
                end = start + model["edge"][event]["repair_h"] - 1
                mass = renewals[t] * p * q
                if end <= horizon:
                    renewals[end] += mass
                for hour in range(start, min(end, horizon) + 1):
                    key = (hour, event)
                    occupied[key] = occupied.get(key, 0.0) + mass
    for t in range(1, horizon + 1):
        occupied[t, -1] = 1.0 - math.fsum(occupied.get((t, event), 0.0) for event in range(len(model["edge"])))
    return occupied


x=rd(INPUT)
ck=dict(event_probabilities=event_probabilities)
E=x['edge']; buses=x['bus']; s=x['source'];b=x['battery'];n=len(buses);m=len(E);H=x['T']
sites=b['sites'];L=x['loss_penalty']; c=s['c1']; K=b['cost_EUR_MVA']; eta=b['eta'];I=b['Imax_MWh'];cap=b['u_max_MVA'];M=x['max_voltage_bigM']
assert len(sites)==54 and H==8 and n==124 and m==123 and s['bus']==1
assert s['pmax']-s['pmin']<=min(s['ramp_up'],-s['ramp_down'])
assert len({e['t']for e in E})==m and all(e['f']<e['t']for e in E)
Eorder=sorted(range(m),key=lambda j:E[j]['t'])
isle={-1:set()};prefixes={1:set()}
for j in Eorder:
    e=E[j]
    prefixes[e['t']]=prefixes[e['f']]|{j}
for j in Eorder:isle[j]={i for i in prefixes if j in prefixes[i]}
def weights():
    # Reconstruct conditional waiting law from the annual permanent-interruption rates.
    lam=fsum(e['lambda_year']for e in E);q=1-math.exp(-lam/8760)
    probs=[e['lambda_year']/lam for e in E]
    p=[q*(1-q)**j for j in range(H-1)]+[(1-q)**(H-1)]
    assert max(abs(u-v) for u,v in zip(probs,x['omega_probability'],strict=True))<1e-14
    assert max(abs(u-v) for u,v in zip(p,x['wait_probability'],strict=True))<1e-14
    assert min(p)>0 and min(probs)>0 and abs(fsum(p)-1)<1e-14
    # Nodes are counted with multiplicity for distinct predecessors.
    startmass=defaultdict(float);startcount=defaultdict(int)
    occ=defaultdict(float)
    for delay,pd in enumerate(x['wait_probability'],1):
        for t in range(1,min(H,delay)+1):occ[t,-1]+=pd
        if 1+delay<=H:
            for ev,pw in enumerate(x['omega_probability']):
                startmass[1+delay,ev]+=pd*pw;startcount[1+delay,ev]+=1
    for t in range(2,H+1):
        for j,e in enumerate(E):
            t0=t+e['repair_h']-1
            v=startmass[t,j];cnt=startcount[t,j]
            assert cnt>0 and v>0
            for hour in range(t,min(H,t0)+1):occ[hour,j]+=v
            if t0>=H: continue
            for delay,pd in enumerate(x['wait_probability'],1):
                for hour in range(t0+1,min(H,t0+delay-1)+1):occ[hour,-1]+=v*pd
                if t0+delay<=H:
                    for ev,pw in enumerate(x['omega_probability']):
                        startmass[t0+delay,ev]+=v*pd*pw;startcount[t0+delay,ev]+=cnt
    ref=ck['event_probabilities'](x)
    assert len(occ)==869 and occ.keys()==ref.keys()
    assert max(abs(v-ref[k])for k,v in occ.items())<1e-12
    assert all(abs(fsum(v for (hour,j),v in occ.items()if hour==t)-1)<1e-12 for t in range(1,H+1))
    return ref,1+sum(startcount.values())
occ,histories=weights()
exp={i:fsum(v for (t,j),v in occ.items() if i in isle[j])for i in sites}
# Primary design: stored energy matching one observation interval at historical peak.
# Only the charging state changes. There is no condition tying stored energy to u.
def bound(case):
    # For every history, sum zP <= min(T*u,eta*w0); on islands, trim mismatch savings by Cauchy.
    # K-g*exposure>0 and K-g*exposure-c*T<0, so each piecewise linear bound has its kink at eta*w0/T.
    weights=ck['event_probabilities'](case)
    y=case['battery']['initial_MWh']
    C0=fsum(v*(c*fsum(x['demand_P'][t-1])+(L-c)*fsum(x['demand_P'][t-1][i-1]for i in isle[j])+L*fsum(x['demand_Q'][t-1][i-1]for i in isle[j])) for (t,j),v in weights.items())
    assert C0 >= 0
    coeff={i:K-exp[i]*hypot(L-c,L) for i in sites}
    assert 0<min(coeff.values())<=max(coeff.values())<c*H
    knee={i:min(cap,eta*wi/H) for i,wi in zip(sites,y,strict=True)}
    LB=C0+fsum((coeff[i]-c*H)*knee[i] for i in sites)
    return LB,knee

def generate(case,u,reactive=True):
    # The policy is a map of the current hour and observed outage only.
    # SOC is inherited and updated on each prefix, never reset to the nominal state.
    rows=[]
    for t,j in sorted(occ):
        island=isle[j];a=x['demand_P'][t-1];q=x['demand_Q'][t-1]
        sq=[0.]*n;sp=[0.]*n
        for i in sites:
            if i in island and reactive:
                sq[i-1]=min(q[i-1],u[i]/sqrt(2))
            sp[i-1]=min(a[i-1],sqrt(max(0.,u[i]**2-sq[i-1]**2)))
        lp=[a[i]-sp[i] if i+1 in island else 0. for i in range(n)]
        lq=[q[i]-sq[i] if i+1 in island else 0. for i in range(n)]
        A=[aa-pp-ll for aa,pp,ll in zip(a,sp,lp)];Q=[aa-qq-ll for aa,qq,ll in zip(q,sq,lq)]
        U=[0.]*m;V=[0.]*m;v=[1.]*n
        for k in Eorder[::-1]:
            if k==j: continue
            f=E[k]['f']-1;r=E[k]['t']-1
            U[k]=A[r];V[k]=Q[r]
            A[f]+=U[k];Q[f]+=V[k]
        for k in Eorder:
            if k==j:continue
            e=E[k]
            v[e['t']-1]=v[e['f']-1]-2*(e['r']*U[k]+e['x']*V[k])
        rows.append(dict(t=t,event=j,sp=A[0],sq=Q[0],P=U,Q=V,V=v,Lp_plus=lp,Lq_plus=lq,
             zp=[sp[i-1]for i in sites],zq=[sq[i-1]for i in sites],y=[sp[i-1]/eta for i in sites]))
    return dict(orientation='physical',u=[u[i]for i in sites],policy='Shared u. At t read the current period/event template. Subtract y from inherited w. All L-minus zero.',dispatch=rows)
def check(case,solution):
    assert {k:v for k,v in case.items()if k not in ('id','evidence','battery','boundary')}=={k:v for k,v in x.items()if k not in ('id','evidence','battery','boundary')}
    assert {k:v for k,v in case['battery'].items()if k!='initial_MWh'}=={k:v for k,v in b.items()if k!='initial_MWh'}
    u=solution['u'];w0=case['battery']['initial_MWh']
    assert len(u)==len(w0)==len(sites)
    assert all(0<=v<=cap for v in u)
    assert all(0<=v<=I for v in w0)
    totals=K*fsum(u);charges=[];maxerr=0;maxcone=0;is_reactive=0
    # Equations (1j),(2l),(2s) hold by the inherited w recursion.
    # Check all paths using exact reachable extrema each hour across templates.
    ym=[[0.]*len(sites)for _ in range(H)]
    seen=set()
    for r in solution['dispatch']:
        h,j=r['t'],r['event']
        assert (h,j) in occ and (h,j) not in seen
        seen.add((h,j))
        assert set(r)=={'t','event','sp','sq','P','Q','V','Lp_plus','Lq_plus','zp','zq','y'}
        assert all(len(r[f])==n for f in ('V','Lp_plus','Lq_plus'))
        assert len(r['P'])==len(r['Q'])==m
        assert all(len(r[f])==len(sites) for f in ('y','zp','zq'))
        assert s['pmin']<=r['sp']<=s['pmax'] and s['qmin']<=r['sq']<=s['qmax']
        # There are no source outages. Full generator-span ramps hold on all histories.
        p=r['Lp_plus'].copy();q=r['Lq_plus'].copy()
        assert min(p)>=0 and min(q)>=0
        charges.append(occ[h,j]*(c*r['sp']+L*(fsum(p)+fsum(q))))
        p[0]+=r['sp'];q[0]+=r['sq']
        for k,i in enumerate(sites):
            a=r['zp'][k];d=r['zq'][k];v=r['y'][k]
            assert min(a,d,v)>=0
            ym[h-1][k]=max(ym[h-1][k],v)
            maxcone=max(maxcone,hypot(a,d)-u[k],a-min(eta*v,v/eta))
            assert maxcone<1e-10
            p[i-1]+=a;q[i-1]+=d
            if d>1e-12:is_reactive+=1
        for k,e in enumerate(E):
            a=r['P'][k];d=r['Q'][k];f=e['f']-1;g=e['t']-1
            assert hypot(a,d)<=e['rate']*int(k!=j)+1e-10
            err=abs(r['V'][g]-r['V'][f]+2*(a*e['r']+d*e['x']))
            assert err<=(M if k==j else 0)+1e-10
            p[f]-=a;p[g]+=a;q[f]-=d;q[g]+=d
        for k,o in enumerate(buses):
            assert o['lo']<=r['V'][k]<=o['hi']
            maxerr=max(maxerr,abs(p[k]-x['demand_P'][h-1][k]),abs(q[k]-x['demand_Q'][h-1][k]))
    assert seen==set(occ) and maxerr<1e-10
    slack=min(w0[i]-fsum(h[i]for h in ym)for i in range(len(sites)))
    assert slack>=-1e-10
    return dict(total=totals+fsum(charges),invest=totals,operation=fsum(charges),balance_error=maxerr,cone_error=maxcone,worst_terminal_slack=slack,reactive_actions=is_reactive)

def replay(x,d):
 r=check(x,d)
 return dict(value=r['total'],details=r)

if __name__=='__main__':
 print('relaxation',bound(x))
 u=dict(zip(sites,rd(RESULT)['decisions']['u']))
 policy=generate(x,u)
 print(json.dumps(dict(decisions=policy,evaluation=check(x,policy))))
