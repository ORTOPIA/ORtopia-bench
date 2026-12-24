"""Synthetic cohort extension of the frozen stochastic discrete treatment-scheduling MILP."""
import hashlib,io,json
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from zipfile import ZipFile,ZipInfo
import numpy as np

PARENT='35368cf8b63240fb98b2894f35498538d99b55e0b47ededaf8f3ffaa81789cd7'
METHOD='cohort_schedule_search_and_certified_exposure_bounds'
SCOPE='synthetic_shared_pharmacy_heterogeneous_response_extension'
Z=1<<18
W=np.array([5,3,3,2,2,1],dtype='i8')


def generate(smoke=False):
    p=26 if smoke else 6144;n=96
    rng=np.random.default_rng(43720261211)
    # Base-two log states are a positive common rescaling of the natural-log
    # objective. The initial cell shares are exact powers of two and sum to one.
    large=rng.integers(0,3,(p,6,1),dtype='i2')
    share=np.where(np.arange(3)[None,None,:]==large,-1,-2).astype('i2')
    base=rng.integers(12,16,(p,1,1),dtype='i2')
    p0=base+share;growth=rng.integers(1,3,(p,6,3),dtype='i2');pinf=p0+growth
    eta=rng.integers(6,24,(p,6,3,3),dtype='i2') # synthetic response units /128.
    vulnerability=rng.integers(0,2,p,dtype='i2')
    threshold=base[:,0,0]*4+rng.integers(1,5,p,dtype='i2') # quarter log-unit target
    d=dict(problem='P0437',case='SMOKE' if smoke else 'H001',patients=p,steps=n,slots_per_day=4,days=n//4,
           drugs=3,cell_types=3,scenarios=6,required_probability_mass=12,probability_weights=W.tolist(),stock_units_per_patient=100,
           dose_resource_weights=[1,2,1],operational_description='Two integral synthetic agents at two meal slots daily; one continuous synthetic infusion with a two-day recovery interval. The shared course-level pharmacy workload is a single pooled constraint.',
           formal_parameters=dict(step=1,volume=1,concentration_retention=['1/2','3/4','1/2'],effect_threshold=['1/4','1/4','1/2'],caps=[5,5,6],rates=[2,3,2],daily_limits=[3,3,3],delayed_slots=2,grid_floor=80,grid_width=2,initial_W=100,W_turnover='1/32',tumor_retention='63/64',response_denominator=128,resistance='exp(-rho[k,q,j])=(126-(k+2*q+3*j)%5)/128',scenario_independent_bigM='max_k Pinf by patient and cell'),
           objective='Minimize sum of terminal type log2 populations in the designated nominal scenario over patients. Multiplication by ln(2) converts the full objective back to the source natural-log units.',
           model_scope=SCOPE,source_difference='Adds shared pharmacy capacity and distinct patient/forecast treatment sensitivities and time resistance. Each patient has one treatment plan for all six scenarios. Local administration, exposure thresholds, delayed grid white-cell model and the original joint operability probability requirement are retained. Synthetic normalized units, no patient records or clinical calibration.',
           seed=43720261211,frozen_parent_sha256=PARENT)
    return d,dict(share=share,P0=p0,Pinf=pinf,eta=eta,susceptibility=vulnerability,surgery_quarters=threshold)




def dimensions(d):
    p,n=d['patients'],d['steps']
    eligible=[t for t in range(n-2) if t%4 in (0,2)]
    return dict(variables=p*(n-2+2*len(eligible)),constraints=p*3*(n-2),patient_specific_effective_dose_actions=p*(n-2+2*len(eligible)),
                counted_rows='Three concentration recurrences on each interior step and patient. No cancer scenarios or grid auxiliaries counted.',
                tumor_state_updates=p*n*3*6,tumor_initial_conditions=p*3*6)


DECAY=(F(1,2),F(3,4),F(1,2));THRESH=(F(1,4),F(1,4),F(1,2))
CAP=(F(5),F(5),F(6));RATE=(2,3,2);DAILY=(3,3,3)
GROWTH=F(63,64)


@lru_cache(maxsize=3)
def kernels(n):
    # exp(-rho*h) is supplied exactly by the synthetic dyadic per-step factors.
    # The rates genuinely differ by observation, cell type and agent.
    return [[[(F(126-(k+2*q+3*j)%5,128)) for j in range(3)] for q in range(3)] for k in range(6)]


def physiology(u,health):
    n=len(u)
    if u.shape!=(n,3) or u.dtype.kind not in 'iu' or np.any(u<0) or np.any(u>RATE):return None
    if any(np.any(u[t,[0,2]]) for t in range(n) if t%4 in (1,3)):return None
    daily=u.reshape(-1,4,3).sum(axis=1)
    if np.any(daily>DAILY):return None
    active=np.flatnonzero(daily[:,1])
    if np.any(np.diff(active)<=2):return None
    C=[F(0)]*3;history=[];E=[];N=F(100);counts=[];grid=[];lowest=F(100)
    for t in range(n+1):
        # Fixed subtype fractions 1/2 and 1/4. Their synthetic lower bounds
        # are 40 and (80+health)/4, so the source grid floor is 80 and both
        # individual subtype constraints amount to N>=80+health.
        if any(not 0<=c<=up for c,up in zip(C,CAP)) or not 80+health<=N<=100:return None
        counts.append(N);lowest=min(lowest,N)
        if t==n:break
        history.append(C);E.append([max(F(),v-b) for v,b in zip(C,THRESH)])
        # Source (13e) sums only over positive bin indices; the zero bin's
        # product is therefore 0. Half-bin ties choose the upper feasible bin.
        idx=int((N-80)/2+F(1,2));grid.append(idx);represent=80+2*idx if idx else 0
        delayed=history[t-2] if t>=2 else [0,0,0]
        drop=sum((represent*c*F(health+1,scale) for c,scale in zip(delayed,(1024,640,896))),F())
        N=N+(100-N)/32-drop;C=[g*c+int(val) for g,c,val in zip(DECAY,C,u[t])]
    return E,dict(min_wbc=str(lowest),positive_bins=len(set(grid)),counts=counts,grid=grid)


@lru_cache(maxsize=8)
def weights(n):
    K=kernels(n);out={}
    for k in range(6):
        for q in range(3):
            for j in range(3):
                rate=K[k][q][j]
                if rate not in out:
                    out[rate]=[GROWTH**(n-t-1)*rate**t for t in range(n)]
    return out


def exposure(u):
    # Postponing conditional/fixed feasibility filtering is permitted for a
    # mathematical bound. A feasible schedule is separately checked in full.
    state=[F()]*3;E=[]
    for act in u:
        E.append([max(F(),v-b) for v,b in zip(state,THRESH)])
        state=[g*c+int(v) for g,c,v in zip(DECAY,state,act)]
    rates=kernels(len(u));ww=weights(len(u))
    integrated={(r,j):sum((w*e[j] for w,e in zip(seq,E)),F())/128 for r,seq in ww.items() for j in range(3)}
    return [[[integrated[rates[k][q][j],j] for j in range(3)] for q in range(3)] for k in range(6)]


def coefficients(d,a):
    f=GROWTH**d['steps'];den=f.denominator;num=f.numerator
    # Group possible integer start/limit pairs and round exact constants outwards.
    limit=a['Pinf'].astype('i8');init=a['P0'].astype('i8')
    dl=np.empty_like(init);du=np.empty_like(init)
    for shift in np.unique(init-limit):
        x=F(int(shift)*num,den)*Z
        dl[init-limit==shift]=x.__floor__();du[init-limit==shift]=x.__ceil__()
    return limit*Z+dl,limit*Z+du


def score(a,constants,u,ids=None):
    h=exposure(u);irange=np.array([[[ (y*Z).__floor__() for y in row] for row in block] for block in h],dtype='i8')
    uppercoef=np.array([[[ (y*Z).__ceil__() for y in row] for row in block] for block in h],dtype='i8')
    selection=slice(None) if ids is None else ids
    eta=a['eta'][selection].astype('i8')
    upper=constants[1][selection]-np.sum(eta*irange[None,:,:,:],axis=-1)
    lower=constants[0][selection]-np.sum(eta*uppercoef[None,:,:,:],axis=-1)
    threshold=(a['surgery_quarters'][selection,None,None].astype('i8')*Z//4+a['share'][selection].astype('i8')*Z)
    admitted=(upper<=threshold).all(axis=2)
    # M in (17g) is scenario-independent. Every relaxed row still has to hold.
    big=a['Pinf'][selection].max(axis=1).astype('i8')[:,None,:]*Z
    ok=((admitted@W)>=12)&(upper<=threshold+big).all(axis=(1,2))
    return upper[:,0].sum(axis=1),ok,admitted,lower[:,0].sum(axis=1)


def resource(u):return int(np.sum(u*np.array([1,2,1])))


def schedules(d,rng,kind=None):
    n=d['steps'];u=np.zeros((n,3),'i2')
    rates=[int(rng.integers(1,6)),int(rng.integers(1,6))] if kind is None else [kind[0],kind[1]]
    for j,rr in zip((0,2),rates):
        for day in range(n//4):
            if rr==0:continue
            if rr<4 and (day+int(j==2))%4>=rr:continue
            v=2 if rr==5 else 1
            u[4*day,j]=v;u[4*day+2,j]=int(rr>=3) if kind is not None else int(rng.integers(0,2))
    step=int(rng.integers(3,8)) if kind is None else kind[2]
    if step:
        first=int(rng.integers(0,step)) if kind is None else 0
        for day in range(first,n//4,step):
            slot=4*day+(int(rng.integers(0,4)) if kind is None else 1)
            u[slot,1]=int(rng.integers(1,4)) if kind is None else 2
    return u


def lower_bound(d,a,constants):
    n=d['steps'];atoms=kernels(n)[0];benefits=[];caps=[]
    # Replace E by C. Each unit at t then earns a separable upper benefit
    # through all future concentration and nominal tumour recurrences. Round
    # coefficients up, relax the local restrictions, retain the shared budget.
    for j in range(3):
        mult=[]
        for q in range(3):
            v=F();seq=[]
            for t in reversed(range(n)):
                seq.append((v*Z).__ceil__())
                v=v*DECAY[j]+GROWTH**(n-1-t)*atoms[q][j]**t/128
            mult.append(seq[::-1])
        ix=np.arange(n);mask=np.ones(n,bool) if j==1 else np.isin(ix%4,[0,2])
        weight=d['dose_resource_weights'][j];ratio=(a['eta'][:,0,:,j].astype('i8')@np.array(mult,'i8'))[:,mask]*(2//weight)
        benefits.append(ratio.ravel());caps.append(weight*RATE[j])
    hist=np.zeros(max(int(v.max()) for v in benefits)+1,'i8')
    for ratio,cap in zip(benefits,caps):np.add.at(hist,ratio,cap)
    left=d['stock_units_per_patient']*d['patients'];gain=0;cut=0
    for v in np.flatnonzero(hist)[::-1]:
        take=min(int(hist[v]),left);left-=take;gain+=int(v)*take
        if not left:cut=int(v);break
    base=int(constants[0][:,0,:].sum());return F(2*base-gain,2*Z),dict(benefit_cutoff_twice_Z=cut,budget_units=d['stock_units_per_patient']*d['patients'],
                                                                         relaxed_benefit_twice_Z=gain,base_lower_Z=base)


def option(d,a,constants,u):
    health=np.array([physiology(u,i) is not None for i in range(2)])
    if not health.any():return None
    val,ok,scenarios,_=score(a,constants,u);ok&=health[a['susceptibility']]
    return dict(u=u,usage=resource(u),cost=val,valid=ok,scenario=tuple(map(int,scenarios.sum(axis=0))))


def initial_options(d,a,constants):
    rng=np.random.default_rng(437);options=[]
    for pair in ((0,0),(1,1),(2,2),(3,1),(1,3),(3,3),(4,2),(2,4),(4,4),(4,5),(5,4),(5,5)):
        for spacing in (0,3,6):
            op=option(d,a,constants,schedules(d,rng,(*pair,spacing)))
            if op is not None and np.any(op['valid']):options.append(op)
    return options


def allocate(d,options,noise=None):
    # Find a capacity-feasible incumbent over the schedules discovered so far.
    p=d['patients'];budget=p*d['stock_units_per_patient'];ids=np.arange(p)
    costs=np.stack([o['cost'] for o in options]);uses=np.array([o['usage'] for o in options],dtype='i8')
    ok=np.stack([o['valid'] for o in options])
    if not ok.any(axis=0).all():return None
    inf=10**16;protected=np.where(ok,costs,inf)
    start=np.argmin(np.where(ok,uses[:,None]*10**9+costs,inf),axis=0)
    left=budget-int(uses[start].sum())
    if left<0:return None
    # Prices locate a good integral allocation. Exact stock checks and a
    # discrete marginal improvement pass build the final individual assignments.
    l,h=0.,float(np.ptp(costs))+1.
    for _ in range(20):
        mid=(l+h)/2;penalty=mid*uses[:,None]
        if noise is not None:penalty=penalty+noise
        pick=np.argmin(protected+penalty,axis=0);rem=budget-int(uses[pick].sum())
        if rem>=0:
            h=mid
            if costs[pick,ids].sum()<costs[start,ids].sum():start=pick;left=rem
        else:l=mid
    for _ in range(3):
        extra=uses[:,None]-uses[start][None,:];gain=costs[start,ids][None,:]-costs
        possible=ok&(gain>0)&(extra>=0)
        ratios=np.where(possible,gain/np.maximum(1,extra),-np.inf)
        picks=ratios.argmax(axis=0);rates=ratios[picks,ids];order=np.argsort(-rates)
        for i in order:
            if rates[i]==-np.inf:break
            spend=int(extra[picks[i],i])
            if spend<=left:left-=spend;start[i]=picks[i]
    return start,int(costs[start,ids].sum())
