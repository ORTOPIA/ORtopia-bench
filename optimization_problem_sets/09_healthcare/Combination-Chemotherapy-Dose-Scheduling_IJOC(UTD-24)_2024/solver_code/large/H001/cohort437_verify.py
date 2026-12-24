"""Forward, exact-rational replay of (10), (13), (17) on a synthetic schedule portfolio."""
from fractions import Fraction as F
import numpy as np


def forward(u,health):
    u=np.asarray(u);n=len(u)
    if u.dtype.kind not in 'iu' or u.shape!=(n,3) or n%4:raise ValueError('Synthetic input format')
    cs=[F()]*3;past=[];w=F(100);levels=[];minimum=w
    actions=np.asarray(u,dtype='i8')
    if np.any(actions<0) or np.any(actions>np.array([2,3,2])) or np.any(actions[1::2,[0,2]]):raise ValueError('Meal or rate row')
    daily=actions.reshape(-1,4,3).sum(axis=1)
    if np.any(daily>3):raise ValueError('Daily caps')
    for day in range(len(daily)):
        if np.count_nonzero(daily[day:day+3,1])>1:raise ValueError('Recovery-day window')
    result={}
    for k in range(6):
        for q in range(3):
            for j in range(3):result[(F(126-(k+2*q+3*j)%5,128),j)]=F()
    for t in range(n+1):
        if not F(40)<=w/2 or not F(80+health,4)<=w/4 or w>100:raise ValueError('Cell thresholds')
        if any(not 0<=c<=b for c,b in zip(cs,(5,5,6))):raise ValueError('Concentration caps')
        minimum=min(minimum,w);past.append(tuple(cs))
        e=[max(F(),c-th) for c,th in zip(cs,(F(1,4),F(1,4),F(1,2)))]
        for j,index in enumerate((int(cs[0]>F(1,4)),int(cs[1]>F(1,4)),int(cs[2]>F(1,2)))):
            cap=(5,5,6)[j];threshold=(F(1,4),F(1,4),F(1,2))[j]
            if not (0<=e[j] and e[j]>=cs[j]-threshold and e[j]<=cap*index and e[j]<=cs[j]-threshold+cap*(1-index)):
                raise ValueError('Threshold big-M rows')
        if t==n:break
        for key,last in result.items():
            rate,j=key;result[key]=F(63,64)*last+rate**t*e[j]/128
        toxic=F()
        if t>=2:
            # Pick the largest allowed bin at a half-width tie. Rebuild every
            # nonzero product from its implied original linearized V value.
            allowed=[k for k in range(11) if abs(w-(80+2*k))<=1]
            if not allowed:raise ValueError('No eligible one-hot bin')
            k=max(allowed);levels.append(k)
            for j,den in enumerate((1024,640,896)):
                old=past[t-2][j];v=old if k>0 else F()
                if k>0 and not 0<=v<=(5,5,6)[j]:raise ValueError('Product linearization')
                toxic+=(80+2*k)*v*F(1+health,den)
        w+=F(100-w,32)-toxic
        cs=[F(1,2)*cs[0]+int(u[t,0]),F(3,4)*cs[1]+int(u[t,1]),F(1,2)*cs[2]+int(u[t,2])]
    return result,minimum,len(set(levels))


def portfolio(d,a,options,pick):
    if pick.dtype.kind not in 'iu' or pick.shape!=(d['patients'],) or pick.min()<0 or pick.max()>=len(options):raise ValueError('Assignment shape')
    mass=np.array([5,3,3,2,2,1]);z=1<<26;f=F(63,64)**d['steps'];objective=F();resource=0;cut=0;success=[];healthmin=F(100);bins=0
    for ix in np.unique(pick):
        u=options[ix];ids=np.flatnonzero(pick==ix);resource+=int((u.astype('i8')*np.array([1,2,1])).sum())*len(ids)
        response=None
        for health in np.unique(a['susceptibility'][ids]):
            response,m,b=forward(u,int(health));healthmin=min(m,healthmin);bins=max(b,bins)
        # Family-specific forward recurrence gives the transfer matrix at the
        # terminal step. The growth term below solves the homogeneous initial
        # condition. No code or elimination coefficients from the search are used.
        total=a['Pinf'][ids].astype('i8');delta=a['P0'][ids]-a['Pinf'][ids]
        upper=total*z;nominal_eta=a['eta'][ids,0].sum(axis=0,dtype='i8')
        for difference in np.unique(delta):upper[delta==difference]+=(f*int(difference)*z).__ceil__()
        objective+=int(total[:,0].sum())+f*int(delta[:,0].sum())
        for k in range(6):
            for q in range(3):
                for j in range(3):
                    b=response[(F(126-(k+2*q+3*j)%5,128),j)]
                    upper[:,k,q]-=int((b*z).__floor__())*a['eta'][ids,k,q,j].astype('i8')
                    if k==0:objective-=b*int(nominal_eta[q,j])
        target=a['surgery_quarters'][ids,None,None].astype('i8')*(z//4)+a['share'][ids].astype('i8')*z
        good=(upper<=target).all(axis=2);weights=good@mass
        if np.any(weights<12) or np.any(upper>target+total.max(axis=1)[:,None,:]*z):raise ValueError('Surgery joint chance rows')
        success.extend(map(int,weights));cut+=int(np.count_nonzero(~good))
    if resource>d['patients']*d['stock_units_per_patient']:raise ValueError('Pharmacy work capacity')
    return objective,dict(resource_used=resource,resource_capacity=d['patients']*d['stock_units_per_patient'],chance_missed_scenarios=cut,
                          smallest_probability_numerator=min(success),at_probability_threshold=success.count(12),denominator=16,
                          minimum_normalized_WBC=str(healthmin),max_distinct_WBC_bins=bins,assigned_schedules=len(set(map(int,pick))))
