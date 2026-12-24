import os,sys,time,json,math,hashlib
from pathlib import Path
import numpy as np
from numba import njit


@njit
def benefit(cum,active,i,t):
    # Marginal cost if visit t is absent, relative to present. Previous
    # pickups with p < pickup+6 <= t return at t instead of q. Newly
    # collected samples, from p through t-1, return after t+6 rather
    # than after q+6. The T+7 sentinel includes terminal holding.
    T=active.shape[1]
    p=max(0,t-1)
    while p>0 and not active[i,p]:p-=1
    q=t+1
    while q<T and not active[i,q]:q+=1
    if q>=T:q=T+7
    left=max(p-6,0)
    while left>0 and not active[i,left]:left-=1
    right=max(t-6,0)
    while right>0 and not active[i,right]:right-=1
    r=t+6
    while r<T and not active[i,r]:r+=1
    if r>=T:r=T+7
    s=q+6
    while s<T and not active[i,s]:s+=1
    if s>=T:s=T+7
    return (cum[i,right]-cum[i,left])*(q-t)+(cum[i,t]-cum[i,p])*(s-r)


@njit
def length(r,D):
    s=0;p=0
    for k in range(1,r[0]+1):
        j=r[k];s+=D[p,j];p=j
    return s+D[p,0]


@njit
def remove(r,a):
    for j in range(a,r[0]):r[j]=r[j+1]
    r[0]-=1


@njit
def insert(r,i,D):
    win=10**8;pos=0;last=0
    for j in range(1,r[0]+2):
        nxt=r[j] if j<=r[0] else 0
        d=D[last,i]+D[i,nxt]-D[last,nxt]
        if d<win:win=d;pos=j
        last=nxt
    for j in range(r[0],pos-1,-1):r[j+1]=r[j]
    r[pos]=i
    r[0]+=1


@njit
def sweep(seq,active,cum,D,capacity,count,limit,seed,steps,heat,cool):
    np.random.seed(seed)
    n,T=active.shape
    win=0;gain=0
    best=seq.copy()
    tmp=np.empty(seq.shape[2],np.int64)
    alt=np.empty(seq.shape[2],np.int64)
    temperature=heat
    typ=0
    for it in range(steps):
        if it%2048==0:
            temperature=heat*(cool/heat)**(it/steps)
        t=np.random.randint(T)
        a=np.random.randint(count[t])
        ap=seq[t,a]
        num=ap[0]
        mode=np.random.randint(100)
        prev=length(ap,D)
        aa=1+np.random.randint(num) if num else 0
        old=ap[aa] if num else 0
        tmp[:]=ap
        cost=0;change=0
        if mode<13: # reorder
            if num<2:continue
            j=1+np.random.randint(num)
            if j==aa:continue
            l=min(j,aa);r=max(j,aa)
            while l<r:
                tmp[l],tmp[r]=tmp[r],tmp[l];l+=1;r-=1
            delta=length(tmp,D)-prev
            if prev+delta>limit[t]:continue
            if delta<=0 or np.random.random()<math.exp(-delta/(2+20*temperature)):
                ap[:]=tmp
            continue
        if mode<35 and count[t]>=2: # transfer or exchange across couriers
            if not num:continue
            b=np.random.randint(count[t])
            if a==b:continue
            bp=seq[t,b];alt[:]=bp
            remove(tmp,aa)
            if bp[0]==capacity[t] or (bp[0] and np.random.random()<.72):
                bb=1+np.random.randint(bp[0])
                other=bp[bb]
                remove(alt,bb);insert(tmp,other,D)
            insert(alt,old,D)
            x=length(tmp,D);y=length(alt,D)
            if max(x,y)>limit[t]:continue
            delta=x+y-prev-length(bp,D)
            if delta<=0 or np.random.random()<math.exp(-delta/(1+14*temperature)):
                ap[:]=tmp;bp[:]=alt
            continue
        if mode<48 and num: # two-date exchange between nearly periodic rosters
            u=t+np.random.randint(1,10)*(1 if np.random.random()<.5 else -1)
            if u<0 or u>=T or active[old,u]:continue
            b=np.random.randint(count[u]);bp=seq[u,b]
            if bp[0]==0:continue
            bb=1+np.random.randint(bp[0]);other=bp[bb]
            if active[other,t]:continue
            alt[:]=bp;remove(tmp,aa);remove(alt,bb)
            insert(tmp,other,D);insert(alt,old,D)
            x=length(tmp,D);y=length(alt,D)
            if x>limit[t] or y>limit[u]:continue
            diff=benefit(cum,active,other,t)-benefit(cum,active,old,t)
            active[other,t]=1;active[old,t]=0
            diff+=benefit(cum,active,old,u)-benefit(cum,active,other,u)
            if diff<0 and np.random.random()>=math.exp(diff/temperature):
                active[other,t]=0;active[old,t]=1
                continue
            active[other,u]=0;active[old,u]=1
            ap[:]=tmp;bp[:]=alt
            gain+=diff
        else:
            item=np.random.randint(1,n)
            # Try a few alternative unserved sites to avoid wasting weekday iterations.
            for _ in range(5):
                if not active[item,t]:break
                item=np.random.randint(1,n)
            drop=(mode>=97 and num>0)
            if not drop and active[item,t]:continue
            if num and (drop or num==capacity[t] or np.random.random()<.55):
                remove(tmp,aa)
            else:old=0
            if not drop:insert(tmp,item,D)
            else:item=0
            cand=length(tmp,D)
            if cand>limit[t]:continue
            diff=0
            if old:diff-=benefit(cum,active,old,t)
            if item:diff+=benefit(cum,active,item,t)
            adj=diff-.004*(cand-prev)+.06*((item!=0)-(old!=0))
            if adj<0 and np.random.random()>=math.exp(adj/temperature):continue
            if item:active[item,t]=1
            if old:active[old,t]=0
            ap[:]=tmp
            gain+=diff
        if gain>win:
            win=gain;best[:]=seq
    return win,best


def replay(c,plan):
    n=c['lab_index'];T=len(c['days']);D=np.asarray(c['distance_km'],np.int64)
    rules=[c['day_type'][k]for _,k in c['days']]
    total=km=first=baseline=0
    previous=np.zeros((n,8),np.int64);stock=previous[:,:7].copy()
    assert len(plan)==T
    for t,r in enumerate(plan):
        z=rules[t];assert 0<len(r)<=z['c']
        reached={0};where=D[0].copy()
        for row in r:
            assert 1<=len(row)<=z['H'] and (n not in row or row==[n])
            prev=0;cost=0
            for j in row:
                assert type(j)is int and 0<j<=n and j not in reached
                reached.add(j);cost+=int(D[prev,j]);where[j]=cost;prev=j
            cost+=int(D[prev,0])
            assert cost<=z['R_km']
            km+=cost
            if t<7:first+=cost
        assert np.all(where>=D[0]) and np.all(where+D[0]<=z['R_km'])
        assert np.all(where[None,1:]-where[1:,None]>=D[1:,1:]-z['R_km'])
        visits=np.array([j in reached for j in range(n)])
        f=np.column_stack((z['u'],stock[:,0]*visits,previous[:,1],stock[:,2]*(n in reached),previous[:,3],stock[:,4]*(n in reached),previous[:,5],stock[:,6]*visits))
        stock+=f[:,:7]-f[:,1:]
        previous=f
        assert stock.min()>=0 and stock.max()<=c['M']
        total+=int(stock.sum())*(8 if t==T-1 else 1)
        baseline+=sum(z['u'])*(min(7,T-t)+7*int(T-t<=7))
    assert km<=c['budget_km'] and first<=c['first_week_budget_km']
    return dict(lower_bound=baseline/T,upper_bound=total/T,numerator=total,mileage=km,routes=plan,
                method='Exact next-return marginal costs with joint courier and multi-day roster search')


def search(p,sol,deadline,publish,steps=16000000,cycles=1500):
    T=len(p['days']);n=p['lab_index'];D=np.array(p['distance_km'],np.int64)
    assert p['processing_lags_days']=={'3':1,'5':1,'7':1}
    rules=[p['day_type'][k]for _,k in p['days']]
    cap,count,lim=(np.array([z[key]for z in rules])for key in ('H','c','R_km'))
    count-=1
    assert np.all(count>=1)
    budget=count*lim+D[0,n]+D[n,0]
    assert budget.sum()<=p['budget_km'] and budget[:7].sum()<=p['first_week_budget_km']
    best=replay(p,sol['routes']);publish(best)
    seq=np.zeros((T,count.max(),cap.max()+1),np.int64)
    for t,day in enumerate(best['routes']):
        assert [n]in day
        for a,r in enumerate(z for z in day if z!=[n]):
            seq[t,a,0]=len(r);seq[t,a,1:1+len(r)]=r
    cum=np.c_[np.zeros(n,np.int64),np.cumsum(np.array([z['u']for z in rules]).T,axis=1)]
    for it in range(cycles):
        if time.time()>deadline-12:break
        active=np.zeros((n,T),np.int8)
        for t in range(T):
            for r in seq[t]:active[r[1:1+r[0]],t]=1
        now=time.time()
        heat=[.32,.17,.06,.1,.5,.25,.8,.07][it%8]
        gain,trialseq=sweep(seq.copy(),active,cum,D,cap,count,lim,801234+it,steps,heat,.018)
        plan=[[[n]]+[r[1:r[0]+1].tolist()for r in day if r[0]]for day in trialseq]
        trial=replay(p,plan)
        print('visit search',it,trial['numerator'],gain,'seconds',time.time()-now,flush=True)
        assert trial['numerator']==best['numerator']-gain
        if trial['numerator']<best['numerator']:
            best=trial;seq=trialseq
            publish(best)
        if time.time()>deadline-2*(time.time()-now)-6:break
    return best


