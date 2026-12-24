"""P0123. Two separate scopes: the TeX permits intermediate stops to be
skipped, while the released checker enforces equal dwell at every station.
Return only the full-model lower bound as lower_bound. Never promote the
checker-specific all-stop lower bound as a proof about optional stops.
"""
from pathlib import Path
from functools import lru_cache
import itertools,math,sys,json,time,collections
import numpy as np

def timetable(d,shifts,stops=None):
    result=[];S=d['stations']
    for i,shift in enumerate(shifts):
        a=[];b=[];now=d['baseline_arrivals'][i]+int(shift)
        for u in range(S):
            a.append(now)
            if not u or u==S-1 or stops is None or (stops[i]>>(u-1))&1:
                now+=d['dwells'][i]
            b.append(now);now+=d['running_time']
        result.append(dict(id=d['train_order_ids'][i],arrival=a,departure=b))
    return result

def certify(data,tt,DRT,adapt):
    import solver,model_constraints
    d=data['completed_model'];S=d['stations']
    sols=[];obj=0.
    for w,s in enumerate(d['scenarios']):
        sol=solver.evaluate(d,tt,s['passengers'],DRT[w])
        if sol is None:return None
        sol['scenario']=s['id']
        if adapt:
            # Terminal-bound passengers. Bring one consist module from the
            # nearest available upstream stock for every 20-rider threshold.
            available=d['initial_units'].copy()
            forms=[[1]*S for _ in tt]
            for u in range(1,S-1):
                for i,row in enumerate(sol['loads']):
                    wanted=(row[u]+d['capacity']-1)//d['capacity']
                    while forms[i][u]<wanted:
                        v=u
                        while v and not available[v]:v-=1
                        if v:available[v]-=1
                        for j in range(v,S-1):forms[i][j]+=1
            sol['formations']=forms
            sol['operator_cost']=sum((.55+.35*z)*5 for row in forms for z in row[:-1])
            sol['objective']=sol['operator_cost']+.5*sol['passenger_cost']
            sol['inventory']=[]
            for u in range(1,S-1):
                events=collections.Counter()
                for row,t in zip(forms,tt):
                    events[t['arrival'][u]]+=row[u-1]
                    events[t['departure'][u]]-=row[u]
                k=d['initial_units'][u];trace=[]
                for t,v in sorted(events.items()):
                    k+=v;trace.append([t,k])
                sol['inventory'].append(dict(station=u,events=trace))
        obj+=sol['objective']*s['probability'];sols.append(sol)
    cand=dict(timetable=tt,scenario_solutions=sols,objective=obj)
    report=model_constraints.check_solution(data,cand)
    assert report['passed'],report
    return cand

def small(data):
    d=data['completed_model'];S=d['stations'];n=len(d['dwells'])
    assert S==4 and n==3 and d['max_formation']==1
    # Every group boards at station zero. For a fixed timetable and destination,
    # the first pending group takes its first train, or a DRT bus departing
    # strictly earlier. Move a DRT departure to its last included arrival:
    # this improves waiting while preserving its batch in the inventory-free
    # relaxation. Dropping inventories gives a rigorous lower bound.
    def od(groups,v):
        demand=collections.Counter()
        for p in groups:
            assert p['origin']==0
            if p['destination']==v:demand[p['arrival']]+=p['size']
        g=sorted(demand.items())
        @lru_cache(None)
        def best(tr):
            dp=[(math.inf,())]*len(g)+[(0.,())]
            for i in reversed(range(len(g))):
                t=g[i][0];f,ride=next(((b,r)for b,r in tr if b>=t),(math.inf,0))
                z=0;old=0
                for j in range(i,len(g)):
                    if g[j][0]>=f:break
                    at,c=g[j];z+=c;old+=at*c
                    if z>20:break
                    x=dp[j+1]
                    option=(4.5*v+.125*5*v*z+.25*(at*z-old)+x[0],((v,at),)+x[1])
                    if option<dp[i]:dp[i]=option
                if f<math.inf:
                    k=i;cost=0
                    while k<len(g) and g[k][0]<=f:
                        cost+=g[k][1]*(.25*(f-g[k][0])+.125*ride);k+=1
                    dp[i]=min(dp[i],(cost+dp[k][0],dp[k][1]))
            return dp[0]
        return best
    odsolve=[[od(s['passengers'],v)for v in range(1,S)]for s in d['scenarios']]
    allstop=math.inf;lower=math.inf;opts=[]
    for x in itertools.product(*(range(a,b+1)for a,b in d['shift_bounds'])):
        for Z in itertools.product(range(4),repeat=n):
            tt=timetable(d,x,Z)
            if any(b-a<d['headway']for i in range(n-1)for a,b in zip(tt[i]['departure'],tt[i+1]['departure'])):continue
            schedules=[tuple((t['departure'][0],t['arrival'][v]-t['departure'][0])for i,t in enumerate(tt)if v==S-1 or (Z[i]>>(v-1))&1) for v in range(1,S)]
            cost=4.5*n*(S-1);buses=[]
            for sc,s in enumerate(d['scenarios']):
                rr=[f(tr)for f,tr in zip(odsolve[sc],schedules)]
                cost+=s['probability']*sum(v[0]for v in rr)
                buses.append([dict(origin=0,destination=v,departure=t,duration=5*v)for _,r in rr for v,t in r])
            if cost<lower:lower=cost
            if min(Z)==3:
                allstop=min(allstop,cost);opts.append((cost,x,buses))
    ub=math.inf;winner=None
    for cost,x,buses in sorted(opts,key=lambda r:r[0]):
        if cost>=ub:break
        for alt in [buses,[[]for s in d['scenarios']]]:
            cand=certify(data,timetable(d,x),alt,False)
            if cand and cand['objective']<ub:ub=cand['objective'];winner=cand
    assert winner is not None
    return lower,allstop,winner

def train_pair(d,sz,late,prices,i,U):
    # In the all-stop regime every request in cohort i can take only train
    # i or i+1, unless an earlier DRT service is used. Charge optimistically
    # priced DRT and solve the formation DP per scenario and shift pair.
    w=len(d['scenarios']);c=d['capacity']*d['max_formation']
    idx=np.arange(c+1)
    dp=np.full((6,6,w,c+1),np.inf);dp[...,0]=0
    x0=np.arange(6)[:,None,None];x=np.arange(6)[None,:,None]
    for u in range(1,U+1):
        for j in [i-1,i]:
            if j<0 or j>=len(sz):continue
            m=sz[j,:,u-1];a=late[j,:,u-1]
            wait=x+24*(i-j)-a
            catch=(x0<a if j<i else x>=a)
            fr=.25*(wait+20-u)*m
            dr=prices[j,:,u-1]*m
            take=np.where(catch,fr,np.inf);skip=np.where(catch,dr,0.)
            shift=idx-m[:,None]
            shift=np.where(shift<0,c+1,shift)
            ext=np.concatenate((dp,np.full((6,6,w,1),np.inf)),axis=-1)
            nxt=np.take_along_axis(ext,shift[None,None,:,:],axis=-1)+take[...,None]
            dp=np.minimum(nxt,dp+skip[...,None])
        segments=1 if u<U else 21-u
        dp+=1.75*segments*np.maximum(0,(idx+19)//20-1)
    return np.einsum('ijw,w->ij',dp.min(axis=-1),[s['probability'] for s in d['scenarios']])

def optional(d,sz,late,U):
    # For origins 1..U, a non-nominal train can never serve a rider sooner
    # than the next train skipping every prior optional stop. For an earlier
    # DRT departure charge that same wait: positive benefits from sharing a
    # DRT vehicle cannot overlap because the request intervals are disjoint.
    W=np.array([s['probability']for s in d['scenarios']]);ans=0
    u=np.arange(1,U+1);rest=21-u
    patterns=[]
    for mask in range(1<<U):
        stop=np.array([(mask>>j)&1 for j in range(U)],dtype=bool)
        for shift in range(6):
            lag=shift-2*np.cumsum(~stop)
            later=stop.sum()-np.cumsum(stop)
            # Keep all patterns, dropping no admissible passenger choice.
            patterns.append((np.where(stop,lag,-50),later))
    dep=np.array([r[0]for r in patterns])[:,None,:]
    ride=np.array([r[1]for r in patterns])[:,None,:]
    # A priced outside option absorbs delayed trains, DRT and infeasible
    # assignments. Distribute each group's avoidable cost over its segments
    # to strengthen the minimum additional module cost at each segment.
    for m,arr in zip(sz,late):
        outside=.25*(24-2*(u-1)-arr)
        assert np.all(outside>=0) and np.all(m*outside<=4.5*rest+1e-9)
        f=np.where(dep>=arr,.25*(dep-arr+ride),np.inf)
        good=np.maximum(0.,outside-f)
        cost=np.sum(m*(outside-good),axis=-1)
        load=np.cumsum((good>0)*m,axis=-1)
        rates=np.minimum.accumulate(np.where(good>0,good/rest,1.e5),axis=-1)
        sur=np.full_like(rates,np.inf)
        for y in range(1,d['max_formation']+1):
            sur=np.minimum(sur,1.75*(y-1)+rates*np.maximum(0,load-20*y))
        cost+=sur.sum(axis=-1)+sur[:,:,-1]*(20-U)
        ans+=float(np.min(cost@W))
    return ans

def terminal(data,deadline):
    d=data['completed_model'];n=len(d['dwells']);scen=d['scenarios']
    assert d['stations']==22 and d['baseline_arrivals']==list(range(1,n*24,24))
    assert d['headway']<=19 and d['shift_bounds']==[[0,5]]*n
    U=max(p['origin']for s in scen for p in s['passengers'])
    assert 1<=U<=8
    sz=np.zeros((n-1,len(scen),U),dtype=int);late=sz.copy()
    for w,s in enumerate(scen):
        for p in s['passengers']:
            u=p['origin'];i,delta=divmod(p['arrival']-3-7*u,24)
            assert p['destination']==21 and 1<=u<=U and 1<=delta<=3 and 0<=i<n-1 and sz[i,w,u-1]==0
            sz[i,w,u-1]=p['size'];late[i,w,u-1]=delta
    assert np.min(sz)>=1 and np.max(sz)<=13
    legs=21-np.arange(1,U+1);weights=np.array([s['probability']for s in scen])
    baseline=(n*21*4.5+np.sum((sz*legs*.625).sum(axis=(0,2))*weights))
    # DRT prices are a lower cover of even an arbitrary partition of each
    # OD stream into DRT vehicles: at the latest boarding time of any batch
    # only two consecutive cohorts have positive credits after deducting
    # waiting cost. Their sum is <= the fixed cost of one module.
    cap=.25*((legs-1)+29-late)
    prev=np.zeros_like(cap)
    prev[1:]=sz[:-1]*np.maximum(0.,cap[:-1]-.25*(24+late[1:]-late[:-1]))
    prices=np.minimum(cap,(4.5*legs-prev)/sz)
    assert np.min(prices)>=0 and np.all(sz*prices+prev<=4.5*legs+1.e-7)
    full=baseline+optional(d,sz,late,U)
    print('full-model lower',full,'base',baseline,flush=True)
    val=np.zeros(6);paths=[[]for _ in range(6)]
    for i in range(n):
        if time.monotonic()>deadline-30:raise TimeoutError
        V=train_pair(d,sz,late,prices,i,U)+val[:,None]
        paths=[paths[k]+[j]for j,k in enumerate(V.argmin(axis=0))]
        val=V.min(axis=0)
    lower=baseline+min(val);x=paths[val.argmin()]
    print('all-stop lower',lower,'shifts',x,flush=True)
    assert full<=lower+1e-5
    winner=None
    for y in (x,[3]*(n-1)+[0]):
        cand=certify(data,timetable(d,y),[[]for s in scen],True)
        if cand and (winner is None or cand['objective']<winner['objective']):winner=cand
        if winner and abs(winner['objective']-lower)<1e-6:break
    assert winner is not None
    return full,lower,winner

def main():
    name,src,dest,budget=sys.argv[1:]
    assert name.startswith('P0123-')
    deadline=time.monotonic()+float(budget)-4
    data=json.loads(Path(src).read_bytes());d=data['completed_model']
    assert all(v==2 for v in d['dwells']) and d['running_time']==5 and d['capacity']==20
    assert (d['value_time'],d['zeta_pa'],d['zeta_op'],d['wait_weight'],d['ride_weight'])==(.25,.5,1.,2,1)
    assert abs(sum(s['probability']for s in d['scenarios'])-1.)<1e-10
    assert min(s['probability']for s in d['scenarios'])>=0
    if d['stations']==4:full,stop,cand=small(data)
    else:full,stop,cand=terminal(data,deadline)
    val=cand['objective']
    assert full<=val+1.e-6 and stop<=val+1.e-6
    Path('candidate.json').write_text(json.dumps(cand,allow_nan=False))
    print('full model',full,'all-stop only',stop,'replay',val,flush=True)
    result=dict(lower_bound=full-1e-6,upper_bound=val,all_stop_only_lower=stop-1.e-6,
        method='Optional-stop lower relaxation and independently checked all-stop upper plan. Additional all_stop_only_lower is restricted to checker dwell equalities; do not promote it to full-model proof.')
    if abs(full-val)<1e-9:result.update(lower_bound=val,exact_equality=True)
    Path(dest).write_text(json.dumps(result,allow_nan=False))
if __name__=='__main__':main()

