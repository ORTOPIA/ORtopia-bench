"""P0110 short horizon. Exact trip graph after provably safe pruning.
The old feasible value is only a search cutoff. No timetable or passenger
assignment is read from a prior answer.
"""
from bisect import bisect_right
from functools import lru_cache
import itertools,json,math,time
import numpy as np

def solve(B,old,deadline):
    n=B.n;N=B.N;W=B.wp;D=B.dp;V=B.vp;S=B.scale
    assert n==20 and B.fleet==8 and B.lmax==8 and N*11<7*600 and B.cap*5<600
    ceiling=(old.numerator*S+old.denominator-1)//old.denominator
    L=B.start+1;U=B.horizon-60;grid=np.arange(L,U+1);T=len(grid)
    E=np.sort(np.array(B.ready))
    # Relaxed cumulative service and waiting. With count k' served, every
    # one of these riders had effective release <= t + 11*(k'-k) ticks:
    # prior buses departed >=7 minutes earlier with <7 minutes extra.
    # Assign the earliest k' releases to the prefix. For every suffix the
    # sorted remaining effective releases can only increase, so the sum
    # of (t-release)_+ on the sorted suffix is a lower bound. For a fixed
    # count, trip time and prefix count, the bound needs no OD decisions.
    q=np.maximum(600*grid[:,None]-E[None,:],0)
    P=np.concatenate([np.zeros((T,1),dtype='i8'),np.cumsum(q,axis=1)],axis=1)*W
    prev=np.arange(1,N+1)-np.maximum(0,E[None,:]-600*grid[:,None]+10)//11
    prev=np.concatenate([np.zeros((T,1),dtype='i8'),prev],axis=1)
    idx=np.where(prev<0,N+1,prev)
    def suffix(mult):
        INF=10**15
        tables=[None]*(n+1)
        A=np.full((T,N+1),INF,dtype='i8')
        A[:,N]=grid*mult
        tables[n]=A
        for r in reversed(range(n)):
            cost=np.full((T,N+2),INF,dtype='i8')
            np.minimum.at(cost,(np.arange(T)[:,None],idx),A+P)
            cur=np.minimum.accumulate(cost[:,N::-1],axis=1)[:,::-1]-P
            later=np.minimum.accumulate(cur[::-1],axis=0)[::-1]
            A=np.full((T,N+1),INF,dtype='i8')
            A[:-7]=later[7:]
            tables[r]=A
        return tables
    Q0=suffix(0);Q1=suffix(D)
    bounds=[(D*(B.span(m)-6*(n-1))-(n-m)*V,-6*D*(n-1)-(n-m)*V)for m in range(1,9)]
    def floor(a,b):return min(max(a+u,b+v)for u,v in bounds)
    broad=min(u for u,v in bounds)
    absolute=min(floor(int(Q0[1][t,0]),int(Q1[1][t,0])-D*(L+t))for t in range(T))
    # A universal relaxation allowing all n trips, with all service at
    # zero extra time. Q0[0] starts at L+7 so use an explicit first trip.
    mat=np.where(idx<=N,Q0[1]+P,10**15)
    mat1=np.where(idx<=N,Q1[1]+P-D*grid[:,None],10**15)
    absolute=floor(int(mat.min()),int(mat1.min()))
    print('projection',absolute/S,'ceiling',ceiling/S,flush=True)
    safe=min(ceiling,absolute)
    def fallback(note,bound=safe):
        print('fallback',note,bound/S,flush=True)
        return bound,None,None

    def exact(t,el):
        # All fixed points of closure after cumulative arrival/dwell.
        by=[[]for _ in range(20)]
        for k in el:by[B.ori[k]].append(k)
        by=[sorted(a,key=B.rank.__getitem__) for a in by]
        def gen(j,extra,on,wait,off,rows):
            if j==20:
                assert not on
                yield ((),tuple(off),wait,tuple(rows))
                return
            left=[k for k in on if B.end[k]==j];sit=[k for k in on if B.end[k]!=j]
            available=B.cap-len(sit)
            for b in range(0,min(available,len(by[j]))+1):
                inc=max(5*b,6*len(left))
                A=extra if j else -inc;C=extra+inc if j else 0
                take=[k for k in by[j]if B.ready[k]<=600*t+C][:available]
                if len(take)!=b:continue
                cost=sum(C-B.ready[k]for k in take)
                yield from gen(j+1,C,sit+take,wait+cost,off+[(A,C)],rows+[(take,left,len(sit)+b)])
        return gen(0,0,[],0,[],[])

    Elist=E.tolist()
    masks=[0]
    for k in B.ord:masks.append(masks[-1]|(1<<k))
    def members(m):
        while m:
            b=m&-m;yield b.bit_length()-1;m-=b
    @lru_cache(100000)
    def events(t,served):
        # Monotone descending envelope also handles multiple fixed points:
        # all boarders lie in the greatest self-consistent ready set.
        count=N-served.bit_count()
        while True:
            m=masks[bisect_right(Elist,t*600+11*count)]&~served
            size=m.bit_count()
            if size==count:break
            count=size
        el=tuple(members(m))
        options=[B.trip(el)]if size<28 or not size or max(B.ready[k]for k in el)<=600*t else exact(t,el)
        data=[]
        for rec in options:
            _,off,wt,rows=rec
            if (t-B.start-1)*600+off[0][0]<0 or 600*(t+60)+off[-1][1]>600*B.horizon:continue
            use=sum(1<<k for x,y,z in rows for k in x)
            wait=wt+600*t*use.bit_count()
            data.append((served|use,off,W*wait,rec))
        return data
    @lru_cache(150000)
    def gap(a,b):return B.gap(a,b)
    layers=[];root=(None,0,())
    active={root:(0,0)}
    total=0
    # A pair of directional scores per state is enough for all admissible
    # pruning, independent of how the prefix fleet is later connected.
    for step in range(1,n+1):
        edges=[];nxt={}
        for state,(a,b) in active.items():
            last,mask,profile=state;k=mask.bit_count()
            first=L if last is None else last+7
            if time.monotonic()>deadline-30 or total+len(edges)>350000:
                return fallback('graph resource guard')
            for t in range(first,U-7*(n-step)+1):
                pos=t-L
                # Every rider with effective release <=t who remains after
                # the previous departure waits at least until t, even when
                # left behind. Earlier releases may have been deferred.
                unavoidable=int(P[pos,N]-P[pos,k])
                if a+unavoidable+broad>ceiling:break
                if step==1 and int(mat[pos].min())+broad>ceiling:continue
                if step==1 and int(mat1[pos].min())+bounds[0][1]>ceiling:continue
                for new,off,delta,rec in events(t,mask):
                    count=new.bit_count()
                    if last is not None and t-last<gap(profile,off):continue
                    a1=a+delta;b1=(b if last is not None else -D*t)+delta
                    test=floor(a1+int(Q0[step][pos,count]),b1+int(Q1[step][pos,count]))
                    if test>ceiling:continue
                    dest=(t,new,off)
                    if dest in nxt:
                        u,v=nxt[dest];nxt[dest]=(min(a1,u),min(b1,v))
                    else:nxt[dest]=(a1,b1)
                    edges.append((state,dest,delta,rec))
        total+=len(edges)
        print('layer',step,'states',len(nxt),'arcs',len(edges),'total',total,flush=True)
        if not nxt:return fallback('no schedules below ceiling',ceiling)
        active=nxt;layers.append(edges)
    # Trim unreachable suffixes.
    finish=set(active)
    for r in reversed(range(n)):
        layers[r]=[e for e in layers[r]if e[1] in finish]
        finish={e[0]for e in layers[r]}
    print('trimmed arcs',sum(map(len,layers)),flush=True)
    if time.monotonic()>deadline-15:return fallback('no MILP time')
    import gurobipy as gp
    G=gp.GRB;M=gp.Model('queue_timetable')
    M.Params.Threads=1;M.Params.DisplayInterval=20;M.Params.MIPGap=1e-7;M.Params.FeasibilityTol=1e-8
    M.Params.IntFeasTol=1e-8;M.Params.Seed=110
    M.ModelSense=G.MINIMIZE
    active={root:1}
    bytime={};byrange={};X=[]
    for i,edges in enumerate(layers):
        new={};origin={}
        xs=M.addVars(len(edges),vtype=G.BINARY)
        X.append(xs)
        for j,(u,v,c,r) in enumerate(edges):
            t,_,off=v;x=xs[j]
            new.setdefault(v,[]).append(x);origin.setdefault(u,[]).append(x)
            bytime.setdefault(t,[]).append(x)
            a,b=off[-1]
            first=t+62+(a+599)//600
            last=t+67+a//600
            byrange.setdefault((t,first,last),[]).append(x)
            x.Obj=(c+(D*(t-u[0]-6)if i else 0))/W
        for u,y in active.items():M.addConstr(gp.quicksum(origin[u])==y)
        active={v:gp.quicksum(z)for v,z in new.items()}
    times=sorted(bytime)
    at=M.addVars(times,ub=1.)
    for t in times:M.addConstr(at[t]==gp.quicksum(bytime[t]))
    link=[]
    for (t,first,last),which in byrange.items():
        targets=[at[j]for j in range(first,last+1)if j in at]
        if targets:
            y=M.addVar(ub=1.,obj=-V/W);link.append(y)
            M.addConstr(y<=gp.quicksum(which));M.addConstr(y<=gp.quicksum(targets))
    links=gp.quicksum(link)
    # Legal successors are unique in either direction: the 5-min layover
    # width is smaller than both inter-start and terminal-arrival spacing.
    M.addConstr(links>=n-B.fleet)
    for t in times:
        M.addConstr(gp.quicksum(at[j]for j in range(t,t+7)if j in at)<=1)
        M.addConstr(gp.quicksum(at[j]for j in range(t,t+62)if j in at)+links<=n)
    M.Params.TimeLimit=max(.1,deadline-time.monotonic()-7)
    M.optimize()
    if M.Status==G.INFEASIBLE:return fallback('exhausted below ceiling',ceiling)
    if M.Status not in (G.OPTIMAL,G.TIME_LIMIT,G.NODE_LIMIT,G.ITERATION_LIMIT,G.WORK_LIMIT,G.SUBOPTIMAL):
        return fallback('native status '+str(M.Status))
    bound=safe
    if math.isfinite(M.ObjBound) and M.Status!=G.SUBOPTIMAL:
        bound=max(safe,min(ceiling,math.floor((M.ObjBound-.01)*W)))
    if not M.SolCount:return fallback('no incumbent',bound)
    cars=0;plan=[]
    for step,x in enumerate(X):
        z=[k for k in x if x[k].X>.5]
        assert len(z)==1
        u,v,c,rec=layers[step][z[0]]
        t=v[0];pred=[]
        for j,(start,car,oldrec) in enumerate(plan):
            a,b=oldrec[1][-1]
            if 62*600+a<=600*(t-start)<=67*600+a:pred.append(j)
        if pred:
            assert len(pred)==1
            car=(plan[pred[0]][1][0],pred[0]+1)
        else:
            cars+=1;car=(cars,None)
        plan.append((t,car,rec))
    ub,ans=B.candidate(plan)
    assert ub>=bound
    if M.Status==G.OPTIMAL and abs(ub/W-M.ObjBound)<1e-5 and ub<=ceiling:bound=ub
    return bound,ub,ans

