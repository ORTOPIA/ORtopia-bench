import json,math
from pathlib import Path
from fractions import Fraction as F
from time import perf_counter
c=json.loads(Path('instance.json').read_bytes())
def write(name,a):Path(name).write_text(json.dumps(a,allow_nan=False))
def emit(lo,hi,method,**d):
    assert lo<=hi and math.isfinite(lo) and math.isfinite(hi)
    write('solution.json',dict(lower_bound=lo,upper_bound=hi,method=method,**d))

import gzip,hashlib,numpy as np,time,os
raw=gzip.decompress(Path('training.npy.gz').read_bytes())
assert hashlib.sha256(raw).hexdigest()==c['training_sha256']
import io
A=np.load(io.BytesIO(raw),allow_pickle=False).T.copy()
x=np.asarray(json.loads(Path('seed.json').read_bytes()),np.int64)
m,n=A.shape;h,res=divmod(n,10);target=10*n*c['theta_units']
assert (n,m)==(c['N'],c['I'])and c['epsilon_denominator']==10 and c['epsilon_numerator']==1
def risk(y):
    a=np.partition(y,h)[:h+1].astype(np.int64);a=np.maximum(a,0)
    return int(10*a[:h].sum()+res*a[h]),int(a[h])
def save():
    u=np.min(x[:,None]-A,axis=0)
    mass,g=risk(u);assert mass>=target and x.min()>=0 and x.max()<=c['B_units']
    write('solution.json',dict(lower_bound=None,upper_bound=int(x.sum()),method='exact lower-tail risk and coordinated meter recentering',x_units=x.tolist(),gamma_units=g,mass=mass))

import hashlib
def prior_candidates():
    for step in ('3','2.5','2','1'):
        root=Path(os.environ['OR_ROOT'])/'runs'/(os.environ['PID']+'-real_'+step)
        f=root/'result.json'
        if not f.is_file(): continue
        r=json.loads(f.read_bytes())
        if r.get('instance_sha256')!=os.environ['REAL_SHA']:continue
        for sol in root.glob('real-*/case/solution.json'):
            if r.get('decisions',{}).get('sha256')!=hashlib.sha256(sol.read_bytes()).hexdigest():continue
            yield json.loads(sol.read_bytes())

for prev in prior_candidates():
    y=np.asarray(prev.get('x_units',[]),dtype=np.int64)
    if y.shape==x.shape and y.min()>=0 and y.max()<=c['B_units'] and y.sum()<x.sum():
        if risk(np.min(y[:,None]-A,axis=0))[0]>=target:x=y.copy()
save();rng=np.random.default_rng(360440);deadline=min(float(os.environ['DEADLINE'])-5,time.time()+280)
for it in range(8):
    mode=np.argsort(-x) if it==0 else rng.permutation(m)
    suffix=np.empty((m+1,n),np.int32);suffix[-1]=10**9
    for k in reversed(range(m)):suffix[k]=np.minimum(suffix[k+1],x[mode[k]]-A[mode[k]])
    prefix=np.full(n,10**9,dtype=np.int32);common=0
    for k,i in enumerate(mode):
        if time.time()>deadline:break
        other=np.minimum(prefix,suffix[k+1])
        raw0=x[i];chosen=0;gain=0;offset=common
        for delta in [z*t for z in (1,3,12,38,173,563,1613,8521,31157,62501) for t in (-1,1)]:
            u=raw0+delta
            v=np.partition(np.minimum(other,u-A[i]),h)[:h+1].astype(np.int64)
            def mass(t):return int(10*np.maximum(v[:h]-t,0).sum()+res*max(0,v[h]-t))
            lo=common+(delta+gain)//m+1;hi=min(x.min(),u,int(v[-1]))
            if lo>hi or mass(lo)<target:continue
            while lo<hi:
                z=(lo+hi+1)//2
                if mass(z)>=target:lo=z
                else:hi=z-1
            if (lo-common)*m-delta>gain:
                chosen=delta;offset=lo;gain=(offset-common)*m-delta
        common=offset;x[i]+=chosen;prefix=np.minimum(prefix,x[i]-A[i])
    x-=common;save()
    if time.time()>deadline:break

# Lagrangian covering frontiers, evaluated with integer max flows.
# Let q_j be the j-th smallest positive-part distance, j=0..floor(.1N).
# Whenever q_j>0, reducing ALL capacities by q_j leaves at most j samples
# uncovered. For any nonnegative lambda, the min cut LB in the closure
# network satisfies sum(x)-m*q_j >= LB-lambda*j. When q_j==0 use zero.
# Integrate the resulting pointwise upper bounds on the lower-tail mass.
from scipy.sparse.csgraph import maximum_flow,breadth_first_order
from scipy.sparse import csr_matrix
import gc

def certify():
    global x
    scale=100
    p=np.partition(A,n-1-h,axis=1)
    base=p[:,n-1-h].astype(np.int64)
    hi=p[:,-1].astype(np.int64)
    del p
    # A finite threshold mesh weakens but never invalidates the bound:
    # every represented threshold is rounded DOWN from the sample value.
    mesh=1200
    rows=[];cols=[];cost=[];levels=[];start=n+1
    for i in range(m):
        ids=np.flatnonzero(A[i]>=base[i]+mesh)
        t,where=np.unique((A[i,ids]-base[i])//mesh,return_inverse=True)
        where=np.asarray(where).reshape(-1)
        K=len(t)
        if K:
            seq=np.arange(start,start+K,dtype=np.int32)
            rows.extend((ids.astype(np.int32)+1,seq[1:],seq))
            cols.extend((seq[where],seq[:-1],np.full(K,-1,np.int32)))
            cost.extend((np.full(len(ids),10**8,np.int32),np.full(K-1,10**8,np.int32),
                         np.diff(np.r_[0,t]).astype(np.int32)*(mesh//scale)))
            levels.append((i,seq,t))
            start+=K
    # source -> sample -> meter threshold -> lower thresholds and sink
    rows.append(np.zeros(n,np.int32));cols.append(np.arange(1,n+1,dtype=np.int32))
    cost.append(np.ones(n,np.int32))
    I=np.concatenate(rows);J=np.concatenate(cols);V=np.concatenate(cost)
    J[J==-1]=start
    G=csr_matrix((V,(I,J)),shape=(start+1,start+1),dtype=np.int32)
    del rows,cols,cost,I,J,V
    assert G.indptr[1]==n and np.all(G.indices[:n]==np.arange(1,n+1))
    print('integer flow mesh',G.shape,G.nnz,flush=True)
    keep=[];frontiers=[];pricegrid=[49,51,53,55,58,60,63,67,72,78,84,91,100,110,120,140,165,210,300,450,40,35,30]
    bound=np.zeros(h+1,np.int64);best=int(x.sum())
    deadline=min(time.time()+910,float(os.environ['DEADLINE'])-160.)
    def publish():
        u=np.min(x[:,None]-A,axis=0)
        mass,g=risk(u)
        assert mass>=target and x.min()>=0 and x.max()<=c['B_units']
        def feasible(v):
            z=np.maximum(0,v-bound)
            return int(10*z[:h].sum()+res*z[h])>=target*m
        lo=0;ub=best
        assert feasible(ub)
        while lo<ub:
            y=(lo+ub)//2
            if feasible(y):ub=y
            else:lo=y+1
        out=dict(lower_bound=int(lo),upper_bound=best,method='Parametric coverage min cuts, joint scenario-restricted CVaR LP and exact integer risk replay',x_units=x.tolist(),gamma_units=g,mass=mass,cover_prices=keep)
        Path('solution.tmp').write_text(json.dumps(out,allow_nan=False));Path('solution.tmp').replace('solution.json')
        print('bounds',lo,best,flush=True)
    while pricegrid and time.time()<deadline:
        L=int(pricegrid.pop(0))
        G.data[:n]=L
        start_time=time.time()
        mf=maximum_flow(G,0,start,method='dinic')
        # Check the flow certificate before using the lower bound.
        flow=mf.flow
        balance=np.asarray(flow.sum(axis=1,dtype=np.int64)).reshape(-1)
        assert balance[0]==mf.flow_value==-balance[-1] and not np.any(balance[1:-1])
        assert not (flow+flow.T).nnz
        rows,cols=flow.nonzero()
        positive=flow.tocoo();ok=positive.data>0
        np.savez_compressed('flow_%d.npz'%L,i=positive.row[ok],j=positive.col[ok],v=positive.data[ok])
        del positive,ok,rows,cols
        H=G-flow
        assert H.data.min(initial=0)>=0
        H.eliminate_zeros()
        reached=breadth_first_order(H,0,directed=True,return_predecessors=False)
        select=np.zeros(G.shape[0],bool);select[reached]=True
        assert not select[-1]
        misses=~select[1:n+1];dropped=int(misses.sum())
        native=base.sum()+int(mf.flow_value)*scale
        print('price',L*scale,'value',int(native),'misses',dropped,'seconds',time.time()-start_time,flush=True)
        bound=np.maximum(bound,native-np.arange(h+1,dtype=np.int64)*L*scale)
        keep.append(dict(penalty=L*scale,minimum=int(native),dropped=dropped))
        if dropped<h:
            # The integral flow partition also proposes a capacity vector.
            # Reintroduce every sample and solve for the exact common margin.
            y=np.max(A[:,~misses],axis=1).astype(np.int64)
            if dropped<h-20 and 45<=L<=95:frontiers.append(y.copy())
            if y.sum()<best:
                u=np.partition(np.min(y[:,None]-A,axis=0),h)[:h+1]
                def enough(offset):
                    z=np.maximum(0,u+offset)
                    return int(10*z[:h].sum()+res*z[h])>=target
                a=0;b=(best-1-int(y.sum()))//m
                if enough(b):
                    while a<b:
                        mid=(a+b)//2
                        if enough(mid):b=mid
                        else:a=mid+1
                    if (y+a).max()<=c['B_units']:x=y+a;best=int(x.sum())
        del H,mf,flow
        gc.collect()
        publish()
        # A min cut of value b at integer price p, dropping d observations,
        # gives a feasible cut of value b + d*(q-p) at every other price q.
        # Refine adjacent breakpoints, prioritising the risk-relevant counts.
        if not pricegrid and len(keep)<51:
            points=sorted((r['penalty']//scale,r['minimum'],r['dropped']) for r in keep)
            proposals=[]
            for (a,ba,da),(b,bb,db) in zip(points,points[1:]):
                if b-a<=1 or da<=db or db>h:continue
                xcross=(bb-ba+scale*(a*da-b*db))/(scale*(da-db))
                if xcross<=a+1.e-9 or xcross>=b-1.e-9:continue
                p=max(a+1,min(b-1,round(xcross)))
                score=(min(h,da)-db)*(da-db)*min(b-xcross,xcross-a)
                proposals.append((-score,p))
            if proposals:pricegrid.append(min(proposals)[1])

    # For a fixed set of discarded observations the remaining distances
    # are nonnegative. CVaR is a linear program with one deficit per sample.
    # Separate only binding meter/sample inequalities; the LP is never used
    # as a global lower bound. Accept a proposal only on exact replay.
    import scipy.sparse as sp
    from scipy.optimize import linprog
    import traceback
    global_deadline=float(os.environ['DEADLINE'])-28
    def profile(y):
        z=np.full(n,10**9,dtype=np.int64);ix=np.zeros(n,dtype=np.int32)
        for i,row in enumerate(A):
            val=y[i]-row.astype(np.int64)
            where=val<z;z[where]=val[where];ix[where]=i
        return z,ix
    def replay(y):
        global x
        y=np.asarray(y,dtype=np.int64)
        z,ix=profile(y)
        l=-int(y.min());r=min((int(x.sum())-1-int(y.sum()))//m,c['B_units']-int(y.max()))
        if r<l or risk(z+r)[0]<target:return
        t=np.partition(z,h)[:h+1]
        while l<r:
            a=(l+r)//2
            cost=10*int(np.maximum(t[:h]+a,0).sum())+res*max(0,int(t[h])+a)
            if cost>=target:r=a
            else:l=a+1
        y+=l;assert y.sum()<x.sum() and risk(z+l)[0]>=target
        x=y.copy();print('joint LP point',int(x.sum()),flush=True)
    def polish(ids,anchor):
        end=min(global_deadline,time.time()+220)
        q=len(ids);weight=n-10*(n-q)
        if weight<=0:return
        # x_i >= max over retained scenarios, g>=0,
        # d_j >= g+Aij-x_i for every retained j and meter i.
        base=np.array([row[ids].max()for row in A],dtype=np.int64)
        base=np.maximum(0,base)
        if int(base.sum())>=int(x.sum()):return
        gmax=float((int(x.sum())-int(base.sum()))//m+int(np.partition(profile(anchor)[0],h)[h])*3+1000)
        if gmax<=0:return
        lo=np.r_[base,np.zeros(1+q)];hi=np.r_[np.full(m,c['B_units']),np.full(1+q,gmax)]
        obj=np.r_[np.ones(m),np.zeros(1+q)]
        rhs=-float(target)
        pre=sp.csr_matrix(np.r_[np.zeros(m),-weight,np.full(q,10.)][None,:])
        z,ix=profile(anchor);ix=ix[ids];z=z[ids]
        jj=np.flatnonzero(z<=np.partition(z,min(h,q-1))[min(h,q-1)])
        I=ix[jj];J=jj
        for turn in range(55):
            left=end-time.time()
            if left<10:return
            L=len(I);R=np.arange(L)
            mat=sp.csr_matrix((np.r_[-np.ones(L),np.ones(L),-np.ones(L)],(np.tile(R,3),np.r_[I,np.full(L,m),m+1+J])),shape=(L,m+1+q))
            ans=linprog(obj,sp.vstack((pre,mat),format='csr'),np.r_[rhs,-A[I,ids[J]].astype(float)],bounds=np.column_stack([lo,hi]),
                method='highs-ipm',options={'threads':1,'time_limit':max(1.,left-4),'presolve':True})
            if not ans.success:return
            yy=ans.x[:m];g=ans.x[m]
            replay(np.ceil(yy).astype(np.int64))
            # Exact separation in floating coordinates, all scenarios.
            slack=np.full(q,np.inf);labels=np.zeros(q,dtype=np.int32)
            for i,row in enumerate(A):
                v=yy[i]-row[ids];mask=v<slack;slack[mask]=v[mask];labels[mask]=i
            jj=np.flatnonzero(slack+ans.x[m+1:]<g-1.e-5)
            print('LP',q,turn,ans.fun,len(jj),flush=True)
            if not len(jj):return
            I=np.r_[I,labels[jj]];J=np.r_[J,jj]
    seen=set()
    for step in range(280):
        if time.time()>global_deadline-15:break
        if step==0:anchor=x.copy()
        elif step<=len(frontiers):anchor=frontiers[step-1]
        else:
            anchor=x.copy()
            amp=[3,17,56,110,210,500,950][step%7]
            anchor=np.maximum(0,anchor+rng.integers(-amp,amp+1,size=m))
        z,idx=profile(anchor)
        ids=np.flatnonzero(z>0)
        if step>len(frontiers) and step%3:
            cut=min(h-1,max(0,n-len(ids)+int(rng.integers(-28,44))))
            ids=np.sort(np.argpartition(z,cut)[cut:])
        key=ids.tobytes()
        if key in seen:continue
        seen.add(key)
        try:polish(ids,anchor)
        except Exception:traceback.print_exc()
        if int(x.sum())<best:
            best=int(x.sum());publish()

try:certify()
except Exception:
    import traceback;traceback.print_exc()


