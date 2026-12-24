"""P0470. Shared tours, all original scenarios. No one-stop-sortie restriction.

On a truck route, each arc is x (no drone crossing) or y. On the y arcs,
adjacent y arcs may skip their shared stop (h_in=h_out=0).
After any such skips h paths biject tails to heads, in any permutation. Each interior
node of an h path is drone-served; h-only cycles are excluded by (14),(17a)
and the positive service times. Nonempty flights land strictly later on the
truck order: a customer landing activates (16a),(20b), hence strictly delays
truck departure past launch. Empty h arcs need not have this property.
We keep even those arcs; eligible->eligible ones obey the same strict order.

The fleet lower bound assigns a disjoint subset to every labelled vehicle.
Per subset, progressively replace travel/flight floors by Jensen lower bounds,
earliest-arrival scenario bounds and finally complete timing optimization.
A missing fleet never arises: its load would exceed the capacity of the rest.
Clusters use only exact identical travel vectors for the selected truck arcs.
Independent timing LBs let depot phi vary per truck. Complete fleet timings
share depot phi and are replayed on the original matrix before accepting cost.
"""
import itertools,math,sys,time,json,os,hashlib,runpy,heapq
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
import numpy as np
from itertools import permutations as perms
INF=1e90
EPS=1e-8
clock=time.monotonic
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(Path(p).read_bytes())
def save(p,x):
    t=Path(str(p)+'.tmp');t.write_text(json.dumps(x,allow_nan=False));t.replace(p)
def iterbits(s):
    while s:
        b=s&-s;yield b.bit_length();s^=b
def sub(s):
    b=s
    while True:
        yield b
        if b==0:return
        b=(b-1)&s
def root():return Path(os.environ.get('OR_ROOT','.'))
def load(src,large):
    d=read(src);folder=Path(src).parents[3]
    if not large:
        code=runpy.run_path(str(folder/'solver_code/source/05_solver.py'))
        return code['validate_instance'](d),code
    sys.path.insert(0,str(root()/'hard'))
    import delivery470_replay as r
    with np.load(Path(src).with_name('data.npz')) as npz:a=dict(npz)
    template=r.template(d,a)
    p=template['p'].copy()
    p.update(S=d['scenarios'],scenario_weight=1/d['scenarios'],
             truck_travel={(i,j):r.truck_time(a,i,j).astype('i4') for i,j in p['A']})
    return p,(d,a,template)

class Routes:
    def __init__(self,p,large):
        self.p=p;self.large=large;self.n=n=p['n'];self.m=m=p['m'];self.end=n+1
        self.F=(1<<n)-1;self.eligible=el=set(map(int,p['eligible']))
        self.eb=sum(1<<(i-1)for i in el)
        self.bit=bit=[0]+[1<<j for j in range(n)]+[0]
        self.members=nodes=[tuple(iterbits(s))for s in range(self.F+1)]
        self.load=wt=[sum(float(p['demand'][i])for i in a)for a in nodes]
        self.W=W=float(p['W']);self.Wd=wd=float(p['Wd']);self.B=float(p['B'])
        left=wt[-1]-(m-1)*W
        assert left>EPS and min(wt[1:])>0 and min(p['service'][i]for i in p['Nc'])>0
        assert all(p['drone_service'][i]>0 for i in el) and p['launch']>0 and p['retrieval']>0
        self.S=[s for s,v in enumerate(wt)if left-EPS<=v<=W+EPS]
        keep=set(self.S)
        if m==2:parts=[(s,self.F^s)for s in self.S if self.F^s in keep]
        else:
            assert m==3
            parts=[(s,t,self.F^s^t)for s in self.S for t in sub(self.F^s)if t in keep and self.F^s^t in keep]
        self.parts=np.asarray(parts,dtype=np.int32);self.S=sorted(set(map(int,self.parts.flat)))
        self.ck=tuple(float(p['ck'][i])for i in range(m))
        self.ce,self.cl,self.la,self.re,self.c0,self.endtime=map(float,(p['ce'],p['cl'],p['launch'],p['retrieval'],p['c0'],p['depot_end']))
        self.cf=float(p['chat']);self.B=float(p['B'])
        self.q=p['S'];assert self.q>0 and p['scenario_weight']==1/self.q
        self.ts={};self.tm={};self.road={};self.air={}
        for i,j in p['A']:
            v=p['truck_travel'][i,j] if large else np.array([p['truck_travel'][i,j,q]for q in range(self.q)])
            self.ts[i,j]=v;self.tm[i,j]=float(v.mean())
            self.road[i,j]=float(p['truck_distance'][i,j])*float(p['c'])
            self.air[i,j]=float(p['drone_travel'][i,j])
        # With no truck customers (18b) is inactive. Such a nonempty
        # vehicle must fly a sortie from depot to terminal, whose arrival
        # dominates the zero-travel idle truck at its earliest return.
        assert self.tm[0,self.end]==0. and self.road[0,self.end]==0.
        self.sv=[float(p['service'][i])for i in range(n+1)]+[0.]
        self.sd=[float(p['drone_service'][i])if i in el else 0. for i in range(n+2)]
        self.op=[0.]+[float(p['lower'][i])for i in p['Nc']]+[0.]
        self.clos=[0.]+[float(p['upper'][i])for i in p['Nc']]+[self.endtime]
        self.do={};self.stats={'checked_routes':0,'labels':0,'refined':0,'closures':0,'timings':0,'certified_scenario_lps':0}
        if large:
            # The registered instance has 8192 scenarios. Dyadic means
            # and all cost multiples fit exactly within 53 bits here.
            assert self.q<=8192 and self.q&(self.q-1)==0 and self.n<=12
            scalars=[self.W,self.Wd,self.B,self.c0,self.cf,self.ce,self.cl,self.la,self.re,self.endtime,
                *self.ck,*self.sv,*self.sd,*self.op,*self.clos,*self.air.values(),*self.road.values(),*wt]
            assert all(0<=v==int(v)<4096 for v in scalars)
            assert all((v.dtype.kind in 'ui'and np.min(v)>=0 and np.max(v)<4096)for v in self.ts.values())
            assert max(self.ce,self.cl,*self.ck,self.cf)<100
        self.limit=INF;self.serial=itertools.count()
        self.plans={}
        self.prepare()
    def check(self):
        if clock()>self.limit:raise TimeoutError
    def prepare(self):
        el=self.eligible;bit=self.bit;wt=self.load;nodes=self.members;e=self.end
        tm,road,air,sd=self.tm,self.road,self.air,self.sd
        # All path interiors respecting the drone limits.
        seqs=[v for d in sub(self.eb)if d and wt[d]<=self.Wd+EPS for v in perms(nodes[d])]
        self.h={};self.flights={}
        for i,j in air:
            f=[]
            for zz in seqs:
                if i in zz or j in zz:continue
                t=i;length=0.;offsets=[]
                for z in zz:
                    length+=air[t,z];offsets.append((z,length));length+=sd[z];t=z
                length+=air[t,j]
                if length<=self.B+EPS:
                    path=(i,)+zz+(j,);self.h[path]=(offsets,length)
                    f.append((sum(bit[z]for z in zz),length*self.cf,path))
            self.flights[i,j]=sorted(f,key=lambda x:x[1])
        ma=max(map(len,seqs))
        @lru_cache(None)
        def tsp(s,j):
            if not s:return road[0,j],tm[0,j]
            a=b=INF
            for i in nodes[s]:
                c,t=tsp(s^bit[i],i);a=min(a,c+road[i,j]);b=min(b,t+tm[i,j])
            return a,b
        # Mean shortest path is valid for expected arrival on a fixed shared order.
        earliest=[0.]+[tm[0,i] for i in range(1,e)]
        for _ in range(self.n):
            for i in range(1,e):
                earliest[i]=min(earliest[i],min(earliest[j]+self.sv[j]+tm[j,i]for j in range(1,e)if i!=j))
        self.L=np.full((self.F+1,self.m),INF);self.pairs={}
        for s in self.S:
            combos=[]
            N=(0,)+nodes[s]+(e,)
            inc={z:min(air[i,z]for i in N[:-1]if i!=z)for z in nodes[s]}
            out={z:min(air[z,j]for j in N[1:]if j!=z)for z in nodes[s]}
            for d in sub(s&self.eb):
                t=s^d;T=nodes[t];D=nodes[d]
                hmax=len(T)+1
                if wt[d]>hmax*self.Wd+EPS or len(D)>ma*hmax:continue
                f=(int(wt[d])+int(self.Wd)-1)//int(self.Wd)if self.large else math.ceil((wt[d]-EPS)/self.Wd)
                flight=self.cf*(sum(sd[z]for z in D)+max(sum(inc[z]for z in D),sum(out[z]for z in D)))
                c,b=tsp(t,e)
                b+=sum(self.sv[z]for z in T)+self.la*f+self.re*max(0,f-1)
                r=max(0.,b-self.endtime)
                z=self.c0+c+flight+self.cl*sum(max(0.,earliest[i]-self.clos[i])for i in T)
                combos.append((z+min(self.ck)*r,t,d,flight))
                for k,v in enumerate(self.ck):self.L[s,k]=min(self.L[s,k],z+v*r)
            self.pairs[s]=sorted(combos)
    def orders(self,t):
        return self.cache_orders(t) if t.bit_count()<=5 else self.make_orders(t)
    @lru_cache(None)
    def cache_orders(self,t):return self.make_orders(t)
    def make_orders(self,t):
        orders=[];e=self.end
        for route in perms(self.members[t]):
            z=self.c0;tm=0.;i=0;late=0.
            for j in route:
                tm+=self.sv[i]+self.tm[i,j];z+=self.road[i,j];i=j
                late+=max(0.,tm-self.clos[i])
            tm+=self.sv[i]+self.tm[i,e];z+=self.road[i,e]
            orders.append((z+self.cl*late+min(self.ck)*max(0.,tm-self.endtime),z,(0,)+route+(e,)))
        return sorted(orders)
    def active(self,s,cap):
        """All truck orders and nonempty flight sets with a chance below cap."""
        cheap=min(self.ck);bits=self.bit
        def dispatch(left,usedL,usedR,paid,paths):
            if not left:
                yield paid,paths;return
            if len(self.members[left])>ma*(len(T)-1-len(paths)):return
            b=left&-left
            for price,launch,land,mask,path in bybit[b]:
                if paid+price>budget:break
                if launch&usedL or land&usedR or mask&left!=mask:continue
                yield from dispatch(left^mask,usedL|launch,usedR|land,paid+price,paths+(path,))
        for floor,t,d,flight in self.pairs[s]:
            if floor>cap:break
            self.check()
            ma=max((len(self.members[a])for a in sub(d)if self.load[a]<=self.Wd+EPS),default=1)
            for base,c,T in self.orders(t):
                if base+flight>cap:break
                if d:
                    bybit={bits[i]:[]for i in self.members[d]}
                    budget=cap-base
                    for ii,i in enumerate(T[:-1]):
                        for j in T[ii+1:]:
                            for mask,price,path in self.flights[i,j]:
                                if price>budget:break
                                if d&mask!=mask:continue
                                for q in self.members[mask]:
                                    bybit[bits[q]].append((price,1<<i,1<<j,mask,path))
                    if not all(bybit.values()):continue
                    for v in bybit.values():v.sort()
                    gen=dispatch(d,0,0,0.,())
                else:gen=((0.,()),)
                for price,H in gen:
                    self.stats['checked_routes']+=1
                    if self.stats['checked_routes']%4096==0:self.check()
                    z,r=self.early(T,H,c+price,False)
                    if z+cheap*r<=cap:yield z,r,(T,H,c+price)
    def early(self,T,H,c,full):
        # No waiting, no earliness penalty. On means this is a Jensen LB
        # because every event is a maximum of affine functions of travel time.
        el=self.eligible;tm=self.ts if full else self.tm
        mx=np.maximum if full else max
        out={p[0]:p for p in H};incoming={p[-1] for p in H if p[-2] in el}
        tau=late=0.;arrival={}
        for i,j in zip(T,T[1:]):
            dep=tau+self.sv[i]
            if i in incoming:dep=mx(dep,arrival.get(i,0.))+self.re
            if i in out and out[i][1] in el:
                dep+=self.la;path=out[i]
                if len(path)>2:
                    offs,b=self.h[path]
                    for z,t in offs:late+=mx(0.,dep+t-self.clos[z])
                    arrival[path[-1]]=dep+b
                elif i in el:arrival[path[-1]]=dep+self.air[i,path[-1]]
            tau=dep+tm[i,j]
            if j!=self.end:late+=mx(0.,tau-self.clos[j])
        r=mx(0.,mx(tau,arrival.get(self.end,0.))-self.endtime)
        if full:late=float(np.mean(late));r=float(np.mean(r))
        return c+late*self.cl,r
    def complete(self,route,cap,mincharge):
        # Choose y arcs, then biject unused y tails to unused y heads.
        # Include all cross-links, even backward empty arcs if permitted.
        T,H,c=route;pos={i:j for j,i in enumerate(T)}
        begins={pos[p[0]]for p in H};ends={pos[p[-1]]-1 for p in H}
        forced=begins|ends;free=sum(1<<q for q in range(len(T)-1)if q not in forced)
        el=self.eligible
        for u in sub(free):
            Y=forced|{z-1 for z in iterbits(u)}
            U=Y-begins;V=Y-ends
            internal=sum(1<<i for i in U if i-1 in V)
            def link(q,left,extra,cost):
                if q==len(A):
                    yield T,H+extra,c+cost
                    return
                i=A[q]
                for j in left:
                    if i==j or i in el and j in el and pos[j]<=pos[i] or i in el and self.air[i,j]>self.B+EPS:continue
                    z=cost+self.cf*self.air[i,j]
                    if mincharge+z<=cap:yield from link(q+1,left-{j},extra+((i,j),),z)
            for omitted in sub(internal):
                A=[T[i]for i in sorted(U) if not ((omitted>>i)&1)]
                B=[T[i+1]for i in sorted(V) if not ((omitted>>(i+1))&1)]
                assert len(A)==len(B)
                yield from link(0,set(B),(),0.)

    def exact_batch(self,routes,arcs,values,extract):
        """Integer LP primal/dual certificates for a block of distinct scenarios.

        Every row is >= and every variable nonnegative. Windows associate
        one nonnegative slack with each signed time. Flip the signs of the
        earliness columns and the rows become differences (or one nonzero).
        Exact max constraints branch only if both inequalities are slack in
        an optimal relaxation. Scenarios are disjoint, so branching and
        comparing prices is valid separately for each speed vector.
        """
        import gurobipy as gp
        from scipy.sparse import coo_matrix,kron,eye
        c=[];rhs=[];I=[];J=[];V=[];times=[];ties=[];keys={}
        def var(cost=0):
            assert int(cost)==cost
            c.append(int(cost));return len(c)-1
        def add(b,x,y,sign=-1):
            assert b==int(b)
            l=len(rhs);rhs.append(int(b));I.extend([l,l]);J.extend([x,y]);V.extend([1,sign]);return l
        def charge(i,x,h):
            add(self.op[i]-h,var(self.ce),x,+1)
            add(h-self.clos[i],var(self.cl),x)
        el=self.eligible;end=self.end
        keys['phi',0]=var()
        for k,(T,H,cost)in routes:
            f={p[0]:p for p in H};g={p[-1]:p for p in H}
            ht={}
            for i,j in zip(T,T[1:]):
                out=i in f and f[i][1]in el
                incoming=i in g and g[i][-2]in el
                x=keys['phi',i];b=self.sv[i]
                if incoming:
                    bar=var();r1=add(b,bar,x)
                    if i in ht:
                        drone,h=ht[i];r2=add(h,bar,drone)
                        if out:ties.append((r1,r2))
                    else:
                        # (15) does not specify an empty flight arrival at
                        # a noneligible stop. Use the selected readiness time.
                        assert len(g[i])==2 and i not in el
                        if out:keys['free',i]=bar
                    x=bar;b=self.re
                if out:
                    b+=self.la;trip=f[i]
                    if len(trip)>2:
                        offsets,length=self.h[trip]
                        for z,t in offsets:charge(z,x,b+t)
                        ht[trip[-1]]=(x,b+length)
                    elif i in el:
                        ht[trip[-1]]=(x,b+self.air[i,trip[-1]])
                if j==end:
                    delta=var(self.ck[k])
                    times.append(add(b-self.endtime,delta,x))
                    if end in ht:
                        drone,h=ht[end];add(h-self.endtime,delta,drone)
                else:
                    dest=var();keys['phi',j]=dest
                    times.append(add(b,dest,x));charge(j,dest,0)
        assert len(times)==len(arcs)
        A0=coo_matrix((V,(I,J)),shape=(len(rhs),len(c)),dtype=np.int64).tocsr()
        B0=np.broadcast_to(np.array(rhs,'i8'),(len(values),len(rhs))).copy()
        B0[:,times]+=values.astype('i8')
        C=np.array(c,'i8')
        assert len(C)<1000 and len(rhs)<2000 and max(C)<100 and np.max(np.abs(B0))<10**6
        def lp(idx,lock):
            self.check()
            # A locked inequality receives an opposite copy; this keeps
            # every row's dual multiplier nonnegative, including ties.
            rows=np.r_[np.arange(len(rhs)),np.asarray(lock,dtype=int)]
            A=A0[rows];B=B0[np.ix_(idx,rows)]
            if lock:
                A.data[A.indptr[len(rhs)]:]*=-1
                B[:,len(rhs):]*=-1
            count=len(idx)
            with gp.Model(env=self.env)as model:
                model.Params.FeasibilityTol=1e-9;model.Params.OptimalityTol=1e-9
                model.Params.Method=1;model.Params.Threads=1
                model.Params.TimeLimit=max(.1,self.limit-clock())
                x=model.addMVar(len(C)*count,obj=np.tile(C,count))
                y=model.addMConstr(kron(eye(count),A,format='csr'),x,'>',B.ravel())
                model.optimize()
                if model.Status in (gp.GRB.INFEASIBLE,gp.GRB.INF_OR_UNBD):
                    # Equality to the drone can be physically impossible
                    # when even the earliest truck arrives later. A positive
                    # cycle in the selected difference rows certifies this,
                    # with all scenarios checked independently in integers.
                    starts=np.asarray(J[1::2],dtype=int)
                    ends=np.asarray(J[::2],dtype=int)
                    mask=np.array(V[1::2])[rows]==-1
                    L=starts[rows[mask]];D=ends[rows[mask]];inc=B[:,mask]
                    if lock:
                        assert np.all(mask[-len(lock):])
                        L[-len(lock):],D[-len(lock):]=D[-len(lock):].copy(),L[-len(lock):].copy()
                    distance=np.zeros((count,len(C)),dtype='i8')
                    for _ in range(len(C)):
                        old=distance.copy()
                        np.maximum.at(distance,(np.arange(count)[:,None],D[None,:]),old[:,L]+inc)
                    bad=np.any(distance>old,axis=1)
                    assert np.any(bad)
                    a=np.full(count,2**55,'i8');F=np.zeros((count,len(C)),'i8')
                    if not np.all(bad):a[~bad],F[~bad]=lp(idx[~bad],lock)
                    return a,F
                if model.Status!=gp.GRB.OPTIMAL:raise TimeoutError('integer timing LP')
                X=np.rint(x.X).reshape(count,-1).astype('i8')
                Y=np.rint(y.Pi).reshape(count,-1).astype('i8')
            # Rounding the arrays merely proposes witnesses. All feasibility,
            # dual feasibility and zero gap checks below are exact integers.
            assert np.all((0<=X)&(X<10**8)) and np.all((0<=Y)&(Y<10**6))
            slack=(A@X.T).T-B
            assert np.all(slack>=0) and np.all((A.T@Y.T).T<=C)
            val=X@C
            assert np.array_equal(val,(B*Y).sum(axis=1))
            self.stats['certified_scenario_lps']+=count
            split=np.full(count,-1,dtype=int)
            for j,(u,v)in enumerate(ties):
                split[(split<0)&(slack[:,u]>0)&(slack[:,v]>0)]=j
            for j in np.unique(split):
                if j<0:continue
                chosen=np.flatnonzero(split==j)
                u,v=ties[j];assert u not in lock and v not in lock
                a,F=lp(idx[chosen],lock+(u,))
                b,G=lp(idx[chosen],lock+(v,))
                val[chosen]=np.minimum(a,b)
                X[chosen]=np.where((a<=b)[:,None],F,G)
            return val,X
        v,X=lp(np.arange(len(values)),())
        return v,{key:X[:,j]for key,j in keys.items()}if extract else {}
    def exact_schedule(self,routes,arcs,values,keys,counts,extract):
        total=0;vec={}
        for lo in range(0,len(values),256):
            q=slice(lo,lo+256)
            val,raw=self.exact_batch(routes,arcs,values[q],extract)
            total+=sum(int(a)*int(b)for a,b in zip(val,counts[q]))
            for key,v in raw.items():
                if key not in vec:vec[key]=np.empty(len(values),'i8')
                vec[key][q]=v
        prices=[v for k,(T,H,v)in routes]
        assert all(0<=v==int(v)for v in prices)
        total+=self.q*sum(map(int,prices))
        assert 0<=total<2**52
        return total/self.q,({key:v[keys]for key,v in vec.items()}if extract else None)
    def schedule(self,routes,extract=False):
        import gurobipy as gp
        self.check();self.stats['timings']+=1
        tm=self.ts;el=self.eligible;e=self.end
        arcs=[(i,j)for k,(T,H,c)in routes for i,j in zip(T,T[1:])]
        data=np.stack([tm[a]for a in arcs],axis=1)
        if self.large:
            values,keys,counts=np.unique(data,axis=0,return_index=False,return_inverse=True,return_counts=True)
            keys=keys.reshape(-1)
            return self.exact_schedule(routes,arcs,values,keys,counts,extract)
        else:
            values=data;counts=np.ones(self.q,dtype=int);keys=np.arange(self.q)
        # Free depot phi for this tuple (shared across its vehicles). Keep only
        # its relevant arcs. Finite-M inactive rows are relaxed in this lower bound.
        first=sum(c for k,(T,H,c)in routes)
        acc=0.;vec={} if extract else None
        step=256
        for lo in range(0,len(values),step):
            self.check()
            with gp.Model(env=self.env)as model:
                model.Params.FeasibilityTol=1e-9;model.Params.IntFeasTol=1e-9
                model.Params.OptimalityTol=1e-9;model.Params.MIPGap=1e-10
                model.Params.MIPGapAbs=1e-9;model.Params.Threads=1
                model.Params.TimeLimit=max(1.,min(90.,self.limit-clock()))
                variables=[]
                for q in range(lo,min(lo+step,len(values))):
                    weight=int(counts[q]);tt=dict(zip(arcs,values[q]))
                    phi0=model.addVar();row={('phi',0):phi0}
                    def charge(i,t):
                        a=model.addVar(obj=weight*self.ce);b=model.addVar(obj=weight*self.cl)
                        model.addConstr(a>=self.op[i]-t);model.addConstr(b>=t-self.clos[i])
                    for k,(T,H,c)in routes:
                        f={p[0]:p for p in H};g={p[-1]:p for p in H}
                        ht={};t=phi0
                        for i,j in zip(T,T[1:]):
                            out=i in f and f[i][1] in el
                            incoming=i in g and g[i][-2]in el
                            dep=t+self.sv[i]
                            if incoming:
                                if i not in ht:
                                    assert len(g[i])==2 and i not in el
                                    ht[i]=model.addVar() if out else 0.
                                    if out:row['free',i]=ht[i]
                                bar=model.addVar()
                                if out and type(ht[i])is not float:
                                    ready=model.addVar();model.addConstr(ready==dep)
                                    model.addGenConstrMax(bar,[ready,ht[i]])
                                else:
                                    model.addConstr(bar>=dep);model.addConstr(bar>=ht[i])
                                dep=bar+self.re
                            if out:
                                dep+=self.la;trip=f[i]
                                if len(trip)>2:
                                    offsets,b=self.h[trip]
                                    for z,w in offsets:charge(z,dep+w)
                                    eta=model.addVar();model.addConstr(eta==dep+b);ht[trip[-1]]=eta
                                elif i in el:
                                    eta=model.addVar();model.addConstr(eta==dep+self.air[i,trip[-1]]);ht[trip[-1]]=eta
                            if j==e:
                                ret=model.addVar(obj=weight*self.ck[k])
                                model.addConstr(ret>=dep+float(tt[i,j])-self.endtime)
                                if e in ht:model.addConstr(ret>=ht[e]-self.endtime)
                            else:
                                t=model.addVar();model.addConstr(t>=dep+float(tt[i,j]));charge(j,t)
                                row['phi',j]=t
                    variables.append(row)
                model.optimize()
                if model.Status!=gp.GRB.OPTIMAL:
                    raise TimeoutError('compact timing did not finish '+str(model.Status))
                acc+=min(model.ObjVal,model.ObjBound)
                if extract:
                    for q,row in enumerate(variables,lo):
                        for k,v in row.items():
                            if k not in vec:vec[k]=np.zeros(len(values))
                            vec[k][q]=v.X
        if extract:
            vec={k:v[keys]for k,v in vec.items()}
        return first+acc/self.q,vec
    def expand(self,routes,vec):
        assert len(routes)==self.m
        el=self.eligible;e=self.end
        st={};rr={};zero=np.zeros(self.q,'i8')
        phi={i:v for (key,i),v in vec.items()if key=='phi'}
        for k,(T,H,c)in routes:
            st['u',(k,)]=1
            f={p[0]:p for p in H};g={p[-1]:p for p in H}
            ht={};tau={}
            for path in H:
                for i,j in zip(path,path[1:]):st['hat_y',(i,j,k)]=1
                if len(path)>2:
                    weight=sum(float(self.p['demand'][i])for i in path[1:-1])
                    st['w',(path[0],k)]=weight
                    for i,offset in self.h[path][0]:
                        weight-=float(self.p['demand'][i])
                        st['w',(i,k)]=max(0.,weight);st['e',(i,k)]=offset+self.sd[i]
                        st['z',(i,k)]=1
                else:
                    i,j=path
                    if j not in el:ht[j]=vec.get(('free',j),zero)
            y=0
            for i,j in zip(T,T[1:]):
                y+=int(i in f)-int(i in g)
                assert y in (0,1)
                st['y'if y else 'x',(i,j,k)]=1
                dep=phi[i]+self.sv[i]
                if i in g and g[i][-2]in el:dep=np.maximum(dep,ht[i])+self.re
                if i in f and f[i][1]in el:
                    dep+=self.la;path=f[i]
                    if len(path)==2:ht[path[-1]]=dep+self.air[path]
                    else:
                        offsets,b=self.h[path]
                        for z,dt in offsets:ht[z]=phi[z]=dep+dt
                        ht[path[-1]]=dep+b
                if j!=e:tau[j]=phi[j]
                else:tau[j]=dep+self.ts[i,j]
                w=tau[j]-dep-self.ts[i,j]
                assert np.min(w)>=-1.e-6
                rr['omega',(i,k)]=np.maximum(0.,w)
            for i in range(1,e+1):
                ti=tau.get(i,zero);hi=ht.get(i,zero)
                rr['tau',(i,k)]=ti;rr['hat_tau',(i,k)]=hi
                if i!=e:
                    t=ti+self.sv[i]
                    rr['bar_tau',(i,k)]=np.maximum(hi,t)
                    rr['gamma',(i,k)]=(t>=hi)
            rr['delta',(k,)]=np.maximum(0.,np.maximum(tau[e],ht.get(e,zero))-self.endtime)
        for i in range(e):
            rr['phi',(i,)]=phi[i]
            if i:
                dm=np.maximum(0.,self.op[i]-phi[i]);dp=np.maximum(0.,phi[i]-self.clos[i])
                rr['delta_minus',(i,)]=dm;rr['delta_plus',(i,)]=dp
                rr['alpha',(i,)]=dm>0;rr['beta',(i,)]=dp>0
        return st,rr
    def candidate(self,routes,vec,cost,save_if):
        st,rr=self.expand(routes,vec)
        if self.large:
            d,a,t=self.extra
            first=np.array([st.get(k,1 if k[0]=='lambda' else 0)for k in t['keys'][:t['cut']]],'i8')
            mat=np.zeros((len(t['keys'])-len(first),self.q),'i8')
            for l,(typ,key)in enumerate(t['keys'][t['cut']:]):
                assert key[-1]==0
                mat[l]=rr.get((typ,key[:-1]),0)
            ub=replay_large(d,a,t,first,mat)
            assert float(ub)>=cost-1.e-6
            if float(ub)<save_if:
                with open('first_stage.tmp','wb')as h:np.savez_compressed(h,first=first,recourse=mat)
                os.replace('first_stage.tmp','first_stage.npz')
            return float(ub)
        model,blocks=self.extra
        for name,block in blocks.items():
            if name not in ('x','y','hat_y','z','u'):continue
            for ix,v in block.items():
                ix=ix if isinstance(ix,tuple)else(ix,)
                v.LB=v.UB=st.get((name,ix),0.)
        model.Params.TimeLimit=max(1.,min(self.limit-clock(),100.))
        model.optimize()
        assert model.SolCount>0
        result={'instance_id':self.p['instance_id'],'solver_metadata':{}}
        self.code['extract_solution'](model,blocks,self.p,result)
        result['status']='FEASIBLE'
        result.pop('mip_gap',None);result.pop('solver_metadata',None)
        assert model.MaxVio<=1.e-6 and model.ObjVal>=cost-1.e-6
        if model.ObjVal<save_if:save('candidate.json',result)
        return model.ObjVal
    def refine(self,s,cap):
        # The cap is an exclusion threshold, not an unverified local incumbent.
        # If every completion costs more, cap itself is still a valid lower bound.
        lb=[cap]*self.m
        for z,r,route in self.active(s,cap):
            for k,w in enumerate(self.ck):lb[k]=min(lb[k],z+w*r)
        self.stats['refined']+=1
        self.L[s]=np.maximum(self.L[s],lb)
    def optimize(self,dest,old,hashes):
        U=float(old['upper_bound']);best=INF;start=clock();last=-INF
        p=self.parts;K=np.arange(self.m)
        done=set();ranks={};work={}
        row=np.zeros(len(p));floor=float(old['lower_bound'])
        margin=(1/self.q) if self.large else 3.e-6
        if self.large:assert 0<U*self.q<2**52 and U*self.q==int(U*self.q)
        iterations=0;covered=False;certified=0.
        def write(force=False):
            nonlocal last
            if not force and clock()-last<10:return
            last=clock()
            print('elapsed %.2f'%(clock()-start),'bounds',floor,U,'partition steps',iterations,self.stats,flush=True)
            ans=dict(method='Labelled fleet partition, exhaustive truck orders, drone path bijections, Jensen and scenario timing bounds, shared depot recourse',
                     lower_bound=max(float(old['lower_bound']),floor-1e-6),iterations=iterations,statistics=self.stats,
                     inputs=hashes,all_scenarios=self.q,exhaustive_to_tolerance=covered)
            if self.large:
                assert certified*self.q==int(certified*self.q)
                ans.update(lower_bound=max(float(old['lower_bound']),certified),
                           lower_ticks=int(certified*self.q),denominator=self.q)
                if covered and best<INF and certified==best:
                    assert int(best*self.q)==best*self.q
                    ans.update(exact_equality=True,upper_ticks=int(best*self.q))
            if best<INF:
                ans['upper_bound']=best
                if self.large:ans.update(replay=True,certificate_sha256=sha('first_stage.npz'))
            save(dest,ans)
        print('partition count',len(p),'subsets',len(self.S),flush=True)
        try:
            while True:
                self.check();iterations+=1
                total=np.maximum(row,self.L[p,K].sum(axis=1))
                i=int(np.argmin(total));part=tuple(map(int,p[i]))
                G=float(total[i])
                assert G<=U+3.e-6 or G>=INF/2 or U<=floor+1.e-6 or self.stats['timings']>0
                certified=max(certified,min(G,U));floor=max(floor,certified);write()
                if U-floor<2.e-6:
                    covered=True;break
                # For materialized ranked rows, G may exceed the sum of raw L.
                # New subset cutoffs use only unconditioned additive prices.
                bare=float(self.L[p,K].sum(axis=1).min())
                if any(s not in done for s in part):
                    for s in part:
                        if s in done:continue
                        cap=U-bare+float(max(self.L[s]))+margin
                        self.refine(s,cap);done.add(s)
                    continue
                if i not in work:
                    zero=(0,)*self.m
                    work[i]=([(G,zero)],{zero},INF)
                frontier,seen,cert=work[i]
                if not frontier:break
                oldlb,J=heapq.heappop(frontier);lifted=False
                local=[self.L[s,k]for k,s in enumerate(part)]
                routes=[]
                for k,s in enumerate(part):
                    key=(s,k)
                    if key not in ranks:
                        cap=U-bare+self.L[s,k]+margin
                        ranks[key]=Rank(self,s,k,cap)
                    pool=ranks[key]
                    bound,rt=pool.next(J[k],64)
                    self.L[s,k]=max(self.L[s,k],pool.at(0))
                    local[k]=bound
                    if rt is None:lifted=True;break
                    routes.append((k,rt))
                z=max(float(oldlb),float(sum(local)))
                if lifted or z>G+1e-6:
                    if z<U+1.e-6:heapq.heappush(frontier,(z,J))
                else:
                    value,vec=self.schedule(routes,True)
                    assert value>=z-1.e-6,(value,z)
                    cert=min(cert,value)
                    if value<best-1.e-7:
                        new=self.candidate(routes,vec,value,best)
                        if new<best:
                            best=new;U=min(best,U)
                            print('shared fleet',routes,'joint LB',value,'replay',new,flush=True)
                            write(True)
                    for k,s in enumerate(part):
                        jj=J[:k]+(J[k]+1,)+J[k+1:]
                        if jj not in seen:
                            seen.add(jj)
                            lb=sum(ranks[t,h].at(jj[h])for h,t in enumerate(part))
                            if lb<U+1.e-6:heapq.heappush(frontier,(lb,jj))
                row[i]=max(row[i],min(U,cert,frontier[0][0]if frontier else INF))
                work[i]=(frontier,seen,cert)
        except TimeoutError as ex:print('deadline',ex,flush=True)
        write(True)

class Rank:
    """Monotone refinement of one labelled subset's list of feasible routes."""
    def __init__(self,R,s,k,cap):
        self.R=R;self.k=k;self.s=s;self.cap=float(cap);self.w=R.ck[k]
        self.ready=[];self.heap=[];self.base=R.L[s,k]
        for z,r,route in R.active(s,cap):self.push(z+self.w*r,0,route)
        R.stats['labels']+=len(self.heap)
    def push(self,price,step,rt):
        if price<self.cap:heapq.heappush(self.heap,(max(price,self.base),next(self.R.serial),step,rt))
    def at(self,j):
        return self.ready[j][0]if j<len(self.ready)else self.heap[0][0]if self.heap else self.cap
    def next(self,j,budget):
        R=self.R
        while len(self.ready)<=j and self.heap and budget>0:
            R.check();budget-=1
            lb,_,step,rt=heapq.heappop(self.heap)
            if step==0:
                z,r=R.early(*rt,True)
                self.push(max(lb,z+self.w*r),1,rt)
            elif step==1:
                for item in R.complete(rt,self.cap,lb):
                    R.stats['closures']+=1
                    if R.stats['closures']%2048==0:R.check()
                    z,r=R.early(*item,False)
                    self.push(max(z+self.w*r,lb+item[2]-rt[2]),2,item)
            elif step==2:
                z,r=R.early(*rt,True)
                self.push(max(lb,z+self.w*r),3,rt)
            elif step==3:
                value,_=R.schedule([(self.k,rt)])
                assert value>=lb-1.e-6,(value,lb,rt)
                self.push(max(value,lb),4,rt)
            else:self.ready.append((lb,rt))
        if j<len(self.ready):return self.ready[j]
        return self.at(j),None

def replay_large(d,a,t,first,recourse):
    """Apply every original coefficient, including inactive finite-M bands."""
    from delivery470 import truck_time
    A=t['A'];r=t['r'];f=t['cut'];s=d['scenarios']
    assert recourse.shape==(A.shape[1]-f,s)and first.shape==(f,)
    assert first.dtype==recourse.dtype==np.dtype('i8')
    assert max(np.max(first),np.max(recourse))<10**8 and min(np.min(first),np.min(recourse))>=0
    def feasible(err,target):
        sense=t['sense'][target]
        assert np.all(err[...,sense!='<']>=0) and np.all(err[...,sense!='>']<=0)
    assert np.all(first>=t['lb'][:f])and np.all(first<=t['ub'][:f])
    feasible(A[:r,:f]@first-t['rhs'][:r],slice(None,r))
    base=A[r:,:f]@first-t['rhs'][r:]
    rec=A[r:,f:];jr,ii,jj=t['varying'];tt=truck_time(a,ii,jj,0)
    for q in range(0,s,64):
        sel=slice(q,min(s,q+64));X=recourse[:,sel]
        assert np.all(X>=t['lb'][f:,None])and np.all(X<=t['ub'][f:,None])
        residual=(rec@X).T+base
        residual[:,jr]-=truck_time(a,ii,jj,sel)-tt
        feasible(residual,slice(r,None))
    return Fraction(int(first@t['obj'][:f])*s+int(np.sum(t['obj'][f:]@recourse)),s)

def verify_large(path):
    j=read(root()/'jobs.json')['P0470-large'];folder=root()/'repo'/j['path']
    src=folder/'instance.json';p=Path(path)
    if p.is_dir():p=p/'first_stage.npz'
    assert [sha(src),sha(folder/'data.npz')]==j['sha']
    _,(d,a,t)=load(src,True)
    with np.load(p,allow_pickle=False)as z:return replay_large(d,a,t,z['first'],z['recourse'])

def main():
    import gurobipy as gp
    name,src,dest,budget=sys.argv[1:]
    assert name in ('P0470-medium','P0470-large')
    end=min(float(os.environ.get('OR_UNTIL','inf')),clock()+float(budget))-18
    j=read(root()/'jobs.json')[name];large=name.endswith('large')
    assert [sha(src),sha(Path(src).with_name('data.npz'))if large else None]==j['sha']
    p,extra=load(src,large)
    R=Routes(p,large);R.limit=end
    with gp.Env(empty=True)as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        R.env=env
        if large:R.extra=extra
        else:
            R.code=extra
            extra['build_model'].__globals__.update(gp=gp,GRB=gp.GRB)
            model=gp.Model(env=env);model.Params.FeasibilityTol=1e-9;model.Params.IntFeasTol=1e-9
            model.Params.MIPGap=1e-10
            blocks,_=extra['build_model'](model,p)
            R.extra=(model,blocks)
        R.optimize(dest,j['old'],j['sha'])
if __name__=='__main__':
    if len(sys.argv)==3 and sys.argv[1]=='--verify':print(str(verify_large(sys.argv[2])))
    else:main()

