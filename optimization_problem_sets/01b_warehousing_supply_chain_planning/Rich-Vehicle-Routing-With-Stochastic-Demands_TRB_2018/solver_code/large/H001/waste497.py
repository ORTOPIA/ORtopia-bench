"""Multiday stochastic inventory routing with repeated unloading and risk cuts."""
from functools import lru_cache
from itertools import product
from math import comb
import numpy as np
from scipy import sparse
from core import csc_model




def inventory(a,i,plan):
    """Evaluate one complete regular collection/target sequence through T+1."""
    w=int(a['capacity'][i]);mean=a['mean'][i];expected=int(a['initial'][i]);dist={expected:1};old=0;cost=0.
    qty=[];errors=[]
    for t,act in enumerate([*plan,0]):
        den=2**t;neg=sum(count for state,count in dist.items() if state<=0)
        cost+=neg*(a['overflow'][i]+(not act)*a['emergency'][i])/den
        if t==len(plan):break
        if act:
            lev=int(a['levels'][i,act-1]);q=lev-expected
            if q<0 or q>(2*w if t==0 else w):return None
            errors.append(t-old);old=t;expected=lev
        else:q=0;errors.append(0)
        qty.append(q);new={}
        for state,count in dist.items():
            before=lev if act else w if state<=0 else state
            for sign in (-2,2):
                h=before-int(mean[t])-sign;new[h]=new.get(h,0)+count
        dist=new;expected-=int(mean[t])
        if expected<0:return None
    return qty,errors,float(cost)


def patterns(d,a):
    res=[];T=d['periods'];choices=list(product(range(3),repeat=T))
    for i in range(d['bins']):
        part=[]
        for acts in choices:
            if sum(v!=0 for v in acts)<a['minimum_visits'][i]:continue
            r=inventory(a,i,acts)
            if r is not None:part.append((acts,*r))
        if not part:raise ValueError('No admissible inventory policy')
        res.append(part)
    return res


def routing(d,a,k,t):
    n=d['bins'];nd=d['disposals'];sites=np.r_[np.arange(n),a['dump_physical'],[n+nd+k]*2]
    D=len(a['dump_physical']);start=n+D;end=start+1
    dist=a['distance'][np.ix_(sites,sites)].astype(int);travel=(dist*a['travel_factor'][k,t]+7)//8
    service=np.r_[a['service'][sites[:start]],0,0];win=np.vstack((a['window'][sites[:start]],[0,520],[0,520]))
    detour=(a['distance_rate'][k]*(dist[:n,n:start]+dist[n:start,:n].T)+
            a['duration_rate'][k]*(travel[:n,n:start]+travel[n:start,:n].T)).min(axis=1)
    return dist,travel,service,win,detour


@lru_cache(None)
def failure(load,errors,cap):
    return sum(comb(errors,j) for j in range(errors+1) if load+4*j-2*errors>cap)/(2**errors)


class Matrix:
    def __init__(self):
        self.row=[];self.col=[];self.val=[];self.s=[];self.b=[];self.count=0;self.c=[];self.h=[];self.ty=[];self.num=0
    def variables(self,cost,ub,kind):
        ob,top=np.broadcast_arrays(np.asarray(cost,float),np.asarray(ub,float));size=ob.size
        ids=np.arange(self.num,self.num+size,dtype=np.int32).reshape(ob.shape);self.num+=size
        self.c.append(ob.ravel());self.h.append(top.ravel());self.ty.append(np.full(size,kind,dtype='S1'));return ids
    def rows(self,rhs,sense,*entries):
        rhs=np.atleast_1d(rhs);self.s.append(np.full(len(rhs),sense,dtype='S1'));self.b.append(rhs)
        for r,c,coef in entries:
            rr,cc,vv=np.broadcast_arrays(r,c,coef);ok=(cc>=0)&(vv!=0)
            self.row.append((rr[ok]+self.count).astype(np.int32));self.col.append(cc[ok].astype(np.int32));self.val.append(vv[ok].astype(float))
        self.count+=len(rhs)
    def arrays(self):
        A=sparse.coo_matrix((np.concatenate(self.val),(np.concatenate(self.row),np.concatenate(self.col))),shape=(self.count,self.num)).tocsr()
        A.eliminate_zeros();return A,np.concatenate(self.c),np.concatenate(self.s),np.concatenate(self.b),np.concatenate(self.ty),np.concatenate(self.h)


def structure(d,a):
    return dict(multiple_days_fleet_and_distinct_dumps=d['periods']>=3 and d['trucks']>=2 and d['disposals']>=2,
                alternative_fill_levels=bool(np.all(a['levels'][:,0]<a['levels'][:,1])),
                staggered_windows_and_heterogeneous_costs=bool(np.ptp(a['window'][:,0])>0 and np.ptp(a['service'])>0),
                positive_day_and_route_risks=bool(a['mean'].min()>2 and d['route_failure_multiplier']>0 and a['overflow'].min()>0),
                overnight_inventory_and_multiple_unloads=d['replicas_per_disposal']>=2 and bool(np.all(a['initial']>0)))


def assemble(d,a):
    n,T,K=d['bins'],d['periods'],d['trucks'];D=len(a['dump_physical']);start=n+D;end=start+1;N=end+1
    m=Matrix();ps=patterns(d,a);policy=[];plans=[];qty=[];blocks=[]
    for i,part in enumerate(ps):
        acts=np.array([v[0] for v in part]);loads=np.array([v[1] for v in part])
        ids=m.variables([v[3] for v in part],1,b'B');m.rows([1],b'=',(0,ids,1));policy.append(ids);plans.append(acts);qty.append(loads)
    for k in range(K):
        for t in range(T):
            dist,tau,svc,win,det=routing(d,a,k,t);allowed=np.r_[a['accessible'][k],np.ones(D+2,bool)]
            ij=allowed[:,None]&allowed[None,:]&~np.eye(N,dtype=bool);ij[end,:]=False;ij[:,start]=False;ij[start,end]=False
            # Empty unloading trips can be removed by the directed triangle
            # inequality; they change neither inventory nor failure probability.
            ij[start,n:start]=False;ij[n:start,n:start]=False
            ij&=win[:,0,None]+svc[:,None]+tau<=win[None,:,1]
            i,j=np.where(ij)
            y=m.variables(np.r_[np.zeros(start),a['fixed'][k]],1,b'B');vis=np.r_[y,y[-1]];clock=m.variables(np.r_[np.zeros(start),-a['duration_rate'][k],a['duration_rate'][k]],win[:,1],b'C')
            flow=m.variables(0,np.full(n,a['vehicle_capacity'][k]),b'C');pick=m.variables(0,a['capacity']*(2 if t==0 else 1),b'C')
            risk=m.variables(0,np.full(D+1,np.inf),b'C')
            arc=m.variables(a['distance_rate'][k]*dist[i,j],1,b'B');ar=np.arange(len(i),dtype=np.int32);nodes=np.arange(N,dtype=np.int32);bn=nodes[:n]
            m.rows(np.zeros(N-1),b'=',(i,arc,1),(nodes[:end],vis[:end],-1))
            # In the incoming system the origin has no row; remap the end depot.
            m.rows(np.zeros(N-1),b'=',(np.where(j==end,start,j),arc,1),(nodes[:start],vis[:start],-1),(start,vis[end],-1))
            m.rows(np.zeros(n),b'<',(bn,pick,1),(bn,flow,-1))
            m.rows(np.zeros(n),b'<',(bn,pick,1),(bn,vis[:n],-a['capacity']*(2 if t==0 else 1)))
            dest=np.flatnonzero((j<n)|(j==end));ci=i[dest];cj=j[dest];rid=np.arange(len(dest));vmax=int(a['vehicle_capacity'][k])
            m.rows(np.full(len(dest),vmax),b'<',(rid,arc[dest],vmax),(rid[ci<n],flow[ci[ci<n]],1),
                   (rid[cj<n],pick[cj[cj<n]],1),(rid[cj<n],flow[cj[cj<n]],-1))
            trip=svc[i]+tau[i,j];M=win[i,1]+trip
            m.rows(win[i,1],b'<',(ar,clock[i],1),(ar,clock[j],-1),(ar,arc,M))
            m.rows(np.zeros(N),b'<',(nodes,clock,1),(nodes,vis,-win[:,1]))
            m.rows(np.zeros(N),b'>',(nodes,clock,1),(nodes,vis,-win[:,0]))
            first=np.arange(n,start,d['replicas_per_disposal']);rr=np.arange(len(first))
            for off in range(1,d['replicas_per_disposal']):
                prev=first+off-1;later=first+off
                m.rows(np.zeros(len(rr)),b'>',(rr,vis[prev],1),(rr,vis[later],-1))
                m.rows(win[prev,1],b'<',(rr,clock[prev],1),(rr,clock[later],-1),(rr,vis[later],win[prev,1]))
            m.rows([0],b'<',(0,clock[end],1),(0,clock[start],-1),(0,vis[start],-a['shift'][k,t]))
            blocks.append(dict(i=i,j=j,x=arc,y=vis,s=clock,q=pick,risk=risk,detour=det))
    for t in range(T):
        day=blocks[t::T];bn=np.arange(n);vr=np.array([b['y'][:n] for b in day]);qr=np.array([b['q'] for b in day])
        rs=np.repeat(bn,[len(v) for v in policy]);ids=np.concatenate(policy)
        m.rows(np.zeros(n),b'=',(bn,vr,1),(rs,ids,-np.concatenate([z[:,t]>0 for z in plans]).astype(int)))
        m.rows(np.zeros(n),b'=',(bn,qr,1),(rs,ids,-np.concatenate([z[:,t] for z in qty])))
    return m.arrays(),(ps,policy,blocks)


def tours(d,b,raw):
    n=d['bins'];s=n+d['disposals']*d['replicas_per_disposal'];e=s+1
    active=np.flatnonzero(raw[b['x']]>.5)
    if not len(active):return []
    successors=dict(zip(b['i'][active],active));trip=[];i=s
    for _ in range(len(active)):
        edge=successors[i];i=int(b['j'][edge]);trip.append((int(edge),i))
        if i==e:break
    if i!=e or len(trip)!=len(active):raise ValueError('Disconnected truck tour')
    return trip


def build(env,d,a):
    import gurobipy as gp
    spec,(ps,policy,bs)=assemble(d,a);m=csc_model(env,*spec);m.Params.LazyConstraints=1;m.Params.Method=1;variables=m.getVars()
    n,T=d['bins'],d['periods'];D=len(a['dump_physical']);end=n+D+1
    def read(raw):
        ix=[int(np.argmax(raw[p])) for p in policy];work=[]
        for h,b in enumerate(bs):
            route=tours(d,b,raw)
            if route:
                for j in [end-1]+[v for _,v in route]:work.append((h,j,raw[b['s'][j]]))
        return dict(target=np.array([ps[i][v][0] for i,v in enumerate(ix)],dtype=np.int8),stops=np.array(work,float).reshape(-1,3))
    def separate(mod,where):
        if where!=gp.GRB.Callback.MIPSOL:return
        try:
            raw=np.asarray(mod.cbGetSolution(variables));ix=[int(np.argmax(raw[p])) for p in policy]
            for h,b in enumerate(bs):
                k,t=divmod(h,T);marks=[];bins=[]
                for arc,j in tours(d,b,raw):
                    marks.append(int(b['x'][arc]))
                    if j<n:
                        bins.append(j);marks.append(int(policy[j][ix[j]]));continue
                    if bins:
                        r=D if j==end else j-n;q=sum(ps[i][ix[i]][1][t] for i in bins);e=sum(ps[i][ix[i]][2][t] for i in bins)
                        cost=d['route_failure_multiplier']*sum(int(b['detour'][i]) for i in bins)/len(bins)*failure(q,e,int(a['vehicle_capacity'][k]))
                        if raw[b['risk'][r]]+1e-8<cost:
                            mod.cbLazy(variables[b['risk'][r]]>=cost*(gp.quicksum(variables[v] for v in marks)-len(marks)+1))
                    marks=[];bins=[]
        except BaseException as exc:
            mod._callback_error=repr(exc);mod.terminate()
    return m,separate,read


def verify(d,a,sol):
    n,T,K=d['bins'],d['periods'],d['trucks'];D=len(a['dump_physical']);start=n+D;end=start+1
    target=np.asarray(sol['target']);raw=np.asarray(sol['stops'])
    if target.shape!=(n,T) or not np.all(np.isin(target,[0,1,2])) or raw.ndim!=2 or raw.shape[1]!=3 or not np.isfinite(raw).all():return dict(passed=False,objective=0)
    if np.any((target>0).sum(axis=1)<a['minimum_visits']):return dict(passed=False,objective=0)
    schedules=[inventory(a,i,target[i].tolist()) for i in range(n)]
    if any(r is None for r in schedules):return dict(passed=False,objective=0)
    visited=np.zeros_like(target);rc=0.;risk=0.;stock=sum(r[2] for r in schedules);count=0;failed=0;depot_visits=0
    grouped=[[] for _ in range(K*T)]
    for key,site,clock in raw:
        if key!=int(key) or not 0<=key<K*T or site!=int(site) or not 0<=site<=end:return dict(passed=False,objective=0)
        grouped[int(key)].append((int(site),float(clock)))
    for h,route in enumerate(grouped):
        if not route:continue
        k,t=divmod(h,T);dist,travel,service,win,det=routing(d,a,k,t);v=int(a['vehicle_capacity'][k]);ids=[x for x,_ in route]
        if ids[0]!=start or ids[-1]!=end or len(set(ids))!=len(ids) or ids==[start,end]:return dict(passed=False,objective=0)
        elapsed=route[-1][1]-route[0][1]
        if elapsed>a['shift'][k,t]+1e-5 or elapsed<0:return dict(passed=False,objective=0)
        rc+=a['fixed'][k]+a['duration_rate'][k]*elapsed;load=0;uncertain=0;detour=[]
        for pos,(j,when) in enumerate(route):
            if not win[j,0]-1e-5<=when<=win[j,1]+1e-5:return dict(passed=False,objective=0)
            if pos:
                i,before=route[pos-1]
                if when<before+service[i]+travel[i,j]-1e-5:return dict(passed=False,objective=0)
                rc+=a['distance_rate'][k]*dist[i,j]
            if j<n:
                if not target[j,t] or not a['accessible'][k,j]:return dict(passed=False,objective=0)
                visited[j,t]+=1;load+=schedules[j][0][t];uncertain+=schedules[j][1][t];detour.append(int(det[j]))
                if load>v:return dict(passed=False,objective=0)
            elif j!=start:
                if j==end and load:return dict(passed=False,objective=0)
                if j!=end:depot_visits+=1
                if detour:
                    chance=failure(load,uncertain,v);risk+=d['route_failure_multiplier']*sum(detour)/len(detour)*chance
                    count+=1;failed+=int(chance>0)
                load=uncertain=0;detour=[]
    if not np.array_equal(visited,target>0):return dict(passed=False,objective=0)
    return dict(passed=True,objective=float(rc+risk+stock),routing_cost=float(rc),overflow_emergency_cost=float(stock),
                expected_route_failure_cost=float(risk),disposal_visits=depot_visits,customer_trips=count,trips_with_positive_failure_risk=failed)


def budget_search(d,a,root,model):
    from waste497_bounds import search
    return search(d,a,root,model)


def replay_budget(root,d,a,solution):
    from waste497_bounds import replay
    return replay(d,a,solution)
