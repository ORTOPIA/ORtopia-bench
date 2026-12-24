"""LP-supported large-neighborhood pool and warm-started restricted master.
All search scores are heuristic. None of the restricted models certifies a bound.
"""
from sparse3 import *
from scipy.optimize._highspy._core import _Highs
from scipy.sparse import vstack
from block_mip import matrix
from tempfile import TemporaryDirectory
from collections import defaultdict

@njit(cache=False)
def charge_rows(rows,ptr,links,weights):
    direct=np.zeros(len(rows));hits=np.zeros(len(weights),dtype=np.int64)
    for k in range(len(rows)):
        price=0.
        for i in rows[k]:
            if i<0:break
            for j in range(ptr[i],ptr[i+1]):
                h=links[j];v=weights[h]
                if v>=0:
                    if hits[h]&1:price+=v
                elif hits[h]>=1:price-=v
                hits[h]+=1
        direct[k]=price
        for i in rows[k]:
            if i<0:break
            for j in range(ptr[i],ptr[i+1]):
                hits[links[j]]=0
    return direct

def keysets(R):
    return np.ascontiguousarray(np.sort(R.astype(np.int16),axis=1)).view(np.dtype((np.void,26))).ravel()
def incidence(R,ids=None):
    r,j=np.where(R>=0)
    v=R[r,j]
    if ids is not None:
        loc=np.full(n,-1,np.int64);loc[ids]=np.arange(len(ids))
        v=loc[v]
        assert min(v)>=0
    return csr_matrix((np.ones(len(r)),(r,v)),shape=(len(R),len(ids) if ids is not None else n))
BOOKING=None
def calendars(prices):
    u=np.asarray(prices['dock'],dtype=np.int64).copy()
    v=np.asarray(prices['vehicle'],dtype=np.int64).copy()
    for (l,r),fee in zip(prices['intervals'],prices['fees']):
        if r==506:u[l:r]+=fee
        else:
            u[l:r-1]+=fee
            v[r-1]+=fee*3
    return np.r_[0.,u.cumsum()]/prices['scale'],np.r_[0.,v.cumsum()]/prices['scale']

@njit(cache=False)
def min_booking(mat,rev,dock,busy):
    price=np.full(len(mat),1.e9)
    for i in range(len(mat)):
        for direction in range(2):
            row=mat[i] if direction==0 else rev[i]
            D=row[1]//6;H=(row[2]+5)//6;w=row[3]
            for t in range(row[0],507-w):
                start=min(D,t-H)
                if start>=0:
                    fee=dock[t+w]-dock[t]+busy[t+w]-busy[start]
                    if fee<price[i]:price[i]=fee
    return price

def prepare_inputs(folder):
    global BOOKING
    pp=HERE.parent/'pricing'
    prices=max([json.loads(f.read_bytes()) for f in [pp/'dual.json',pp/'odd_latest.json',pp/'combined_latest.json',pp/'booking_latest.json',pp/'tokens_latest.json'] if f.is_file()],key=lambda w:w['lower_bound'])
    assert prices['hashes']==TASK['hashes']
    BOOKING=calendars(prices) if 'dock' in prices else None
    (folder/'price_snapshot.json').write_text(json.dumps(prices))
    b[:]=np.asarray(prices['prices'])/prices['scale']
    P=np.array([[l,r,z/prices['scale']] for (l,r),z in zip(prices['intervals'],prices['fees']) if z>0],dtype=float).reshape(-1,3)
    constraints=prices.get('constraints',prices.get('odd',prices.get('triples',[])))
    encoded=[(group[1:],-amount) if group[0]==-1 else (group,amount) for group,amount in constraints]
    sets=encode_odd(encoded,prices['scale'])
    records=[];support=np.empty((0,13),np.int64);mass=np.zeros(0)
    inputs={}
    files=['pool.npz','boost02.npz','rank_pool.npz','load12.npz','load11.npz','cap_pool.npz','support.npz','tokens_pool.npz','escape.npz']
    files+=sorted(f.name for f in pp.glob('boost*.npz') if f.name not in files and 'pending' not in f.name)
    for name in files:
        f=pp/name
        if not f.is_file():continue
        target=folder/name;target.write_bytes(f.read_bytes())
        with np.load(target) as v:
            rows=v['routes'].astype(np.int64)
            if len(rows)==0:continue
            assert rows.ndim==2 and rows.shape[1]==13 and rows.min()>=-1 and rows.max()<n
            inputs[name]=dict(rows=len(rows),hash=digest(target))
            if name=='support.npz':
                support=rows;mass=v['weights'].astype(float)
        records.append(rows)
    # Preserve historical alternatives, including the first feasible round.
    for s in [OLD/'candidate.json',*sorted(HERE.glob('round*/candidate.json'))]:
        trials,_=read(s)
        records.append(trials)
    print('Pricing snapshot',prices['lower_bound'],'input rows',sum(len(r) for r in records),'supported',len(support),'fractional weight',round(mass.sum(),5),flush=True)
    return np.vstack(records),P,sets,support,mass,inputs

@njit(cache=False)
def take_induced(rows,ptr,nodes,flag):
    ids=np.empty(ptr[-1],dtype=np.int64)
    m=0
    for i in nodes:
        for j in range(ptr[i],ptr[i+1]):
            valid=True
            for x in rows[j]:
                if x<0:break
                if not flag[x]:valid=False;break
            if valid:ids[m]=j;m+=1
    return ids[:m].copy()

@njit(cache=False)
def quota(order,rows,k,quota,extra):
    num=0;counter=np.zeros(k,dtype=np.int64);chosen=np.zeros(len(rows),dtype=np.bool_)
    for j in order:
        use=extra[j]
        for i in rows[j]:
            if i<0:break
            if counter[i]<quota:use=True;break
        if use:
            chosen[j]=True;num+=1
            for i in rows[j]:
                if i<0:break
                counter[i]+=1
    return chosen

def support_graph(R,weights):
    if not len(R):return np.zeros((n,n))
    X=incidence(R)
    mat=(X.T@X.multiply(weights[:,None])).toarray()
    np.fill_diagonal(mat,0.)
    return mat

def metrics(R,P,sets):
    data,cost=attrs(R);rev,_=attrs(reverse(R))
    charge=charge_rows(R,*sets)
    fee=fees(data,rev,P) if BOOKING is None else min_booking(data,rev,*BOOKING)
    chooseleft=(data[:,0]+data[:,1]/6<490)
    isbetter=np.where(chooseleft,rev[:,0]<data[:,0],rev[:,1]>data[:,1])
    use=np.where(isbetter[:,None],rev,data)
    dual=np.r_[b,0][R].sum(axis=1)
    return cost,dual,fee,charge,use

class RoutePool:
    def __init__(self,source,P,sets,support,mass):
        self.P=P;self.sets=sets
        rows,_=combine(source,[])
        cost,dual,fee,charge,data=metrics(rows,P,sets)
        # One representative per customer set, selected with the unloading price.
        keys=keysets(rows)
        rank=np.argsort(cost+.94*fee)
        ix=rank[np.unique(keys[rank],return_index=True)[1]]
        ix.sort()
        self.rows=rows[ix]
        self.ptr=np.r_[0,np.cumsum(np.bincount(self.rows[:,0],minlength=n))]
        self.fee=fee[ix];self.charge=charge[ix];self.cost=cost[ix];self.dual=dual[ix];self.profile=data[ix]
        self.reduced=self.cost+self.charge+self.fee-self.dual
        self.lp=np.zeros(len(ix))
        if len(support):
            select=np.argsort(keys[ix])
            loc=np.searchsorted(keys[ix][select],keysets(support))
            tied=select[loc]
            assert np.array_equal(keys[ix][tied],keysets(support))
            np.add.at(self.lp,tied,mass)
        self.support=support;self.mass=mass
        # The positive LP support and low-priced alternatives play different roles.
        self.graph=support_graph(support,mass)
        self.local=support_graph(self.rows,np.exp(-np.clip(self.reduced,0,1)/.030))
        mx=np.sqrt(np.maximum(.1,self.local.max(axis=1)))
        self.local/=mx[:,None]*mx[None,:]
        print('Unique sets',len(ix),'sets with weights',np.count_nonzero(self.lp>1e-8),'LP weight >=.95',np.count_nonzero(self.lp>.95),flush=True)
    def take(self,nodes):
        f=np.zeros(n,dtype=np.bool_);f[nodes]=True
        return take_induced(self.rows,self.ptr,nodes,f)

def roster(cur,pool):
    cost,dual,fee,odd,data=metrics(cur,pool.P,pool.sets)
    residual=cost+fee+odd-dual
    # Co-occurrence of current trips under supported route sets.
    U=incidence(cur)
    def overlaps(G):
        return U@(U@G).T
    lp=overlaps(pool.graph);local=overlaps(pool.local)
    covered=np.diag(lp).copy();np.fill_diagonal(lp,0.);np.fill_diagonal(local,0.)
    lp=lp/np.maximum(.01,np.sqrt(lp.max(axis=1)[:,None]*lp.max(axis=1)[None,:]))
    local=local/np.maximum(.01,np.sqrt(local.max(axis=1)[:,None]*local.max(axis=1)[None,:]))
    cent=(U@xy)/np.asarray(U.sum(axis=1))
    dists=np.linalg.norm(cent[:,None]-cent,axis=2)
    affinity=lp*1.6+local+.3*np.exp(-dists/.75)
    np.fill_diagonal(affinity,0.)
    # Emphasize trips that have high slack or are split in the master LP.
    degree=np.asarray(U.sum(axis=1)).ravel()
    frac=1-np.clip(covered/np.maximum(1,degree*(degree-1)),0.,1.)
    weights=(residual.clip(0)+.035+.045*frac)**1.25
    weights/=weights.sum()
    return dict(cost=cost,profile=data,dual=dual,fee=fee,odd=odd,weights=weights,cent=cent,dist=dists,graph=affinity,residual=residual,lp=lp,local=local)
def cluster(roster,rng,size,mode):
    weights=roster['weights'];m=len(weights);size=min(m,size)
    root=int(rng.choice(m,p=weights))
    prior=roster['dist'][root];r=roster['cent']-7*a['coordinates'][n]
    if mode==1:
        angles=np.arctan2(r[:,1],r[:,0])
        delta=np.abs(angles-angles[root]);delta=np.minimum(delta,2*np.pi-delta)
        return np.argsort(delta*rng.uniform(.8,1.25,m)+.025*prior)[:size]
    if mode==2:
        score=prior*rng.uniform(.85,1.15,m)
        return np.argsort(score)[:size]
    if mode==3:
        return np.argsort(np.linalg.norm(r,axis=1)*rng.uniform(.63,1.37,m))[:size]
    if mode==4:G=roster['local']+.25*roster['lp']
    else:G=roster['graph']
    extra=rng.uniform(.72,1.28,m)*(1+np.minimum(.6,weights*m*.07))
    chosen=np.zeros(m,bool);chosen[root]=True;grow=G[root].copy()
    if mode==5:
        j=int(rng.choice(m,p=weights))
        if j!=root:
            chosen[j]=True;grow+=G[j]
    for k in range(int(chosen.sum()),size):
        score=(grow+.055/(1+prior))*extra
        score[chosen]=-10.
        j=score.argmax()
        chosen[j]=True;grow+=G[j]
    return np.flatnonzero(chosen)

class Master:
    def __init__(self,c,A,lower,upper,seconds,seed):
        self.A=A.tocsr()
        self.L=np.asarray(lower,float)
        self.U=np.asarray(upper,float)
        self.h=h=_Highs()
        for k,v in [('output_flag',False),('threads',1),('parallel','off'),('time_limit',float(seconds)),('random_seed',int(seed)),('mip_rel_gap',1.e-8),('mip_heuristic_effort',.32),('mip_max_nodes',120)]:
            h.setOptionValue(k,v)
        self.n=len(c)
        self.ids=np.arange(self.n,dtype=np.int32)
        h.addCols(self.n,np.asarray(c,float),np.zeros(self.n),np.ones(self.n),0,np.zeros(1,'int32'),np.zeros(0,'int32'),np.zeros(0))
        h.addRows(len(self.L),self.L,self.U,self.A.nnz,self.A.indptr.astype('int32'),self.A.indices.astype('int32'),self.A.data.astype(float))
    def relaxation(self):
        self.h.setOptionValue('presolve','off');self.h.setOptionValue('solver','simplex')
        self.h.run()
        x=self.h.getSolution()
        if not x.value_valid or not x.dual_valid:return None
        return np.asarray(x.col_value),np.asarray(x.col_dual)
    def branch(self,warm):
        h=self.h
        h.changeColsIntegrality(self.n,self.ids,np.ones(self.n,dtype=np.uint8))
        h.setSolution(self.n,self.ids,warm.astype(float))
        h.run()
        x=h.getSolution()
        if not x.value_valid:return None
        picked=np.flatnonzero(np.asarray(x.col_value)>.5)
        count=self.A[:,picked].sum(axis=1).A1
        if (count<self.L-1e-7).any() or (count>self.U+1e-7).any():return None
        return picked

def pressure(profile):
    L=np.arange(32,224,3);R=np.arange(319,485,3)
    def li(m):return (m[:,0,None]>=L).astype(float)*m[:,3,None]
    def ri(m):return (m[:,1,None]<6*R).astype(float)
    total=li(profile).T@ri(profile)
    excess=total+L[:,None]-R[None,:]
    return L,R,excess
def windows(state,rng,count=6):
    l,r,excess=state['wall']
    target=excess+rng.uniform(-1.,1.,size=excess.shape)
    pairs=[]
    for j in range(count):
        i,k=np.unravel_index(target.argmax(),target.shape)
        pairs.append((l[i],r[k],excess[i,k]))
        target[np.ix_(abs(l-l[i])<=16,abs(r-r[k])<=18)]-=20.
    bonus=((74,445),(74,439),(68,445),(80,445),(87,445),(78,467),(161,467),(78,363),(78,428))
    table=state['profile']
    for left,right in bonus:
        active=(table[:,0]>=left)&(table[:,1]<6*right)
        e=int(table[active,3].sum())+left-right
        pairs.append((left,right,e))
    return pairs
def restrict_windows(profile,oldcount,pairs,reserve):
    B=[]
    top=[]
    for l,r,e in pairs:
        demand=(profile[:,0]>=l)*(profile[:,1]<6*r)*profile[:,3]
        B.append(demand)
        top.append(float(demand[:oldcount].sum()+max(0,reserve-e)))
    return np.asarray(B,dtype=float),np.asarray(top)
def components(oldids,old,moved,oldcost,newcost):
    # Connected components of the exchange bipartite graph are independently
    # usable exact partitions of their own customer sets.
    parent=np.arange(len(old))
    def find(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]];i=parent[i]
        return i
    own=np.full(n,-1,dtype=int)
    j,k=np.where(old>=0);own[old[j,k]]=j
    for r in moved:
        idx=own[r[r>=0]];base=find(idx[0])
        for i in idx[1:]:
            root=find(i)
            if base!=root:parent[root]=base
    src=defaultdict(list);dest=defaultdict(list)
    for i in range(len(old)):src[find(i)].append(i)
    for j,r in enumerate(moved):dest[find(own[r[0]])].append(j)
    changes=[]
    for key,indices in src.items():
        rc=dest[key]
        if len(indices)<2 and len(rc)<2:continue
        delta=float(newcost[rc].sum()-oldcost[indices].sum())
        if delta>1.8:continue
        changes.append((oldids[indices],moved[rc].copy(),delta))
    return changes

def regional(pool,state,cur,ids,rng,stats,deadline,timeout,runindex):
    old=cur[ids];k=len(ids);nodes=old[old>=0]
    ix=pool.take(nodes)
    if not len(ix):return []
    sel=~np.isin(keysets(pool.rows[ix]),keysets(old))
    ix=ix[sel]
    if len(ix)<k:return []
    # Rank promising replacements relative to the incumbent's distributed slack.
    share=np.zeros(n+1)
    for i in ids:
        v=cur[i];v=v[v>=0]
        share[v]=state['residual'][i]*(.6*q[v]/q[v].sum()+.4/len(v))
    cost0=pool.reduced[ix]-np.r_[share][pool.rows[ix]].sum(axis=1)
    noise=float(rng.choice([.006,.018,.035]))
    priority=cost0+rng.normal(0,noise,size=len(ix))-.18*np.minimum(1.,pool.lp[ix])
    t=quota(np.argsort(priority),pool.rows[ix],n,int(rng.choice([25,45,65])),pool.lp[ix]>.08)
    ix=ix[t]
    rows=np.vstack((old,pool.rows[ix]))
    coverage=incidence(rows,nodes).T.tocsr()
    c=np.r_[state['cost'][ids],pool.cost[ix]]
    c0=np.r_[state['dual'][ids],pool.dual[ix]]
    w=np.r_[state['fee'][ids],pool.fee[ix]]
    ranked=np.r_[state['odd'][ids],pool.charge[ix]]
    wp=np.r_[np.ones(k),pool.lp[ix]]
    data=np.vstack((state['profile'][ids],pool.profile[ix]))
    # Periodically impose hard workload targets. Other iterations deliberately
    # generate variants that exchange global unloading requirements.
    mode=runindex%6
    mu=float(rng.choice([.62,.78,.95,1.,1.18,1.36])) if mode>=2 else (0. if mode==0 else 1.8)
    alpha=float(rng.choice([0.,.02,.09,.19])) if mode>2 else 0.
    pairs=windows(state,rng,6)
    W,top=restrict_windows(data,k,pairs,int(rng.choice([9,11,13])))
    objective=c-c0+mu*w+alpha*ranked
    if mode==5:objective+=W.T@rng.uniform(0,.019,len(top))
    if mode in (0,3,4):
        A=vstack((coverage,csr_matrix(W)),format='csr')
        lower=np.r_[np.ones(len(nodes)),np.zeros(len(top))]
        upper=np.r_[np.ones(len(nodes)),top]
    else:
        A=coverage;lower=np.ones(len(nodes));upper=lower.copy()
    # The linear relaxation is only used for support, variable selection and
    # screening. The restricted model's dual is never a global bound.
    seed=int(rng.integers(1,10**7))
    m=Master(objective,A,lower,upper,min(.44,timeout*.5),seed)
    stats['relaxations']+=1
    LP=m.relaxation()
    if LP is None:
        stats['relaxation_timeouts']+=1
        x=np.zeros(len(c));rc=objective.copy()
    else:
        x,rc=LP
        if objective[:k].sum()-x@objective<1e-6:
            stats['restricted_lp_same']+=1
            return []
        if np.max(np.minimum(x,1-x))<1e-7:
            chosen=np.flatnonzero(x>.5)
            stats['integral_lp']+=1
            return components(ids,old,rows[chosen],c[:k],c[chosen])
    # RINS-like repair: retain primal support, all old trips and near-zero
    # reduced cost alternatives, plus replacements for the fractional clients.
    keep=(x>1.e-5)|(wp>.12)
    rank=rc-.008*wp+rng.normal(0.,rng.uniform(.003,.025),len(rc))
    quota0=int(rng.choice([3,5,8,12]))
    selected=quota(np.argsort(rank),rows,n,quota0,keep)
    picks=np.flatnonzero(selected)
    if len(picks)>1900 and keep.sum()<1700:
        rank[keep]=-1e5
        picks=np.sort(np.argsort(rank)[:1900])
    assert np.array_equal(picks[:k],np.arange(k))
    if time.monotonic()>deadline:return []
    warm=np.r_[np.ones(k),np.zeros(len(picks)-k)]
    sub=Master(objective[picks],A[:,picks],lower,upper,max(.02,min(deadline-time.monotonic(),timeout)),seed)
    stats['integer_models']+=1;stats['integer_variables']+=len(picks)
    use=sub.branch(warm)
    if use is None:
        stats['mip_no_solution']+=1;return []
    chosen=picks[use]
    if objective[chosen].sum()>=objective[:k].sum()-1e-6:
        stats['mip_same']+=1;return []
    stats['mip_improved']+=1
    return components(ids,old,rows[chosen],c[:k],c[chosen])


