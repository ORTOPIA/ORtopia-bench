"""Trade changes in separate spatial neighborhoods against one another, then reschedule globally."""
from optimize import *
from block_mip import schedule_all, solve, csr_matrix
from scipy import sparse
from collections import Counter

def get_prices():
    path=HERE.parent/'pricing'/'dual.json'
    parent=json.loads(path.read_bytes())
    assert parent['hashes']==TASK['hashes']
    b[:]=np.array(parent['prices'])/parent['scale']
    p=np.array([[l,r,z/parent['scale']] for (l,r),z in zip(parent['intervals'],parent['fees']) if z>0])
    return p

@njit(cache=False)
def fees(data,rev,multipliers):
    out=np.zeros(len(data))
    for k in range(len(data)):
        x=data[k];y=rev[k]
        f=0.;g=0.
        for j in range(len(multipliers)):
            left=multipliers[j,0];right=multipliers[j,1]*6;price=multipliers[j,2]
            if x[0]>=left and x[1]<right:f+=price
            if y[0]>=left and y[1]<right:g+=price
        out[k]=min(f,g)*x[3]
    return out

def pricing(current,ids,rng,globalpool,coeff,theta):
    old=current[ids];nodes=old[old>=0]
    m=len(nodes)
    if m>61:return None
    rng.shuffle(nodes)
    idx=np.full(n,-1,dtype=np.int64);idx[nodes]=np.arange(m)
    total=int(q[nodes].sum());lo=max(7,total-13*(len(ids)-1));K0=(total+12)//13
    can_split=(coeff[:,2].sum()>.125 and rng.random()<.36)
    if can_split:lo=8
    central=(K0<len(ids) and m<=32)
    # Shorter routes can be indispensable for filling narrow unload gaps.
    # Split the budget by load and use a different pivot permutation in each stratum.
    pooled=[old]
    if globalpool is not None:
        pooled.append(select_pool(globalpool[0],idx,globalpool[1],nodes))
    strata=[(13,13,5000 if lo<13 else 8500,77000 if lo<13 else 151000)]
    if lo<=12:strata.append((12,12,4400,74000))
    if lo<12:strata.append((lo,11,2800,52000))
    for minimum,maximum,cap,visits in strata:
        nd=nodes.copy();rng.shuffle(nd)
        if central and maximum==13:cap=24000;visits=530000
        rows,_,_,_=generate(nd,d,q,b,float(theta+.055*(13-maximum)),cap,visits,int(minimum),int(maximum))
        pooled.append(rows)
    rows=np.vstack(pooled)
    masks,loads,dual=codes(rows,idx,q,b)
    data,truep=attrs(rows)
    rev,_=attrs(reverse(rows))
    charge=fees(data,rev,coeff)
    score=truep-dual+charge
    if K0<len(ids) and rng.random()<.45:score+=.44
    cap0=score[:len(old)].sum()
    ord0=np.argsort(score)
    take=ord0[np.unique(masks[ord0],return_index=True)[1]]
    rows=rows[take];masks=masks[take];loads=loads[take]
    score=score[take];data=data[take];rev=rev[take]
    lower,w=preprocess(rows,idx,score,q[nodes],loads,m)
    gap=cap0-lower
    if gap<1e-7:return None
    order,ptr,cand=options(rows,idx,m,w)
    zero=np.empty((0,4),dtype=np.int64)
    for K in range(K0,len(ids)+1+int(can_split)):
        dr,_,_,_,_=solve_branch(w,masks,loads,ptr,cand,order,zero,zero,data,rev,gap,total,K,18000)
        if dr[0]<0:continue
        match=rows[dr]
        # Trim unchanged customers to maximize combinability of disjoint changes.
        oldmask={tuple(sorted(v[v>=0])):i for i,v in zip(ids,old)}
        active=np.ones(len(match),dtype=bool)
        for k,v in enumerate(match):
            code=tuple(sorted(v[v>=0]))
            if code in oldmask:
                del oldmask[code]
                active[k]=False
        if not oldmask or not active.any():return None
        remove=np.array(sorted(oldmask.values()),dtype=np.int64)
        add=match[active]
        delta=float(attrs(add)[1].sum()-attrs(current[remove])[1].sum())
        if delta>.75:continue
        return (remove,add,delta)
    return None

def apply(cur,changes):
    keep=np.ones(len(cur),dtype=bool);res=[]
    for ids,added,cost in changes:
        if not keep[ids].all():return None
        keep[ids]=False;res.append(added)
    proposal=np.vstack([cur[keep],*res])
    return schedule_all(proposal)
def geometry(cur,gpool):
    if gpool is None:return None
    rr,cc=np.nonzero(gpool[0]>=0);ii=gpool[0][rr,cc]
    incidence=sparse.csr_matrix((np.ones(len(ii)),(rr,ii)),shape=(len(gpool[0]),n))
    proximity=(incidence.T@incidence).toarray()
    proximity/=np.maximum(1.,np.sqrt(np.diag(proximity)[:,None]*np.diag(proximity)[None,:]))
    np.fill_diagonal(proximity,0.)
    return proximity
def state(cur,P):
    data,price=attrs(cur)
    potential=np.r_[b,0][cur].sum(axis=1)
    charge=fees(data,attrs(reverse(cur))[0],P)
    center=np.r_[xy,[[0.,0.]]][cur].sum(axis=1)/(cur>=0).sum(axis=1)[:,None]
    dist=np.linalg.norm(center[:,None]-center,axis=2)
    weights=np.maximum(.04,price-potential+charge+.02)**1.45
    return data,weights/weights.sum(),center,dist
def choose(cur,rng,count,proximity,summary):
    data,weights,cent,dist=summary
    r=len(cur);k=int(rng.choice(r,p=weights))
    near=dist[k]*rng.uniform(.68,1.42,r)
    size=int(rng.choice([3,4,5,6,7],p=[.26,.32,.24,.11,.07]))
    if count%20==0:
        slack=13-np.r_[q,0][cur].sum(axis=1)
        if count%80==0:key=slack-.02*np.linalg.norm(cent,axis=1)
        else:key=slack*rng.uniform(.6,1.6,r)/(1.+np.linalg.norm(cent,axis=1)*.45)
        order=np.argsort(-key)
        take=int(np.searchsorted(np.cumsum(slack[order]),13))+1
        return order[:min(7,take+(0 if count%80==0 else rng.integers(0,3)))]
    if count%7==1:
        # Rank by minimum pairwise customer distance, not only route centroids.
        ds=np.min(d[cur[k][cur[k]>=0]],axis=0)
        ds[-1]=1e5
        near=np.min(ds[cur],axis=1)*rng.uniform(.6,1.5,r)
    elif count%7==2:
        # Grow a connected route cluster around a costly adjacent pair.
        first=int(np.argsort(near)[rng.integers(1,4)])
        near=np.minimum(near,dist[first]*rng.uniform(.55,1.35,r))
    elif count%7==3:
        # Favor elementary trips sharing a narrow departure or return range.
        j=0 if rng.random()<.5 else 1
        scale=.018 if j==0 else .003
        near+=np.abs(data[:,j]-data[k,j])*scale
    elif proximity is not None and count%7>=5:
        affinity=proximity[cur[k][cur[k]>=0]].sum(axis=0)
        near=near/(.04+np.r_[affinity,0][cur].sum(axis=1))
    return np.argsort(near)[:size]

def profile(rows):
    x,_=attrs(rows);y,_=attrs(reverse(rows))
    z=np.where((x[:,0]*6+x[:,1]<2950)[:,None],np.where((x[:,0]<y[:,0])[:,None],x,y),np.where((x[:,1]>y[:,1])[:,None],x,y))
    left=np.arange(40,210,10)
    right=np.arange(335,471,10)
    L=(z[:,0,None]>=left).astype(float)*z[:,3,None]
    H=(z[:,1,None]<right*6).astype(float)
    return L.T@H,right-left[:,None]
def portfolio(cur,moves,rng):
    if not moves:return None
    # Pick mutually disjoint moves, using interval pressures as guidance.
    # Every proposed combination is checked by the independent schedule constructor.
    ids=np.zeros((len(cur),len(moves)))
    orig,capacity=profile(cur)
    effect=[];obj=[]
    for k,(remove,add,delta) in enumerate(moves):
        ids[remove,k]=1
        effect.append((profile(add)[0]-profile(cur[remove])[0]).ravel())
        obj.append(delta)
    M=np.array(effect).T;obj=np.array(obj)
    if min(obj)>=-1e-7:return None
    best=0.;solution=None
    for room in (11,5,0):
        limits=np.maximum(0.,capacity.ravel()+room-orig.ravel())
        use=(limits<7)&(np.max(M,axis=1)>0)
        A=csr_matrix(np.vstack([ids,M[use]]))
        ub=np.r_[np.ones(len(cur)),limits[use]]
        low=np.full(len(ub),-1e6)
        chosen=solve(obj,A,low,ub,np.zeros(len(obj)),.16)
        if chosen is None or obj[chosen].sum()>=best-1e-7:continue
        found=apply(cur,[moves[k] for k in chosen])
        if found is not None:
            best=obj[chosen].sum();solution=found
            break
    # Recover from bottlenecks one change at a time. Pair a distance saving with
    # a second move that frees appointments even if it increases its own cost.
    order=np.argsort(obj)
    for repeat in range(3):
        sofar=[];gain=0.;used=np.zeros(len(cur),bool)
        visit=order if repeat==0 else np.argsort(obj+rng.normal(0,.085,len(obj)))
        checks=0
        for k in visit:
            if checks>200:break
            remove,add,delta=moves[k]
            if delta>=-1e-7 or used[remove].any():continue
            trial=apply(cur,sofar+[moves[k]])
            checks+=1
            if trial is not None:
                gain+=delta;sofar.append(moves[k]);used[remove]=True
            else:
                for j in order:
                    extra,_,cost=moves[j]
                    if delta+cost>=-1e-7:break
                    if used[extra].any() or ids[remove,j].any():continue
                    trial=apply(cur,sofar+[moves[k],moves[j]])
                    checks+=1
                    if trial is not None:
                        gain+=delta+cost
                        sofar.extend([moves[k],moves[j]])
                        used[remove]=True;used[extra]=True;break
            if trial is not None and gain<best-1e-7:
                best=gain;solution=trial
    return solution
def run(folder,source,seconds,seed):
    folder.mkdir(exist_ok=False)
    for f in ('verify.py','optimize.py','block_mip.py','core.py','trade.py'):
        (folder/f).write_bytes((HERE/f).read_bytes())
    start=time.monotonic();until=start+seconds
    rng=np.random.default_rng(seed)
    P=get_prices()
    gpool=global_pool()
    config=dict(seed=seed,seconds=seconds,source=str(source),source_sha256=digest(source),hashes=TASK['hashes'])
    if gpool is not None:config.update(pool_sha256=digest(HERE.parent/'pricing'/'pool.npz'),pooled_routes=len(gpool[0]))
    (folder/'config.json').write_text(json.dumps(config,indent=2))
    cur,slots=read(source);prior=score=best=float(attrs(cur)[1].sum())
    bestcur=cur.copy();bestslots=slots.copy();proximity=geometry(cur,gpool)
    print('Can improve over',best,flush=True)
    count=0;epochs=0;idle=0;stats=Counter();trace=[]
    while time.monotonic()<until:
        summary=state(cur,P);moves=[];cache=set()
        epochs+=1
        # Alternate direct feasible descent and simultaneous trades across
        # neighborhoods. Single-step deterioration is never published.
        direct=epochs%3==0
        for rep in range(200 if not direct else 145):
            if time.monotonic()>until:break
            count+=1
            ids=choose(cur,rng,count,proximity,summary)
            if len(ids)<2:continue
            theta=float(rng.choice([.24,.4,.62,.88],p=[.23,.32,.3,.15]))
            if direct:
                t=group(cur,ids,rng,gpool,theta,15500)
                if t is None:continue
                cur,slots,score,*_=t
                stats['direct']+=1
                summary=state(cur,P)
            else:
                mult=float(rng.choice([0.,.55,1.15,1.7,2.8,4.],p=[.35,.15,.14,.15,.13,.08]))
                coeff=P.copy()
                coeff[:,2]*=mult*rng.uniform(.7,1.3,len(P))
                if rng.random()<.38:
                    # Target the extreme wings missed by slowly moving multipliers.
                    coeff=np.vstack([coeff,[rng.integers(40,140),rng.integers(385,455),rng.uniform(.02,.17)]])
                change=pricing(cur,ids,rng,gpool,coeff,theta)
                if change is None:continue
                rem,add,delta=change
                sig=(tuple(rem),round(delta,8))
                if sig in cache:continue
                cache.add(sig);moves.append(change)
        if not direct:
            stats['moves']+=len(moves)
            new=portfolio(cur,moves,rng)
            if new is not None:
                proposed=float(attrs(new[0])[1].sum())
                if proposed>=score-1e-7:raise RuntimeError('Portfolio failed objective check')
                cur,slots=new;score=proposed;stats['combined']+=1
            elif idle>=2 and time.monotonic()+12<until and moves:
                # A small, feasible cost increase can unlock a better combination.
                good=[t for t in moves if -.001<t[2]<.18]
                rng.shuffle(good)
                for item in good:
                    shifted=apply(cur,[item])
                    if shifted is not None:
                        cur,slots=shifted;score=float(attrs(cur)[1].sum())
                        stats['restarts']+=1;break
        if score<best-1e-7:
            best=score;bestcur=cur.copy();bestslots=slots.copy();idle=0
            f=folder/'proposal.json'
            f.write_text(json.dumps(packet(cur,slots)))
            assert abs(replay(f)['objective']-best)<1e-7
            stats['better_epochs']+=1
        else:
            idle+=1
            if score>best+.35 or idle%7==0:
                cur=bestcur.copy();slots=bestslots.copy();score=best
        elapsed=round(time.monotonic()-start,1)
        trace.append([elapsed,count,len(moves),score,best,len(cur)])
        print('epoch',epochs,'time',elapsed,'groups',count,'moves',len(moves),'score',score,'best',best,'trips',len(cur),flush=True)
        (folder/'stats.json').write_text(json.dumps(dict(tries=count,totals=stats,trace=trace)))
    if best<prior-1e-7:
        confirm(folder,prior)
    else:
        (folder/'result.json').write_text(json.dumps(dict(id=TASK['id'],status='no new candidate',prior_upper=prior,input_sha256=TASK['hashes'],iterations=count),indent=2))
if __name__=='__main__':
    run(HERE/sys.argv[1],Path(sys.argv[4]),float(sys.argv[2]),int(sys.argv[3]))
