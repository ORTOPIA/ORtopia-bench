from core import *
@njit(cache=False)
def preprocess(rows,idx,prices,q,loads,m):
    # A local dual redistributes costs within the restricted pool, for pruning only.
    R=len(rows)
    coeff=np.ones(m);current=np.zeros(m);best=np.zeros(m);top=-1e9
    ratios=np.empty(R);choice=np.empty(m,dtype=np.int64)
    for it in range(12):
        delta=np.full(m,1e8)
        for k in range(R):
            reduced=prices[k]
            for i in rows[k]:
                if i<0:break
                reduced-=current[idx[i]]
            ratio=reduced/loads[k]
            for i in rows[k]:
                if i<0:break
                j=idx[i]
                if ratio<delta[j]:
                    delta[j]=ratio;choice[j]=k
        projected=current+delta*q
        value=projected.sum()
        if value>top:
            top=value;best=projected.copy()
        grad=np.ones(m)
        for i in range(m):
            k=choice[i]
            for u in rows[k]:
                if u<0:break
                grad[idx[u]]-=q[i]/loads[k]
        current=.7*current+.3*projected+grad*(.017/(1.+it*.17))
    out=prices.copy()
    for k in range(R):
        for i in rows[k]:
            if i<0:break
            out[k]-=best[idx[i]]
        out[k]=max(0.,out[k])
    return top,out
@njit(cache=False)
def options(rows,idx,m,w):
    R=len(rows)
    count=np.zeros(m,dtype=np.int64)
    for r in rows:
        for i in r:
            if i<0:break
            count[idx[i]]+=1
    ptr=np.zeros(m+1,dtype=np.int64)
    ptr[1:]=np.cumsum(count)
    cand=np.empty(ptr[m],dtype=np.int64);k0=ptr.copy()
    for k in np.argsort(w):
        for i in rows[k]:
            if i<0:break
            j=idx[i];cand[k0[j]]=k;k0[j]+=1
    return np.argsort(count),ptr,cand
@njit(cache=False)
def assemble(fixed,fixedrev,pool,poolrev,choice,K,mode):
    n0=len(fixed);R=n0+K
    mat=np.empty((R,4),dtype=np.int64);flag=np.zeros(R,dtype=np.int64)
    for i in range(R):
        if i<n0:
            w=fixed[i];v=fixedrev[i]
        else:
            k=choice[i-n0];w=pool[k];v=poolrev[k]
        # Release dominates on the early wing. Available departure time dominates late.
        if mode==0:rev=False
        elif w[0]*6+w[1]<(2950 if mode==1 else 2900):
            rev=v[0]<w[0] or (v[0]==w[0] and v[1]>w[1])
        else:rev=v[1]>w[1] or (v[1]==w[1] and v[0]<w[0])
        if rev:flag[i]=1
        for h in range(4):mat[i,h]=v[h] if rev else w[h]
    return mat,flag
@njit(cache=False)
def solve_branch(w,masks,loads,ptr,cand,order,fixed,fixedrev,pool,poolrev,cap,total,K,limit):
    # Search contiguous coverage of all free customers across exactly K routes.
    depth=0;choice=np.zeros(K,dtype=np.int64)
    chosen=np.zeros(K+1,dtype=np.int64)
    price=np.zeros(K+1);need=np.zeros(K+1,dtype=np.int64);need[0]=total
    start=np.full(K+1,-1,dtype=np.int64);end=np.zeros(K+1,dtype=np.int64)
    best=cap-1e-8
    result=np.full(K,-1,dtype=np.int64)
    out=np.empty(len(fixed)+K,dtype=np.int64);flags=out.copy()
    visited=0;checks=0;work=0
    while depth>=0 and visited<limit and checks<320 and work<2200000:
        if depth==K:
            checks+=1
            if len(fixed)==0:
                best=price[K];result=choice.copy()
                depth-=1;continue
            ok=False
            for mode in (1,0,2):
                mat,orientation=assemble(fixed,fixedrev,pool,poolrev,choice,K,mode)
                for typ in (0,1,2,3):
                    ok,s=edf(mat,typ)
                    if ok:
                        best=price[K];out=s;flags=orientation
                        result=choice.copy()
                        break
                if ok:break
            depth-=1;continue
        if price[depth]>=best:
            depth-=1;continue
        lo=max(7,need[depth]-13*(K-depth-1));hi=min(13,need[depth]-7*(K-depth-1))
        if start[depth]<0:
            mn=1<<30;j=-1;tested=0
            for u in order:
                if chosen[depth]&(1<<u):continue
                ct=0
                for pos in range(ptr[u],ptr[u+1]):
                    work+=1
                    k=cand[pos]
                    if w[k]+price[depth]>=best:break
                    if (masks[k]&chosen[depth])==0 and lo<=loads[k]<=hi:
                        ct+=1
                        if ct>=mn:break
                if ct<mn:
                    mn=ct;j=u
                    if not ct:break
                tested+=1
                if tested>=6:break
            if j<0 or mn==0:
                depth-=1;continue
            start[depth]=ptr[j];end[depth]=ptr[j+1]
        found=False
        while start[depth]<end[depth]:
            work+=1
            k=cand[start[depth]];start[depth]+=1
            if w[k]+price[depth]>=best:break
            if not (lo<=loads[k]<=hi) or (masks[k]&chosen[depth]):continue
            choice[depth]=k
            chosen[depth+1]=chosen[depth]|masks[k]
            price[depth+1]=price[depth]+w[k]
            need[depth+1]=need[depth]-loads[k]
            depth+=1;start[depth]=-1;visited+=1;found=True
            break
        if not found:depth-=1
    return result,out,flags,visited,checks
@njit(cache=False)
def reverse(rs):
    out=np.full_like(rs,-1)
    for k,r in enumerate(rs):
        n=0
        for i in r:
            if i<0:break
            n+=1
        for j in range(n):out[k,j]=r[n-1-j]
    return out
@njit(cache=False)
def codes(rows,idx,q,b):
    masks=np.zeros(len(rows),np.int64)
    loads=np.zeros(len(rows),np.int64)
    dual=np.zeros(len(rows))
    for k,r in enumerate(rows):
        for i in r:
            if i<0:break
            masks[k]|=1<<idx[i]
            loads[k]+=q[i];dual[k]+=b[i]
    return masks,loads,dual
@njit(cache=False)
def select_pool(pool,idx,incident,nodes):
    work=np.empty(100000,dtype=np.int64);count=0
    for i in nodes:
        for k in range(incident[i],incident[i+1]):
            match=True
            for u in pool[k]:
                if u<0:break
                if idx[u]<0:match=False;break
            if match and count<len(work):work[count]=k;count+=1
    return pool[work[:count]]
def global_pool():
    f=HERE.parent/'pricing'/'pool.npz'
    if not f.is_file():return None
    R=np.load(f)['routes'].astype(np.int64)
    assert R.ndim==2 and R.shape[1]==13
    bins=np.bincount(R[:,0],minlength=n)
    inc=np.r_[0,np.cumsum(bins)]
    R=R[np.argsort(R[:,0])]
    print('Loaded global pool',R.shape,flush=True)
    return R,inc
def group(current,ids,rng,gpool,theta,lim):
    old=current[ids];fixed=np.delete(current,ids,axis=0)
    nodes=old[old>=0];m=len(nodes)
    if m>61:return None
    rng.shuffle(nodes)
    idx=np.full(n,-1,dtype=np.int64);idx[nodes]=np.arange(m)
    total=q[nodes].sum();K0=(total+12)//13
    floor=max(7,total-13*(len(ids)-1))
    if K0<len(ids) and rng.random()<.7:
        floor=max(7,total-13*(K0-1))
    local,ms,z,vis=generate(nodes,d,q,b,theta,12000,180000,int(floor))
    rows=np.vstack((old,local))
    if gpool is not None:
        rows=np.vstack((rows,select_pool(gpool[0],idx,gpool[1],nodes)))
    masks,loads,dual=codes(rows,idx,q,b)
    data,prices=attrs(rows)
    # Retain only the cheapest ordering of each customer subset.
    ord0=np.argsort(prices)
    take=ord0[np.unique(masks[ord0],return_index=True)[1]]
    cap0=prices[:len(ids)].sum()
    rows=rows[take];masks=masks[take];loads=loads[take]
    prices=prices[take]-dual[take];data=data[take]
    lower,w=preprocess(rows,idx,prices,q[nodes],loads,m)
    gap=cap0-b[nodes].sum()-lower
    if gap<1e-7:return None
    order,ptr,cand=options(rows,idx,m,w)
    kept,_=attrs(fixed);keptrev,_=attrs(reverse(fixed));rev,_=attrs(reverse(rows))
    ctr=0
    for K in range(K0,len(ids)+1):
        dr,slots,flag,steps,tests=solve_branch(w,masks,loads,ptr,cand,order,kept,keptrev,data,rev,gap,int(total),int(K),lim)
        ctr+=steps
        if dr[0]<0:continue
        joined=np.vstack((fixed,rows[dr]))
        joined[flag==1]=reverse(joined[flag==1])
        v=attrs(joined)[1].sum()
        if v<attrs(current)[1].sum()-1e-7:
            return joined,slots,v,vis,len(rows),steps,tests
    return None
def optimize(folder,seed,seconds,source):
    rng=np.random.default_rng(seed)
    cur,slots=read(source)
    score=prior=float(attrs(cur)[1].sum())
    folder.mkdir(exist_ok=False)
    for name in ('verify.py','optimize.py','core.py'):
        (folder/name).write_bytes((HERE/name).read_bytes())
    config=dict(seed=seed,seconds=seconds,source=str(source),source_sha256=digest(source),hashes=TASK['hashes'])
    (folder/'config.json').write_text(json.dumps(config,indent=2))
    print('Initial',prior,flush=True)
    start=time.monotonic();until=start+seconds
    it=0;gpool=global_pool()
    proximity=None
    if gpool is not None:
        from scipy import sparse
        rr,cc=np.nonzero(gpool[0]>=0);ii=gpool[0][rr,cc]
        incidence=sparse.csr_matrix((np.ones(len(ii)),(rr,ii)),shape=(len(gpool[0]),n))
        proximity=(incidence.T@incidence).toarray()
        proximity/=np.maximum(1.,np.sqrt(np.diag(proximity)[:,None]*np.diag(proximity)[None,:]))
        np.fill_diagonal(proximity,0.)
    if gpool is not None:
        config.update(pool_sha256=digest(HERE.parent/'pricing'/'pool.npz'),pooled_routes=len(gpool[0]))
        (folder/'config.json').write_text(json.dumps(config,indent=2))
    while time.monotonic()<until:
        it+=1
        if it%100==0 and gpool is None:gpool=global_pool()
        r=len(cur)
        data,price=attrs(cur)
        cent=np.array([xy[row[row>=0]].mean(axis=0) for row in cur])
        residual=np.array([z-b[row[row>=0]].sum() for z,row in zip(price,cur)])
        weights=np.maximum(.1,residual+.21)**1.4
        k=int(rng.choice(r,p=weights/weights.sum()))
        dist=np.linalg.norm(cent-cent[k],axis=1)
        near=dist*rng.uniform(.65,1.6,r)
        if it%9==1:
            # Several partly loaded central routes can be collapsed together.
            loads=np.r_[q,0][cur].sum(axis=1)
            slack=13-loads
            key=slack*rng.uniform(.65,1.3,r)/(1.+np.linalg.norm(cent,axis=1)*.75)
            idx=np.argsort(-key)
            take=np.searchsorted(np.cumsum(slack[idx]),13)+1
            ids=idx[:min(7,take+rng.integers(0,3))]
        else:
            if proximity is not None and it%3==0:
                # Favor clusters whose customers co-occur on low-reduced-cost trips.
                affinity=proximity[cur[k][cur[k]>=0]].sum(axis=0)
                near=near/(.08+np.r_[affinity,0][cur].sum(axis=1))
            ids=np.argsort(near)[:rng.choice([3,4,5,6,7],p=[.24,.29,.21,.17,.09])]
        theta=rng.choice([.28,.4,.58,.8],p=[.15,.3,.4,.15])
        trial=group(cur,ids,rng,gpool,theta,15000)
        if trial is not None:
            cur,slots,score,vv,nr,c,t=trial
            f=folder/'proposal.json'
            f.write_text(json.dumps(packet(cur,slots)))
            assert abs(replay(f)['objective']-score)<1e-7
            print('Improve',it,score,'trips',len(cur),'group',len(ids),'cols',nr,'steps',c,'nodes',vv,'time',round(time.monotonic()-start,2),flush=True)
        if it%100==0:print('progress',it,score,'remaining',round(until-time.monotonic(),1),flush=True)
    (folder/'stats.json').write_text(json.dumps(dict(groups=it,best_search=float(score),start=float(prior)),indent=2))
    if score<prior-1e-7:confirm(folder,prior)
    else:
        print('No new solution',flush=True)
        (folder/'result.json').write_text(json.dumps(dict(id=TASK['id'],status='no new candidate',prior_upper=prior,input_sha256=TASK['hashes'],iterations=it),indent=2))
if __name__=='__main__':
    optimize(HERE/sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),Path(sys.argv[4]) if len(sys.argv)>4 else OLD/'candidate.json')
