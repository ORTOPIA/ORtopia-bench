"""Multiregion anchored subset recombination, up to 126 active customers."""
from trade import *
from collections import defaultdict
def read_pools(folder):
    pp=HERE.parent/'pricing'
    records=[];inputs={}
    for key in ['pool.npz','boost02.npz','rank_pool.npz','load12.npz','load11.npz']:
        p=pp/key
        if not p.is_file():continue
        blob=p.read_bytes()
        (folder/key).write_bytes(blob)
        with np.load(folder/key) as v:
            routes=v['routes'].astype('int64')
        assert routes.shape[1]==13 and routes.min()>=-1 and routes.max()<n
        inputs[key]=dict(hash=digest(folder/key),count=len(routes))
        records.append(routes)
    certs=[json.loads(f.read_bytes()) for f in [pp/'dual.json',pp/'odd_latest.json'] if f.is_file()]
    current=max(certs,key=lambda w:w['lower_bound'])
    assert current['hashes']==TASK['hashes']
    (folder/'price_snapshot.json').write_text(json.dumps(current))
    b[:]=np.array(current['prices'])/current['scale']
    P=np.array([[l,r,z/current['scale']] for (l,r),z in zip(current['intervals'],current['fees']) if z>0],float)
    odd=current.get('odd',current.get('triples',[]))
    sets=encode_odd(odd,current['scale'])
    print('Price',current['lower_bound'],'raw',sum(map(len,records)),'odd',len(odd),flush=True)
    return np.vstack(records),P,sets,inputs

def encode_odd(records,scale):
    by=[[] for _ in range(n)]
    val=[]
    for group,w in records:
        for i in group:by[i].append(len(val))
        val.append(w/scale)
    ptr=np.r_[0,np.cumsum([len(u) for u in by])]
    flat=np.array([k for line in by for k in line],dtype='int64')
    return ptr,flat,np.array(val,float)
@njit(cache=False)
def oddfee(rows,ptr,flat,val):
    hits=np.zeros(len(val),dtype=np.int64)
    z=np.zeros(len(rows))
    for h in range(len(rows)):
        for i in rows[h]:
            if i<0:break
            for p in range(ptr[i],ptr[i+1]):
                k=flat[p]
                if hits[k]%2:z[h]+=val[k]
                hits[k]+=1
        for i in rows[h]:
            if i<0:break
            for p in range(ptr[i],ptr[i+1]):
                hits[flat[p]]=0
    return z

def combine(base,more):
    R=np.vstack([base]+more) if more else base
    view=np.ascontiguousarray(R.astype('int16')).view(np.dtype((np.void,26))).ravel()
    ix=np.unique(view,return_index=True)[1]
    rows=R[ix];perm=np.argsort(rows[:,0])
    rows=rows[perm]
    boundaries=np.r_[0,np.cumsum(np.bincount(rows[:,0],minlength=n))]
    return rows,boundaries
def merge_pairs(cur,rows):
    from itertools import combinations
    loads=np.r_[q,0][cur].sum(axis=1)
    eligible=cur[loads<13]
    head=cur[loads<12]
    if len(head)!=4 or (13-loads[loads<12]).sum()!=11:return []
    allowed=np.zeros(n+1,bool);allowed[eligible]=True;allowed[-1]=True
    candidates=rows[allowed[rows].all(axis=1)]
    candidates=candidates[np.r_[q,0][candidates].sum(axis=1)==13]
    pairs=[]
    for i,j in combinations(np.flatnonzero(loads==12),2):
        group=np.vstack((head,cur[i],cur[j]))
        expected=int((group>=0).sum())
        active=np.zeros(n+1,bool);active[group]=True
        col=candidates[active[candidates].all(axis=1)]
        covered=len(np.unique(col[col>=0]))
        pairs.append((expected-covered,-len(col),int(i),int(j)))
    return [(i,j) for _,_,i,j in sorted(pairs)[:12]]

def enrich(cur,rng,P,sets,limit,preferred):
    # Pool shortage is most severe on partially loaded trips. Reserve a separate
    # search for each exact load. Keep cheap alternatives around every customer.
    allcols=[]
    inf,weights,cent,dist=state(cur,P)
    loads=np.r_[q,0][cur].sum(axis=1)
    # Prime the hub with full-load choices: only 132 of the externally priced
    # rows cover the best six underfilled trips in the round02 starting plan.
    under=np.flatnonzero(loads<=11)
    if len(under)==4 and (13-loads[under]).sum()==11:
        center=cent[under].mean(axis=0)
        twelve=np.flatnonzero(loads==12)
        narrow=np.argsort(np.linalg.norm(cent[twelve]-center,axis=1))[:8]
        if len(narrow)>=6:
            for rr in range(16):
                if time.monotonic()>limit:break
                pair=rng.choice(twelve[narrow],size=2,replace=False)
                if rr<len(preferred):
                    pair=np.array(preferred[rr])
                nodes=cur[np.r_[under,pair]];nodes=nodes[nodes>=0]
                rng.shuffle(nodes)
                xx,_,_,_=generate(nodes,d,q,b,.51,8500,185000,13,13)
                if len(xx):
                    tt,vv=attrs(xx)
                    sc=vv-np.r_[b,0][xx].sum(axis=1)+fees(tt,attrs(reverse(xx))[0],P)
                    keep=trim(np.argsort(sc),xx,np.arange(n),n,64,0)
                    allcols.append(xx[keep])
    for j in np.argsort((loads==13)*1e3-weights):
        for load in ([12,11,13] if loads[j]<=12 else [12,13]):
            close=dist[j]*rng.uniform(.75,1.3,len(cur))
            nodes=cur[np.argsort(close)[:(5 if load==13 else 6)]]
            nodes=nodes[nodes>=0]
            if len(nodes)>61:continue
            rng.shuffle(nodes)
            theta=.55 if load==12 else .46 if load==13 else .72
            rows,_,_,_=generate(nodes,d,q,b,theta,4200,54000,load,load)
            if not len(rows):continue
            dat,c=attrs(rows)
            fee=fees(dat,attrs(reverse(rows))[0],P)
            score=c-np.r_[b,0][rows].sum(axis=1)+fee+oddfee(rows,*sets)
            saved=(rows[:,:,None]==cur[j][None,None,:])&(rows[:,:,None]>=0)
            score-=.045*saved.any(axis=2).sum(axis=1)
            score+=rng.normal(0,.019,len(score))
            keep=220 if loads[j]<13 else 130
            allcols.append(rows[np.argsort(score)[:keep]])
        if time.monotonic()>limit:break
    return allcols
@njit(cache=False)
def bitrows(rows,idx,q,b):
    lo=np.zeros(len(rows),np.int64);hi=lo.copy();loads=lo.copy();price=np.zeros(len(rows))
    for k in range(len(rows)):
        for i in rows[k]:
            if i<0:break
            j=idx[i]
            if j<63:lo[k]|=1<<j
            else:hi[k]|=1<<(j-63)
            loads[k]+=q[i];price[k]+=b[i]
    return lo,hi,loads,price
@njit(cache=False)
def bounded_cover(w,lo,hi,loads,ptr,cand,order,cap,total,K,maxscan):
    # Iterative exact-cover branching in the selected columns. Stop on work cap.
    choice=np.zeros(K,dtype=np.int64);result=np.full(K,-1,dtype=np.int64)
    left=np.zeros(K+1,dtype=np.int64);right=left.copy()
    price=np.zeros(K+1);need=np.zeros(K+1,dtype=np.int64);need[0]=total
    cur=np.full(K+1,-1,dtype=np.int64);end=np.zeros(K+1,dtype=np.int64)
    best=cap-1e-8;scan=0;depth=0
    while depth>=0 and scan<maxscan:
        if depth==K:
            best=price[depth];result=choice.copy()
            depth-=1;continue
        if price[depth]>=best:depth-=1;continue
        low=max(7,need[depth]-13*(K-depth-1))
        high=min(13,need[depth]-7*(K-depth-1))
        l=left[depth];r=right[depth]
        if cur[depth]<0:
            mn=1<<30;j=-1;tested=0;bonus=0.
            for u in order:
                if u<63:
                    if (1<<u)&l:continue
                elif (1<<(u-63))&r:continue
                z=0;minprice=0.
                for p in range(ptr[u],ptr[u+1]):
                    scan+=1;k=cand[p]
                    if w[k]+price[depth]>=best:break
                    if (lo[k]&l) or (hi[k]&r) or not (low<=loads[k]<=high):continue
                    if not z:minprice=w[k]
                    z+=1
                    if z>mn:break
                if z<mn or z==mn and minprice>bonus:
                    mn=z;j=u;bonus=minprice
                    if not z:break
                tested+=1
                if tested>=10:break
            if j<0 or mn==0:depth-=1;continue
            cur[depth]=ptr[j];end[depth]=ptr[j+1]
        found=False
        while cur[depth]<end[depth]:
            scan+=1;k=cand[cur[depth]];cur[depth]+=1
            if w[k]+price[depth]>=best:break
            if not low<=loads[k]<=high or lo[k]&l or hi[k]&r:continue
            choice[depth]=k
            left[depth+1]=l|lo[k];right[depth+1]=r|hi[k]
            price[depth+1]=price[depth]+w[k];need[depth+1]=need[depth]-loads[k]
            depth+=1;cur[depth]=-1;found=True;break
        if not found:depth-=1
    return result,scan
@njit(cache=False)
def trim(order,rows,idx,m,quota,minimum):
    cnt=np.zeros(m,dtype=np.int64)
    keep=np.zeros(len(rows),dtype=np.bool_)
    for k in order:
        yes=k<minimum
        for i in rows[k]:
            if i<0:break
            if cnt[idx[i]]<quota:yes=True;break
        if yes:
            keep[k]=True
            for i in rows[k]:
                if i<0:break
                cnt[idx[i]]+=1
    return keep
def make_move(cur,ids,match):
    om={tuple(sorted(v[v>=0])):i for i,v in zip(ids,cur[ids])}
    active=np.ones(len(match),dtype=bool)
    for k,v in enumerate(match):
        code=tuple(sorted(v[v>=0]))
        if code in om:
            del om[code];active[k]=False
    if not om or not active.any():return None
    remove=np.array(sorted(om.values()),np.int64)
    add=match[active]
    delta=float(attrs(add)[1].sum()-attrs(cur[remove])[1].sum())
    if delta>.85:return None
    return remove,add,delta
def joint(cur,ids,rng,pool,coeff,sets,odd_scale,bonus,stats,focus):
    old=cur[ids];nodes=old[old>=0]
    m=len(nodes);kold=len(ids)
    if not 1<m<=126:return []
    idx=np.full(n,-1,dtype=np.int64)
    idx[nodes]=np.arange(m)
    total=int(q[nodes].sum());K0=(total+12)//13
    gathered=select_pool(pool[0],idx,pool[1],nodes)
    if len(gathered)==0:return []
    rows=np.vstack([old,gathered])
    lo,hi,loads,dual=bitrows(rows,idx,q,b)
    data,dist=attrs(rows);rev,_=attrs(reverse(rows))
    charge=fees(data,rev,coeff)
    # Preference is local to this proposal. Acceptance is by actual mileage.
    z=dist+charge+oddfee(rows,*sets)*odd_scale-dual+bonus
    if focus>0:
        z[:kold]+=rng.exponential(focus,size=kold)
    cap0=float(z[:kold].sum())
    # For an exact 65-unit merge, five full trips are mandatory.
    fullmerge=K0<kold and total==13*K0 and rng.random()<.85
    if fullmerge:
        keep=loads==13
        if not keep.any():return []
        covered=rows[keep]
        if len(np.unique(covered[covered>=0]))<m:return []
        rows=covered;lo=lo[keep];hi=hi[keep];loads=loads[keep];z=z[keep]
    # Deduplicate and retain weakly represented customers before branching.
    key=np.ascontiguousarray(np.stack([lo,hi],axis=1)).view(np.dtype((np.void,16))).ravel()
    rank=np.argsort(z)
    take=rank[np.unique(key[rank],return_index=True)[1]]
    take.sort()
    if len(take)>520:
        noise=rng.uniform(0.,rng.choice([.015,.05,.12]),len(take))
        keep=trim(np.argsort(z[take]+noise),rows[take],idx,m,int(rng.choice([12,20,35,55])),kold)
        take=take[keep]
    x=rows[take]
    h,w=preprocess(x,idx,z[take],q[nodes],loads[take],m)
    gap=cap0-h
    if gap<=1e-8:return []
    order,ptr,cand=options(x,idx,m,w)
    # For some searches, branch on the tightest customers of the largest-residual
    # old trip first, so the search explores a real change before its time cap.
    if rng.random()<.4:
        hardest=np.argmax(z[:kold])
        active=np.zeros(m,bool);active[idx[old[hardest][old[hardest]>=0]]]=True
        order=np.r_[order[active[order]],order[~active[order]]]
    changes=[]
    for k in range(K0,K0+1 if fullmerge else kold+1+int(bonus<0)):
        choices,scan=bounded_cover(w,lo[take],hi[take],loads[take],ptr,cand,order,gap,total,k,1200000)
        stats['sparse_searches']+=1;stats['sparse_scans']+=int(scan)
        if choices[0]<0:continue
        item=make_move(cur,ids,x[choices])
        if item is not None:
            stats['sparse_moves']+=1
            if k<kold:stats['merge_options']+=1
            changes.append(item)
    return changes
def seeds(pool,P,sets):
    rows=pool[0]
    rr,cc=np.nonzero(rows>=0);v=rows[rr,cc]
    order=np.argsort(v);ptr=np.r_[0,np.cumsum(np.bincount(v,minlength=n))]
    price=np.empty(len(rows))
    for lo in range(0,len(rows),50000):
        r=rows[lo:lo+50000]
        x,z=attrs(r)
        z+=fees(x,attrs(reverse(r))[0],P)+oddfee(r,*sets)-np.r_[b,0.][r].sum(axis=1)
        price[lo:lo+len(r)]=z
    return ptr,rr[order],price
def cluster_state(cur,P,sets):
    data,cost=attrs(cur)
    delta=cost-np.r_[b,0][cur].sum(axis=1)+fees(data,attrs(reverse(cur))[0],P)+oddfee(cur,*sets)
    summary=state(cur,P)
    _,_,cent,dist=summary
    weight=np.maximum(.025,delta+.025)**1.6
    active=cur>=0
    rr,cc=np.nonzero(active)
    owner=np.full(n+1,-1,dtype=np.int64)
    owner[cur[rr,cc]]=rr
    slack=13-np.r_[q,0][cur].sum(axis=1)
    return weight/weight.sum(),delta,cent,dist,owner,slack
def select_cluster(cur,cluster,rng,seed,rows,count):
    probs,res,cent,dist,owner,slack=cluster
    m=len(cur);pivot=int(rng.choice(m,p=probs))
    size=int(rng.choice([7,8,9,10,11,12,14,15]))
    if count%11==0:
        # Prioritize the six lightest trips; their units may fill five full trips.
        target=cent[slack>=2].mean(axis=0) if (slack>=2).any() else 7*a['coordinates'][-1]
        v=slack+.12*res-.15*np.linalg.norm(cent-target,axis=1)
        if count%33:v*=rng.uniform(.7,1.34,m)
        else:v+=rng.uniform(0,.15,m)
        order=np.argsort(-v)
        need=int(np.searchsorted(np.cumsum(slack[order]),13))+1
        core=order[:min(9,need)]
        if count%33==0:return core
        cost=np.min(dist[core],axis=0)*rng.uniform(.65,1.4,m)
        return np.argsort(cost)[:max(len(core),size)]
    if count%5==0:
        score=dist[pivot]*rng.uniform(.68,1.22,m)/(1+.55*res)
        return np.argsort(score)[:size]
    ptr,ids,reduced=seed
    old=cur[pivot];old=old[old>=0]
    cust=int(rng.choice(old))
    if ptr[cust+1]==ptr[cust]:return np.argsort(dist[pivot])[:size]
    test=ids[rng.integers(ptr[cust],ptr[cust+1],44)]
    subset=rows[test]
    neighbors=np.sort(owner[subset],axis=1)
    degree=1+(neighbors[:,1:]!=neighbors[:,:-1]).sum(axis=1)-(neighbors[:,0]<0)
    importance=np.r_[res,0.][owner[subset]].sum(axis=1)
    rank=reduced[test]+.044*degree-.09*importance+rng.normal(0,.062,len(test))
    rank[degree<2]=1e4
    core=np.unique(neighbors[np.argmin(rank)])
    core=core[core>=0]
    metric=dist[core].min(axis=0)
    if count%4==0:
        # Combine two disjoint groups with different unloading pressures.
        v=int(rng.choice(m,p=probs))
        metric=np.minimum(metric,dist[v]*.85)
    if count%4==1:
        metric=np.minimum(metric,.72*dist[pivot])
    score=metric*rng.uniform(.75,1.35,m)/(1.+np.maximum(0,res))
    result=np.argsort(score)[:size]
    return result
def encode_move(cur,item):
    ids,add,delta=item
    key=tuple(sorted(tuple(sorted(row[row>=0])) for row in cur[ids]))
    return key,add,delta
def bank_active(cur,bank):
    m={tuple(sorted(v[v>=0])):i for i,v in enumerate(cur)}
    found=[]
    for key,add,z in bank:
        if not all(k in m for k in key):continue
        ids=np.array([m[k] for k in key],dtype=np.int64)
        found.append((ids,add,float(attrs(add)[1].sum()-attrs(cur[ids])[1].sum())))
    return found
def params(P,rng):
    multiplier=float(rng.choice([0.,.3,.7,1.,1.3,2.,3.,4.],p=[.23,.09,.12,.17,.12,.12,.10,.05]))
    coeff=P.copy()
    coeff[:,2]*=multiplier*rng.uniform(.7,1.3,len(P))
    if rng.random()<.45:
        coeff=np.vstack([coeff,[rng.integers(50,175),rng.integers(365,457),rng.uniform(.015,.17)]])
    odd=float(rng.choice([0.,.45,.9]))
    return coeff,odd
def run3(folder,source,seconds,seed0):
    folder.mkdir(exist_ok=False)
    for f in ('verify.py','optimize.py','block_mip.py','core.py','trade.py','sparse3.py','finish.py'):
        (folder/f).write_bytes((HERE/f).read_bytes())
    t0=time.monotonic();deadline=t0+seconds
    rng=np.random.default_rng(seed0)
    base,P,sets,inputs=read_pools(folder)
    cur,slots=read(source);startcost=score=best=float(attrs(cur)[1].sum())
    bestcur=cur.copy();bestslots=slots.copy()
    preferred=merge_pairs(cur,base)
    focus_pairs=[tuple(tuple(sorted(row[row>=0])) for row in cur[list(t)]) for t in preferred]
    supp=enrich(cur,rng,P,sets,min(deadline-16,time.monotonic()+seconds*.08),preferred)
    pool=combine(base,supp)
    config=dict(seed=seed0,seconds=seconds,source=str(source),source_sha256=digest(source),hashes=TASK['hashes'],pools=inputs,merged_routes=len(pool[0]),supplement=sum(len(r) for r in supp))
    (folder/'config.json').write_text(json.dumps(config,indent=2))
    weight_hist=np.bincount(np.r_[q,0][pool[0]].sum(axis=1))
    print('merged',len(pool[0]),weight_hist.tolist(),'initial',best,flush=True)
    seed=seeds(pool,P,sets)
    proximity=geometry(cur,pool)
    count=epochs=idle=0;stats=Counter();trace=[];bank=[]
    while time.monotonic()<deadline:
        epochs+=1;direct=epochs%4==0
        moves=[];cache=set();summary=state(cur,P)
        cluster=cluster_state(cur,P,sets)
        uid={tuple(sorted(v[v>=0])):i for i,v in enumerate(cur)}
        valid_pairs=[(uid[x],uid[y]) for x,y in focus_pairs if x in uid and y in uid]
        if not direct:
            for old in bank_active(cur,bank):
                tag=(tuple(sorted(old[0])),round(old[2],7))
                if tag in cache:continue
                moves.append(old);cache.add(tag)
        for rep in range(127 if direct else 182):
            if time.monotonic()>deadline:break
            count+=1;stats['groups']+=1
            theta=float(rng.choice([.18,.28,.4,.56,.73],p=[.18,.22,.32,.20,.08]))
            if direct:
                ids=choose(cur,rng,count,proximity,summary)
                t=group(cur,ids,rng,pool,theta,17000)
                if t is not None:
                    cur,slots,score,*_=t;stats['direct']+=1
                    summary=state(cur,P)
                continue
            coeff,odd=params(P,rng)
            if rep%5<3:
                ids=select_cluster(cur,cluster,rng,seed,pool[0],count)
                if count%33==0 and valid_pairs and (cluster[-1]>=2).sum()==4:
                    pair=valid_pairs[(count//33)%len(valid_pairs)]
                    ids=np.r_[np.flatnonzero(cluster[-1]>=2),np.array(pair)]
                bonus=.39 if count%11==0 else float(rng.choice([0.,-.061,.08],p=[.72,.1,.18]))
                focus=float(rng.choice([0.,.01,.025,.05],p=[.6,.13,.18,.09]))
                changes=joint(cur,ids,rng,pool,coeff,sets,odd,bonus,stats,focus)
                if count%11==0:stats['targeted_merges']+=1
            else:
                ids=choose(cur,rng,count,proximity,summary)
                c=pricing(cur,ids,rng,pool,coeff,theta)
                changes=[c] if c is not None else []
            for change in changes:
                rem,add,delta=change
                tag=(tuple(sorted(rem)),round(delta,7))
                if tag in cache:continue
                cache.add(tag);moves.append(change)
        if not direct:
            if len(moves)>124:
                prioritize=np.array([z for _,_,z in moves])+rng.normal(0,.095,len(moves))
                ix=np.argsort(prioritize)[:124]
                moves=[moves[i] for i in ix]
            bank=[encode_move(cur,item) for item in moves][-70:]
            stats['considered_unique']+=len(moves)
            # Prioritize compatible combinations with a verified lower total cost.
            new=portfolio(cur,moves,rng)
            if new is not None:
                v=float(attrs(new[0])[1].sum())
                if v<score-1e-7:
                    cur,slots=new;score=v;stats['successful_trades']+=1
            elif idle>=1 and time.monotonic()+18<deadline:
                candidates=[c for c in moves if -.001<c[2]<.18 or (len(c[1])<len(c[0]) and c[2]<.4)]
                rng.shuffle(candidates)
                candidates.sort(key=lambda c:len(c[1])-len(c[0]))
                for item in candidates:
                    shifted=apply(cur,[item])
                    if shifted is not None:
                        cur,slots=shifted;score=float(attrs(cur)[1].sum())
                        stats['restarts']+=1;break
        if score<best-1e-7:
            best=score;bestcur=cur.copy();bestslots=slots.copy();idle=0
            f=folder/'proposal.json';f.write_text(json.dumps(packet(cur,slots)))
            assert abs(replay(f)['objective']-best)<1e-7
            stats['improvements']+=1
        else:
            idle+=1
            if score>best+.55 or idle%9==0:
                cur=bestcur.copy();slots=bestslots.copy();score=best
        elapsed=round(time.monotonic()-t0,2)
        trace.append([elapsed,count,len(moves),score,best,len(cur)])
        print('epoch',epochs,'time',elapsed,'groups',count,'moves',len(moves),'score',round(score,6),'best',round(best,7),'trips',len(cur),flush=True)
        (folder/'stats.json').write_text(json.dumps(dict(totals=stats,trace=trace)))
    if best<startcost-1e-7:
        confirm(folder,startcost)
    else:
        (folder/'result.json').write_text(json.dumps(dict(id=TASK['id'],status='no new candidate',prior_upper=startcost,input_sha256=TASK['hashes'],iterations=count),indent=2))
if __name__=='__main__':
    run3(HERE/sys.argv[1],Path(sys.argv[4]),float(sys.argv[2]),int(sys.argv[3]))
