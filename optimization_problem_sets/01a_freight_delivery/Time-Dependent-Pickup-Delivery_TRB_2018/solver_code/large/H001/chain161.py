"""Stage 3: price route releases, build synchronized transfers and optimize fleet neighborhoods.
Usage python -B chain161.py 110 16130 [name of output stage]
"""
from portfolio161 import evaluate,incidence,compress,rows_from
from release161 import *
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import vstack,coo_matrix
import improve161 as imp
import warnings
warnings.filterwarnings('ignore',message='Unrecognized options detected')
def elapsed():return time.monotonic()-start
def profile(init,rows,values,req,base):
    # The price of removing an owned request is the best observed fleet-neutral
    # donor repair after releasing it. These are search scores only.
    cur=incidence(init)
    owner=np.full(n,36,dtype=np.int64)
    x,k=cur.nonzero()
    assert len(x)==len(np.unique(x))
    owner[x]=k
    counts,mask=scan_ownership(rows,owner)
    anchor=counts[:,:36].argmax(axis=1)
    ext=rows[:,0]//2-counts[:,36]-counts[np.arange(len(rows)),anchor]
    price=change_costs(rows,values,init,base,owner,anchor,ext)
    price=np.where(owner<36,.85*price+.15*profit,0.)
    gain=values-base[anchor]
    delta=np.asarray(cur.T@price)[anchor]-np.asarray(req.T@price)
    mask|=1<<anchor
    # Eligibility also requires some support in the replaced incumbent route.
    common=counts[np.arange(len(rows)),anchor]
    valid=(common>=2)&((np.abs(gain)>1e-7)|(common*2!=rows[:,0]))
    return cur,owner,anchor,ext,price,gain,delta,mask,valid
def save(chosen,value,target):
    seq=np.full((36,W),N,dtype=np.int64);lens=np.zeros(36,dtype=np.int64)
    for k,r in enumerate(chosen):
        lens[k]=r[0];seq[k,1:lens[k]+1]=r[1:lens[k]+1]
    oldroot=imp.root
    try:
        imp.root=target
        accepted=imp.encode(seq,lens,value)
    finally:imp.root=oldroot
    print('incumbent',round(value,8),'accepted',accepted,'elapsed',round(elapsed(),2),flush=True)
def active_mask(prof,rng,size):
    cur,owner,anchor,ext,price,gain,delta,mask,valid=prof
    if size>=36:return np.int64((1<<36)-1)
    if rng.random()<.15:return np.int64(sum(1<<int(k) for k in rng.choice(36,size,replace=False)))
    # Start with a high-gain transfer and expand by other transfers sharing a donor.
    candidates=np.flatnonzero(valid&(ext>0)&(ext<=3))
    if not len(candidates):return np.int64((1<<36)-1)
    score=gain[candidates]+rng.uniform(.32,.93)*delta[candidates]+rng.gumbel(0,1.6,len(candidates))
    take=min(len(candidates),500)
    best=np.argpartition(-score,take-1)[:take]
    ids=candidates[best[np.argsort(-score[best])]]
    bits=mask[ids]
    chosen=bits[0]
    for turn in range(size):
        if int(chosen).bit_count()>=size:break
        link=(bits&chosen!=0)&(bits&~chosen!=0)
        add=np.flatnonzero(link)
        if len(add):
            chosen|=bits[add[rng.integers(min(10,len(add)))]]
        else:
            chosen|=1<<int(rng.integers(36))
    return np.int64(chosen)
def select(prof,rng,mode):
    cur,owner,anchor,ext,price,gain,delta,mask,valid=prof
    sizes=[36,12,19,9,23,16,36,14];caps=[19,49,37,88,30,52,27,54]
    size=sizes[mode%len(sizes)];limit=caps[mode%len(caps)]
    active=active_mask(prof,rng,size)
    valid=valid&(gain>=-36)&((mask&~active)==0)
    if mode%5==0:valid=valid&(ext<=1)
    ids=np.flatnonzero(valid)
    if not len(ids):return ids
    eta=[.76,.47,.92,.58,.83,.63,.87,.46][mode%8]
    noise=.15 if mode<2 else rng.uniform(.3,2.1)
    score=gain[ids]+eta*delta[ids]+rng.gumbel(0,noise,len(ids))
    # Keep several self-repair patterns and several chain patterns per owner.
    rank=ids[np.argsort(-score)]
    kind=np.minimum(ext[rank],2)
    categories=anchor[rank]*3+kind
    # Rank within a category in stable order.
    o=np.argsort(categories,kind='stable')
    bins=np.bincount(categories,minlength=108)
    pos=np.arange(len(rank))-np.repeat(bins.cumsum()-bins,bins)
    limit_by_group=np.array([max(5,int(limit*.30)),max(7,int(limit*.48)),max(3,int(limit*.22))])
    idx=rank[o[pos<limit_by_group[kind[o]]]]
    return idx
def replace(init,rows,values,req,prof,idx,time_limit):
    cur,owner,anchor,ext,price,gain,delta,mask,valid=prof
    if not len(idx):return None,0.,-1
    parent=anchor[idx]
    group=coo_matrix((np.ones(len(idx)),(parent,np.arange(len(idx)))),shape=(36,len(idx))).tocsc()
    A=vstack((group,req[:,idx]-cur[:,parent]),format='csc')
    rhs=np.r_[np.ones(36),1-np.asarray(cur.sum(axis=1)).ravel()]
    sol=milp(-gain[idx],integrality=np.ones(len(idx),dtype=np.uint8),bounds=Bounds(0,1),
         constraints=LinearConstraint(A,-np.inf,rhs),
         options={'threads':1,'parallel':False,'time_limit':max(.08,time_limit),'mip_rel_gap':.001})
    if sol.x is None:return None,0.,sol.status
    picked=np.flatnonzero(sol.x>.5)
    if not len(picked) or gain[idx[picked]].sum()<1e-6:return None,0.,sol.status
    trial=init.copy();trial[parent[picked]]=rows[idx[picked]]
    obj=evaluate(trial,D).sum()
    assert len(np.unique(parent[picked]))==len(picked)
    return trial,obj,sol.status
def explore(limit,seed,target,origin='stage2'):
    rng=np.random.default_rng(seed)
    target.mkdir(exist_ok=True)
    init=rows_from(root/origin/'solution.json')
    lib=np.load(root/'library.npz')
    prior=[np.load(p) for p in sorted(root.glob('exchange_*.npy'))]
    prior.append(init)
    additional=np.vstack(prior)
    rows,values=compress(np.vstack((lib['rows'],additional)),np.r_[lib['values'],evaluate(additional,D)])
    base=evaluate(init,D);best=float(sum(base))
    save(init,best,target)
    req=incidence(rows)
    assert req.data.max()==1.
    prof=profile(init,rows,values,req,base)
    for part in range(14):
        if elapsed()>limit-3:break
        freq=np.asarray(req.sum(axis=1)).ravel()
        rare=np.maximum(0,1-np.log1p(freq)/np.log(80.))
        print('part',part,'unique',len(rows),'covered',int((freq>0).sum()),'time',round(elapsed(),2),flush=True)
        if part:
            if elapsed()>limit-(19 if part==1 else (13 if part==2 else 9)):break
            if part%4==2:
                from splice161 import splice
                extra=splice(init,rows,prof[1],prof[4],rare,D,seed+part)
            elif part%4!=0:
                extra=release(init,D,prof[1],prof[4],rare,seed+part,28 if part==1 else 46,8)
            else:
                from price161 import diversify
                extra=diversify(init,D,prof[4],seed+part,216)
            np.save(target/f'new_{part}.npy',extra)
            rows,values=compress(np.vstack((rows,extra)),np.r_[values,evaluate(extra,D)])
            req=incidence(rows)
            prof=profile(init,rows,values,req,base)
            newfreq=np.asarray(req.sum(axis=1)).ravel()
            print('extra',len(extra),'unique',len(rows),'covered',int((newfreq>0).sum()),'elapsed',round(elapsed(),2),flush=True)
        # Look for release chains that can span otherwise disjoint vehicle groups.
        from paths161 import paths
        for rep in range(6):
            if elapsed()>limit-4:break
            cur,owner,anchor,ext,price,gain,delta,mask,valid=prof
            idx,improvement=paths(init,rows,owner,anchor,ext,gain,4,8)
            if improvement<1.e-6:break
            trial=init.copy();trial[anchor[idx]]=rows[idx]
            trial_values=evaluate(trial,D)
            val=float(sum(trial_values))
            assert len(np.unique(anchor[idx]))==len(idx)
            assert abs(val-best-improvement)<1e-5 and val>best
            assert np.max(np.asarray(incidence(trial).sum(axis=1)))<=1
            print('chain',part,rep,'owners',len(idx),'gain',round(val-best,5),flush=True)
            best=val;init=trial;base=trial_values
            save(init,best,target)
            prof=profile(init,rows,values,req,base)
        stagnant=0
        for turn in range(10 if part==0 else 22):
            if elapsed()>limit-1:break
            idx=select(prof,rng,turn)
            bt=min(1.7 if turn%8 in (0,6) else .9,limit-elapsed()-.5)
            trial,val,status=replace(init,rows,values,req,prof,idx,bt)
            stagnant+=1
            if trial is not None and val>best+1e-6:
                count=int(np.any(init!=trial,axis=1).sum())
                print('move',part,turn,'changed',count,'delta',round(val-best,5),'cols',len(idx),'status',status,flush=True)
                best=val;init=trial;stagnant=0
                save(init,best,target)
                base=evaluate(init,D)
                prof=profile(init,rows,values,req,base)
            if stagnant>=10:break
    print('final',best,'elapsed',elapsed(),flush=True)
    coverage=np.asarray(req.sum(axis=1)).ravel()
    active=prof[1]!=36
    info={'unique_routes':len(rows),'covered_requests':int((coverage>0).sum()),'unrepresented':[int(x) for x in np.where(coverage==0)[0]],'served':[int(x) for x in np.where(active)[0]],'minutes':elapsed()/60,'heuristic_only':True}
    (target/'coverage.json').write_text(json.dumps(info,indent=2))
if __name__=='__main__':
    explore(float(sys.argv[1]),int(sys.argv[2]),root/(sys.argv[3] if len(sys.argv)>3 else 'stage3'))

