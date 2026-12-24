"""Larger neighborhood search: pool recombination with a complete MIP start."""
from optimize import *
from scipy.optimize._highspy._core import _Highs
from scipy.sparse import csr_matrix, vstack

def solve(c,A,lb,ub,warm,seconds):
    nvar=len(c);A=A.tocsr()
    h=_Highs()
    for k,v in [('output_flag',False),('threads',1),('parallel','off'),('time_limit',float(seconds)),('mip_rel_gap',1e-6),('mip_heuristic_effort',.3),('mip_max_nodes',150)]:
        h.setOptionValue(k,v)
    h.addCols(nvar,c,np.zeros(nvar),np.ones(nvar),0,np.zeros(1,'int32'),np.zeros(0,'int32'),np.zeros(0))
    h.addRows(len(lb),lb,ub,A.nnz,A.indptr.astype('int32'),A.indices.astype('int32'),A.data)
    ids=np.arange(nvar,dtype='int32')
    h.changeColsIntegrality(nvar,ids,np.ones(nvar,'uint8'))
    h.setSolution(nvar,ids,warm)
    h.run()
    res=h.getSolution()
    if not res.value_valid:return None
    use=np.flatnonzero(np.asarray(res.col_value)>.5)
    load=A[:,use].sum(axis=1).A1
    if (load<lb-1e-7).any() or (load>ub+1e-7).any():return None
    return use

def matrix(rows,ids):
    idx=np.full(n,-1,dtype='int64');idx[ids]=np.arange(len(ids))
    jj,cc=np.where(rows>=0);ii=idx[rows[jj,cc]]
    assert ii.min()>=0
    return csr_matrix((np.ones(len(ii)),(ii,jj)),shape=(len(ids),len(rows)))

def sorted_unique(rows,old):
    # Collapse different orderings with the same customers to the cheaper sequence.
    # Original orders are kept unchanged even in the presence of a cheaper alternative.
    v=np.sort(rows,axis=1)
    _,price=attrs(rows);price[:old]=-1.
    order=np.argsort(price)
    take=order[np.unique(v[order],axis=0,return_index=True)[1]]
    return rows[np.sort(take)]

def wing(data,rev):
    prefer=data[:,0]*6+data[:,1]<2950
    switch=np.where(prefer,rev[:,0]<data[:,0],rev[:,1]>data[:,1])
    return np.where(switch[:,None],rev,data)
def cuts(fixed,rows,oldcount):
    z=wing(attrs(rows)[0],attrs(reverse(rows))[0])
    mid=wing(attrs(fixed)[0],attrs(reverse(fixed))[0])
    coeff=[];bounds=[]
    for l in (35,55,70,90,105,115,135,150,165,180,195):
        for r in (325,350,370,390,405,425,440,460,480):
            cost=lambda m: m[:,3]*((m[:,0]>=l)&(m[:,1]<6*r))
            v=cost(z)
            cap=r-l+8-cost(mid).sum()
            cur=v[:oldcount].sum()
            if cap>cur+9:continue
            coeff.append(v);bounds.append(max(cap,cur))
    if len(coeff)==0:return csr_matrix((0,len(rows))),np.zeros(0)
    return csr_matrix(np.array(coeff,dtype=float)),np.array(bounds)

def schedule_all(complete):
    mat,_=attrs(complete);reversedrows=reverse(complete);rev,_=attrs(reversedrows)
    for mode in (1,0,2):
        use,flag=assemble(mat,rev,mat,rev,np.zeros(0,'int64'),0,mode)
        for method in (0,2,1,3):
            ok,slots=edf(use,method)
            if ok:
                rows=complete.copy();rows[flag==1]=reversedrows[flag==1]
                return rows,slots
    return None

def neighborhood(cur,ids,gpool,rng,seconds,maxpool):
    old=cur[ids];fixed=np.delete(cur,ids,axis=0)
    nodes=old[old>=0]
    idx=np.full(n,-1,'int64');idx[nodes]=np.arange(len(nodes))
    candidates=[old]
    if gpool is not None:candidates.append(select_pool(gpool[0],idx,gpool[1],nodes))
    # Small angular groups around each current route, with different cuts on reduced
    # distance. The caps limit computation, and no pricing optimality is claimed.
    cent=np.array([xy[row[row>=0]].mean(axis=0) for row in old])
    for j in range(len(ids)):
        dist=np.linalg.norm(cent-cent[j],axis=1)*rng.uniform(.7,1.3,len(ids))
        group=old[np.argsort(dist)[:rng.integers(4,8)]]
        subset=group[group>=0]
        if len(subset)>61:continue
        rng.shuffle(subset)
        theta=rng.uniform(.24,.59)
        x,_,_,_=generate(subset,d,q,b,theta,4700,88000,9)
        candidates.append(x)
        # Deliberately price shorter loads around the depot as well.
        if np.linalg.norm(cent[j])<1.8:
            relevant=old[np.argsort(dist)[:4]]
            small=relevant[relevant>=0]
            x,_,_,_=generate(small,d,q,b,.59,3200,58000,7,12)
            candidates.append(x)
    rows=sorted_unique(np.vstack(candidates),len(old))
    data,price=attrs(rows)
    dual=np.r_[b,0][rows].sum(axis=1)
    residual=price-dual
    if len(rows)>maxpool:
        # Keep promising choices for every customer even in sparse regions.
        score=residual.copy()
        score[:len(old)]=-1e8
        score+=rng.normal(0,.052,len(score))
        take=np.full(len(rows),False)
        for i in nodes:
            ix=np.flatnonzero((rows==i).any(axis=1))
            best=ix[np.argsort(score[ix])[:10]]
            take[best]=True
        score[take]=-1e8
        which=np.sort(np.argsort(score)[:max(maxpool,take.sum())])
        rows=rows[which];price=price[which];residual=residual[which]
    cov=matrix(rows,nodes)
    cl,hi=cuts(fixed,rows,len(old))
    A=vstack([cov,cl],format='csr')
    lb=np.r_[np.ones(len(nodes)),np.zeros(len(hi))]
    ub=np.r_[np.ones(len(nodes)),hi]
    warm=np.r_[np.ones(len(old)),np.zeros(len(rows)-len(old))]
    # The constant per-customer potential cancels at any complete partition.
    obj=residual+np.asarray(cov.sum(axis=0)).ravel()*.05
    use=solve(obj,A,lb,ub,warm,seconds)
    if use is None:return None,len(rows),'no-incumbent'
    delta=sum(price[use])-sum(price[:len(old)])
    if delta>-1e-7:return None,len(rows),'equal'
    proposal=np.vstack([fixed,rows[use]])
    result=schedule_all(proposal)
    if result is None:
        return None,len(rows),'schedule'
    return result,len(rows),'better'

def run(folder,seconds,seed,source):
    rng=np.random.default_rng(seed)
    folder.mkdir(exist_ok=False)
    for f in ('verify.py','core.py','optimize.py','block_mip.py'):
        (folder/f).write_bytes((HERE/f).read_bytes())
    gpool=global_pool()
    config=dict(seed=seed,seconds=seconds,source=str(source),source_sha256=digest(source),hashes=TASK['hashes'])
    if gpool is not None:config['pool_sha256']=digest(HERE.parent/'pricing'/'pool.npz')
    (folder/'config.json').write_text(json.dumps(config,indent=2))
    cur,slots=read(source);prior=attrs(cur)[1].sum()
    start=time.monotonic();step=0;best=prior
    print('Initial bound',prior,flush=True)
    stats={}
    while time.monotonic()-start<seconds-1:
        info,prices=attrs(cur)
        weights=prices-np.r_[b,0][cur].sum(axis=1)
        weights=np.maximum(.05,weights+.15)**1.3
        anchor=rng.choice(len(cur),p=weights/weights.sum())
        cent=np.array([xy[row[row>=0]].mean(axis=0) for row in cur])
        if step%5==0:center=np.zeros(2)
        else:center=cent[anchor]
        dist=np.linalg.norm(cent-center,axis=1)
        idx=np.argsort(dist*rng.uniform(.8,1.3,len(cur)))[:rng.integers(8,16)]
        result,size,status=neighborhood(cur,idx,gpool,rng,1.3,4000)
        stats[status]=stats.get(status,0)+1
        if result is not None:
            cur,slots=result
            val=attrs(cur)[1].sum()
            assert val<best
            best=val
            f=folder/'proposal.json'
            f.write_text(json.dumps(packet(cur,slots)))
            assert abs(replay(f)['objective']-best)<1e-7
        step+=1
        print('block',step,size,status,'time',round(time.monotonic()-start,1),'best',best,'trips',len(cur),flush=True)
    (folder/'stats.json').write_text(json.dumps(stats,indent=2))
    if best<prior-1e-7:confirm(folder,prior)
    else:(folder/'result.json').write_text(json.dumps(dict(id=TASK['id'],status='no new candidate',prior_upper=prior,stats=stats,input_sha256=TASK['hashes']),indent=2))
if __name__=='__main__':run(HERE/sys.argv[1],float(sys.argv[2]),int(sys.argv[3]),Path(sys.argv[4]))
