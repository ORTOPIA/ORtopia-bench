"""Cut off exchange portfolios violating unload time windows; repair promising sets."""
from tail4 import repair
from trade import *
def envelope(rows):
    x,_=attrs(rows);y,_=attrs(reverse(rows))
    ok1=x[:,0]<=506;ok2=y[:,0]<=506
    top=np.maximum(np.where(ok1,x[:,1],-1),np.where(ok2,y[:,1],-1))
    return np.column_stack((np.minimum(x[:,0],y[:,0]),top//6+1,x[:,3])).astype(np.int64)
def critical(env,limit,count):
    E,D,W=env.T;L=np.unique(E);R=np.unique(D)
    demand=((E[:,None]>=L)*W[:,None]).T.astype(float)@(D[:,None]<=R).astype(float)
    slack=demand+L[:,None]-R[None,:]
    pairs=[]
    for k in range(count):
        i,j=np.unravel_index(slack.argmax(),slack.shape)
        if slack[i,j]<limit:break
        pairs.append((L[i],R[j],float(slack[i,j])))
        slack[np.ix_(abs(L-L[i])<=7,abs(R-R[j])<=8)]-=18
    return pairs
def combine_moves(cur,moves,rng,stats,deadline):
    if not moves:return None
    M=len(moves);C=len(cur)
    ids=np.zeros((C,M))
    cost=np.zeros(M)
    rows=[cur]
    headings=[]
    for k,(remove,add,delta) in enumerate(moves):
        ids[remove,k]=1;cost[k]=delta
        rows.append(add);headings.extend([k]*len(add))
    if min(cost)>=-1e-7:return None
    headings=np.array(headings)
    stacked=np.vstack(rows)
    env=envelope(stacked)
    # Aggregate the change of each move on a new set of intervals.
    A=ids.copy();U=np.ones(C)
    tested=set()
    def add_cuts(A,U,pairs,cap):
        pairs=[p for p in pairs if (p[0],p[1],cap) not in tested]
        if not pairs:return A,U
        L,R,_=np.array(pairs).T
        v=(env[:,0,None]>=L)*(env[:,1,None]<=R)*env[:,2,None]
        effect=np.zeros((M,len(pairs)))
        np.add.at(effect,headings,v[C:])
        effect-=ids.T@v[:C]
        limits=np.maximum(0.,R-L+cap-v[:C].sum(axis=0))
        for l,r,c in pairs:tested.add((l,r,cap))
        return np.vstack((A,effect.T)),np.r_[U,limits]
    A,U=add_cuts(A,U,critical(env[:C],9,16)+[(l,r,0) for l,r in ((74,445),(74,439),(68,445),(80,445),(87,445))],14)
    for iteration in range(14):
        if time.monotonic()>deadline:break
        stats['portfolio_models']+=1
        pick=solve(cost,csr_matrix(A),np.full(len(U),-1.e6),U,np.zeros(M),.105)
        if pick is None or cost[pick].sum()>-1.e-7:break
        enabled=np.zeros(M,dtype=bool);enabled[pick]=True
        selection=np.r_[ids[:,pick].sum(axis=1)<.5,enabled[headings]]
        candidate=stacked[selection]
        violating=critical(env[selection],15,9)
        if violating:
            n0=len(U)
            A,U=add_cuts(A,U,violating,14)
            if len(U)>n0:
                stats['window_cuts']+=len(U)-n0
                continue
        trial=schedule_all(candidate)
        if trial is not None:
            stats['edf_accept']+=1;return trial
        patched=repair(candidate)
        if patched is not None:
            stats['dp_accept']+=1;return patched
        stats['dp_failed']+=1
        # This is a model for choosing heuristic proposals. Tightening by
        # one slot may exclude valid exchanges and has no role in any bound.
        tighter=critical(env[selection],12,7)
        A,U=add_cuts(A,U,tighter,13 if iteration<7 else 12)
        row=np.where(enabled,1.,-1.)
        A=np.vstack((A,row));U=np.r_[U,len(pick)-1]
    if time.monotonic()>deadline:return None
    # Try individual reductions with the new interleaver before the older
    # pairwise fallback. This keeps search costs bounded late in the run.
    for j in np.argsort(cost)[:9]:
        if cost[j]>-1.e-7:break
        hold=ids[:,j]<.5
        sol=repair(np.vstack((cur[hold],moves[j][1])))
        if sol is not None:stats['single_dp_accept']+=1;return sol
    return portfolio(cur,moves,rng)

