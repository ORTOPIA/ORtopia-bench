"""P0416. Dualize request uniqueness and solve two trunk longest paths exactly.

Each freight train must traverse one of two trunks. Every feasible timetable
projects to two valid sequences of (trunk time, direction, request). For a
given visit we maximize revenue over the two terminal times independently,
enforcing passenger conflicts and dropping freight-freight conflicts on the
approaches only. For arbitrary nonnegative request prices, the sum of all
prices plus the two longest path weights after subtracting each visit's
request price bounds the original timetable from above. The LP generates
candidate prices only. Certification reprices ALL visits and runs exact
fixed-point longest paths, rounded down only at the end (integral objective).
"""
from pathlib import Path
import time, io, hashlib, base64, json
import numpy as np
from scipy import optimize as opt, sparse


def anchor():
    b=Path(__file__).with_name('rail23warm.json').read_bytes()
    assert hashlib.sha256(b).hexdigest()=='3586fad10dbced38728e0f5b37c40b4cb30f700fdc69a2ebdf560995bd01360c'
    with np.load(io.BytesIO(base64.b64decode(json.loads(b)['npz_base64'])),allow_pickle=False) as z:
        return {k:z[k] for k in z.files}


def visits(d,a):
    nr=len(a['profit'])
    H=int(d['horizon'])+1
    trk=a['track'].reshape(-1,3)
    dur=a['travel'][trk]
    leg=dur[:,:2]+a['dwell'].reshape(-1,2)
    ext=a['extra'].reshape(-1,2)
    length=dur.sum(1).reshape(-1,2)
    base=a['profit'][:,None]-(length-length.min(1)[:,None])*a['route_price'][:,None]
    sgap=np.maximum(a['arrival_gap'],a['departure_gap'])
    ogap=a['travel']+a['opposing_gap']
    trunk=trk[:2,1]
    assert np.all(trk[:,1]==np.tile(trunk,nr)) and trunk[0]!=trunk[1]
    # All prices/penalties and all times in this instance are integral.
    assert np.all(base<=10000) and np.all(a['wait_price']>=0) and np.all(a['shift_price']>=0)
    fixed=np.zeros((2,len(sgap),H),bool)
    for edge,tm,dr in zip(a['passenger_edge'],a['passenger_time'],a['passenger_east']):
        for di in (0,1):
            gap=sgap[edge] if di==dr else ogap[edge]
            fixed[di,edge,max(0,tm-gap+1):tm+gap]=True
    arcs=[]
    for r in range(2*nr):
        i=r//2
        di=a['east'][i]
        target=a['target'][i]
        flex=a['flex'][i]
        start=max(0,target-flex)+leg[r,0]
        stop=min(H-dur[r,1],target+flex+leg[r,0]+ext[r,0]+1)
        tm=np.arange(start,stop)
        tm=tm[~fixed[di,trk[r,1],tm]]
        if not len(tm):continue
        revenue=np.full(len(tm),base.ravel()[r],dtype=np.int64)
        for j in (0,1):
            wait=np.arange(1+ext[r,j])
            edge=trk[r,j*2]
            t=tm[:,None]+(2*j-1)*(leg[r,j]+wait[None,:])
            cost=np.broadcast_to(wait[None,:]*a['wait_price'][i],t.shape).copy()
            ok=(t>=0)&(t+a['travel'][edge]<H)&(~fixed[di,edge,t.clip(0,H-1)])
            if j==0:
                shift=abs(t-target)
                cost+=a['shift_price'][i]*shift
                ok &= shift<=flex
            cost[~ok]=1000000
            revenue-=cost.min(1)
        # Skipping a nonpositive visit can never decrease an upper bound.
        use=revenue>0
        node=(2*(r%2)+di)*H+tm[use]
        arcs.append(np.column_stack((node,np.full(len(node),i),revenue[use])))
    gaps=np.column_stack((sgap[trunk],ogap[trunk]))
    return np.vstack(arcs).T.copy(),gaps,H


def integer_dp(arcs,gaps,H,price,scale=1000000):
    node,i,revenue=arcs
    assert np.all((price>=0)&(price<=10**11)) and price.dtype==np.int64 and len(price)<100000 and H<=10000
    assert revenue.dtype==np.int64 and revenue.max()<100000
    weight=np.zeros(4*H,dtype=np.int64)
    np.maximum.at(weight,node,revenue*scale-price[i])
    weight=weight.reshape(2,2,H)
    cert=[]
    for k,(same,opposite) in enumerate(gaps):
        best=np.zeros((2,H+1),dtype=np.int64)
        for j in range(H):
            v=best[:,j]
            pred=np.maximum(best[:,max(0,j+1-same)],best[::-1,max(0,j+1-opposite)])
            best[:,j+1]=np.maximum(v,pred+weight[k,:,j])
        cert.append(int(best[:,-1].max()))
    total=int(price.sum())+sum(cert)
    return total//scale,total,cert


def optimize(arcs,gaps,H,nr,deadline):
    node,req,profit=arcs
    nn=4*H
    block=np.arange(nn)
    minute=block%H
    gap=gaps[block//(2*H)]
    # Columns: request prices, visit rewards, cumulative route values and two terminal values.
    val=nr+nn
    size=nr+2*nn+2
    cost=np.zeros(size)
    cost[:nr]=1;cost[-2:]=1
    rows=[];cols=[];weights=[]
    for idx in (0,1,2):
        here=idx*nn+block
        rows.append(here);cols.append(val+block);weights.append(-np.ones(nn))
        if idx==0:
            valid=minute>0
            rows.append(here[valid]);cols.append(val+block[valid]-1);weights.append(np.ones(valid.sum()))
        else:
            rows.append(here);cols.append(nr+block);weights.append(np.ones(nn))
            valid=minute>=gap[:,idx-1]
            old=block-gap[:,idx-1]
            if idx==2:old+=H*(1-2*((block//H)%2))
            rows.append(here[valid]);cols.append(val+old[valid]);weights.append(np.ones(valid.sum()))
    end_rows=3*nn+np.arange(4)
    rows.extend((end_rows,end_rows));cols.extend((val+H*(1+np.arange(4))-1,size-2+np.arange(4)//2))
    weights.extend((np.ones(4),-np.ones(4)))
    base=sparse.csr_matrix((np.concatenate(weights),(np.concatenate(rows),np.concatenate(cols))),shape=(3*nn+4,size))
    # Start with the best few visits per time and direction. Reprice all discarded visits
    # after each LP; only integer_dp() on the full visit set can provide a reported bound.
    choices=np.zeros((nn,nr),dtype=np.int16)
    choices[node,req]=profit
    threshold=np.partition(choices,-6,axis=1)[:,-6]
    keep=profit>=threshold[node]
    del choices
    best=10**20
    price=np.zeros(nr,dtype=np.int64)
    yield price.copy(), integer_dp(arcs,gaps,H,price),0
    for it in range(25):
        T=deadline-time.time()
        if T<2:break
        m=int(keep.sum())
        matrix=sparse.csr_matrix((-np.ones(m*2),(np.tile(np.arange(m),2),np.r_[req[keep],nr+node[keep]])),shape=(m,size))
        res=opt.linprog(cost,A_ub=sparse.vstack((base,matrix),format='csr'),b_ub=np.r_[np.zeros(base.shape[0]),-profit[keep]],bounds=(0,None),method='highs-ds',options={'time_limit':max(.2,min(T-1,170.))})
        if not res.success:break
        price=np.rint(res.x[:nr].clip(0,10000)*1000000).astype(np.int64)
        cert=integer_dp(arcs,gaps,H,price)
        extra=profit>res.x[req]+res.x[nr+node]+1.e-6
        print('trunk_dual',it,m,res.fun,cert,int(extra.sum()),flush=True)
        if cert[1]<best:
            best=cert[1]
            yield price.copy(),cert,it+1
        if not extra.any():break
        keep |= extra


def solve(n,d,a,out,deadline):
    assert n=='P0416-large'
    s=anchor()
    arcs,gaps,H=visits(d,a)
    for price,(bound,total,paths),step in optimize(arcs,gaps,H,len(a['target']),deadline):
        np.savez_compressed(Path(out)/'rail23_certificate.npz',price=price,paths=np.array(paths,dtype=np.int64),scale=np.int64(1000000))
    return dict(bound=int(bound),solution=s,method='Lagrangian unique-request prices with two trunk-path DPs; full integer repricing; passenger-aware schedules',details=dict(price_sum=int(price.sum()),longest_paths=paths,scale=1000000,numerator=total,iterations=step))
