used=0.
calls=0
wins=0
import numpy as np,time
from scipy import optimize as so
def setup(d,a):
    import freight28
    k,l,path,gate,limit,upper,profit,wait=freight28.market(d,a)
    n=d['orders'];ne=len(wait);nt=a['paths'].shape[2]; g=a['grids']
    cap=(g*a['capacity'][:,None])
    F=(a['fixed']+d['idle_charge']*a['capacity'])[:,None]*g
    w=a['vot']+d['waiting_charge'];dw=wait-wait[:,-1:]
    vals=profit+3*d['idle_charge']-w[k]*wait[:,-1][path].sum(1)
    K=k;pa=a['paths'].reshape(-1,3)
    p=(a['origin'][k]*d['receivers']+a['destination'][k])*nt+l
    assert np.array_equal(pa[p],path)
    return k,l,path,gate,limit,profit,wait,n,ne,cap,F,w,dw,vals,p,pa
from pathlib import Path
from scipy import sparse as sp
def prepare(d,a,s,info):
    k,l,path,gate,limit,profit,wait,n,ne,cap,F,w,dw,vals,p,pa=info
    x=s['flow']; f=s['choice'].argmax(1); ix=np.arange(ne)
    # Heuristic only. Multipliers of the all-links smooth relaxation of this input.
    b=np.array([11.33091, 1.295586, 3.03878, 2.126576, 16.771167, 0.982816, 1.672063, 13.926069, 1.926316, 1.691471, 1.684409, 3.519877, 7.683311, 9.758729, 3.39881, 1.075185, 1.80757, 16.632622, 12.723594, 0.767748, 2.6516, 1.771142, 9.806109, 6.56455, 2.048022, 17.165114, 5.746319, 11.270429, 1.428945, 12.362419, 2.368344, 9.319926, 13.909925, 0.717395, 2.591783, 3.803135, 1.339547, 18.211195, 9.521235, 11.739082, 3.131445, 1.136986, 5.261994, 13.328213, 4.358507, 2.547298, 4.139212, 8.756498, 9.88442, 3.141158, 3.407784, 14.710311, 1.63616, 16.436116, 7.34247, 8.852727, 7.840288, 2.259901, 1.00098, 1.53581, 2.011903, 0.552317, 17.014521, 2.614183, 21.491533, 1.799638, 7.920016, 5.255875, 8.54657, 7.781105, 10.589647, 20.621855, 18.199163, 2.688323, 1.001757, 1.325884, 5.598505, 10.26018, 7.316388, 4.295139, 20.433079, 14.773613, 3.039056, 2.620711, 20.455303, 0.951988, 0.853102, 2.594949, 2.132528, 8.511444, 2.355466, 2.054996, 24.096369, 1.232678, 1.298315, 7.879739, 1.826077, 1.32124, 5.51793, 5.614768, 10.380633, 3.557335, 0.890372, 18.381873, 0.808211, 22.434698, 7.436342, 17.116144, 2.608914, 2.038151, 6.437776, 5.79696, 1.356549, 11.067465, 0.772755, 2.136468, 12.288706, 1.275251, 12.309168, 1.728988, 1.884037, 1.105786, 9.718633, 3.010439, 7.13839, 6.120681, 1.939004, 10.630424, 1.538877, 15.780892, 5.147336, 0.897776, 1.777901, 3.13318, 7.197996, 1.118136, 4.818127, 1.882524, 9.4886, 2.188707, 3.85277, 11.184273])
    assert b.shape==(ne,) and np.isfinite(b).all()
    price=vals-b[pa].sum(1)[p]
    alpha=np.zeros(n);np.maximum.at(alpha,k,price)
    loads=sum(np.bincount(e,weights=x,minlength=ne)for e in path.T)
    # Low-frequency non-road links with no traffic are closed; the MIP may
    # reopen at full capacity. Lowering a high frequency closes all its traffic.
    moving=(a['mode']>0)&((f==2)|((f==0)&(loads<=1.e-8)))
    hi=np.where(moving,2,f)
    lo=np.where(moving,0,f)
    excess=dw[ix,hi][pa].sum(1)
    totalwait=wait[ix,hi][pa].sum(1)
    gain=vals-w[k]*excess[p]
    valid=(totalwait[p]<=limit+1.e-10)&(gain>0)
    # Warm columns per order. Keep split and partially served orders separate.
    kx=k[x>1.e-10];lx=l[x>1.e-10]
    old=np.full(n,-1,dtype=np.int32);old[kx]=lx
    special=(np.bincount(kx,minlength=n)>1)|((old>=0)&(np.bincount(k,weights=x,minlength=n)<a['q']-1.e-7))
    uniq=np.where(special,np.arange(n)+1,0)
    amb=(cap*np.maximum(0,b[:,None]-dw*w.min())-F)
    margin=amb.max(1)-amb[ix,f]
    priority=(margin+np.maximum(0,cap[ix,f]-loads)*b*(f==2)) / np.maximum(1,F[:,2]-F[:,0])
    return f,moving,hi,lo,price,old,uniq,gain,valid,priority,b

def grouped(d,a,s,info,prep,select,top,variant,seconds,force=False,maxchanges=8):
    k,l,path,gate,limit,profit,wait,n,ne,cap,F,w,dw,vals,p,pa=info
    f,moving,hi,lo,price,old,uniq,gain,valid,priority,b=prep
    ix=np.arange(ne)
    z=np.full((n,a['paths'].shape[2]),-1.e10)
    allowed=valid&(~((moving&~select&(f==0))[pa].any(1))[p])
    bias=variant[pa].sum(1)[p]
    z[k[allowed],l[allowed]]=(price-bias)[allowed]
    best=np.argpartition(-z,kth=top,axis=1)[:,:top]
    best[z[np.arange(n)[:,None],best]<-1.e7]=-1
    labels=np.column_stack([a['origin'],a['destination'],old,uniq,np.sort(best)])
    _,g=np.unique(labels,axis=0,return_inverse=True)
    g=g.ravel()
    q=a['q'];gq=np.bincount(g,weights=q)
    # Keep only candidate paths available to each order in the group.
    mask=np.zeros(z.shape,dtype=bool)
    aa,bb=np.nonzero(best>=0)
    mask[aa,best[aa,bb]]=True
    good=s['flow']>1.e-10
    include=allowed&(mask[k,l]|good)
    idx=np.flatnonzero(include)
    _,ii,groupvar=np.unique(g[k[idx]]*z.shape[1]+l[idx],return_index=True,return_inverse=True)
    edges=path[idx[ii]]
    group=g[k[idx[ii]]]
    nv=len(group);ng=len(gq)
    assert np.allclose(np.bincount(groupvar,weights=q[k[idx]]),gq[group])
    avg=np.bincount(groupvar,weights=q[k[idx]]*gain[idx])/gq[group]
    # Joint choose integer frequency and continuous shipment group routing.
    ids=np.flatnonzero(select)
    dyn=np.full(ne,-1);dyn[ids]=np.arange(len(ids))
    if not len(ids):return None
    nv2=nv+len(ids)
    c=np.r_[-avg,F[ids,2]-F[ids,0]]
    ub=cap[ix,f].copy();ub[ids]=0
    row=[group];col=[np.arange(nv)];val=[np.ones(nv)]
    for edge in edges.T:
        row.append(edge+ng);col.append(np.arange(nv));val.append(np.ones(nv))
    row.append(ids+ng);col.append(nv+np.arange(len(ids)));val.append(-cap[ids,2])
    # Each group using a given service is itself bounded by group mass times service activation.
    jj,tt=np.nonzero(select[edges]);e=edges[jj,tt]
    ge,inv=np.unique(group[jj]*ne+e,return_inverse=True)
    rr=ng+ne
    row.extend([rr+inv,rr+np.arange(len(ge))])
    col.extend([jj,nv+dyn[ge%ne]])
    val.extend([np.ones(len(jj)),-gq[ge//ne]])
    A=sp.csr_matrix((np.concatenate(val),(np.concatenate(row),np.concatenate(col))),shape=(rr+len(ge),nv2))
    rhs=np.r_[gq,ub,np.zeros(len(ge))]
    bounds=so.Bounds(0.,np.r_[gq[group],np.ones(len(ids))])
    print('joint',len(ids),ng,nv,top,seconds,flush=True)
    vec=np.zeros(nv2)
    vec[nv:]=np.where(f[ids]==2,-1.,1.)
    offset=(f[ids]==2).sum()
    dist=so.LinearConstraint(vec.reshape(1,-1),int(force)-offset,maxchanges-offset)
    # Two matched trials with identical columns. Give the external integer
    # solver additional blocks only if it improves value or ties faster.
    global used,calls,wins
    import os,sys,subprocess
    from types import SimpleNamespace
    ref=None;trial=None;work=time.monotonic()
    def valid(M):
        return M is not None and M.shape==c.shape and np.isfinite(M).all() and M.min()>=-2.e-6 and max(M-bounds.ub)<=2.e-6 and max(A@M-rhs)<=2.e-6 and int(force)-offset-1.e-6<=vec@M<=maxchanges-offset+1.e-6 and np.max(abs(M[nv:]-np.rint(M[nv:])))<=1.e-6
    go=False
    allot=min(34.,seconds*.40 if calls<2 else seconds*.72)
    if go:
        inp=Path('freq_in.npz');dst=Path('freq_out.npy')
        if dst.exists():dst.unlink()
        np.savez(inp,c=c,a=A.data,i=A.indices,p=A.indptr,r=rhs,ub=bounds.ub,v=vec,lo=int(force)-offset,hi=maxchanges-offset,nv=nv,secs=allot,init=(f[ids]==2).astype(float))
        try:
            pr=subprocess.run([sys.executable,'-B','-I',str(Path(__file__).with_name('freq_mip24.py')),'--block'],timeout=allot+6,stdin=subprocess.DEVNULL)
            if pr.returncode==0 and dst.exists():
                t=np.load(dst,allow_pickle=False)
                if valid(t):trial=t
        except subprocess.TimeoutExpired:pass
        finally:
            inp.unlink(missing_ok=True);dst.unlink(missing_ok=True)
        dt=time.monotonic()-work;calls+=1;used+=dt
    t0=time.monotonic()
    left=seconds-(t0-work)
    if left>2 and (trial is None or calls<=2 or not go):
        sec=min(allot,left) if go and calls<=2 else left
        hs=so.milp(c,integrality=np.r_[np.zeros(nv),np.ones(len(ids))],bounds=bounds,constraints=[so.LinearConstraint(A,-np.inf,rhs),dist],
                    options={'time_limit':float(sec),'mip_rel_gap':.00002,'presolve':True})
        if valid(hs.x):ref=hs.x
    hd=time.monotonic()-t0
    if go:
        a1=float(c@trial) if trial is not None else None
        a2=float(c@ref) if ref is not None else None
        if calls<=2 and a1 is not None and (a2 is None or a1<a2-.01 or (a1<=a2+.01 and dt<.8*hd)):wins+=1
        print('block comparison',calls,'gurobi',a1,round(dt,2),'highs',a2,round(hd,2),'wins',wins,flush=True)
    xs=[t for t in [ref,trial] if t is not None]
    if not xs:return None
    res=SimpleNamespace(x=min(xs,key=lambda t:float(c@t)))
    if res.x is None:return None
    h=f.copy();h[ids]=2*np.rint(res.x[nv:]).astype(int)
    flow=np.zeros(len(k))
    flow[idx]=np.clip(res.x[groupvar]/gq[group[groupvar]],0,1)*q[k[idx]]
    print('joint-active',np.where(h!=f)[0], 'value',flow@gain-F[ix,h].sum(),flush=True)
    return h,flow

def pack(a,info,h,x):
    k,l,path,gate,limit,profit,wait,n,ne,cap,F,w,dw,vals,p,pa=info
    ch=np.eye(3)[h];service=a['mode']>0
    wt=sum(np.bincount(e,weights=x*w[k],minlength=ne)for e in path.T)
    return dict(choice=ch,flow=x,active=(x[gate]>0).astype(float),weighted_load=wt[service,None]*ch[service])
def routing(d,a,info,h,x,b,deadline):
    k,l,path,gate,limit,profit,wait,n,ne,cap,F,w,dw,vals,p,pa=info
    ids=np.arange(ne);q=a['q']
    allowed=(wait[ids,h][pa].sum(1)[p]<=limit+1.e-10)
    reward=vals-w[k]*dw[ids,h][pa].sum(1)[p]
    allowed &= reward>0
    base=F[ids,h].sum()
    rhs=np.r_[q,cap[ids,h]]
    active=(x>0)&allowed
    best=(reward@x-base if np.all((x<=0)|allowed) else -np.inf)
    flow=x
    for it in range(22):
        T=deadline-time.time()
        if T<4:break
        gain=reward-b[pa].sum(1)[p]
        red=np.where(allowed,gain,-np.inf)
        high=np.zeros(n);np.maximum.at(high,k,red)
        # Price ALL 1.9M routes at current multipliers. Keep the best-priced
        # columns together with old flow support. No LP dual is reported.
        threshold=.025 if it==0 else (.015 if it<4 else .004)
        add=allowed&(red>1.e-9)&(red>=high[k]-threshold)
        idx=np.flatnonzero(active|add)
        if not len(idx):break
        cols=len(idx)
        A=sp.csc_matrix((np.ones(cols*4),np.column_stack((k[idx],n+path[idx])).astype('i4').ravel(),np.arange(cols+1,dtype='i4')*4),shape=(len(rhs),cols))
        res=so.linprog(-reward[idx],A_ub=A,b_ub=rhs,bounds=(0,None),method='highs-ds',
                        options={'time_limit':min(T-1,60.),'dual_feasibility_tolerance':1.e-7})
        if not res.success:break
        b=-res.ineqlin.marginals[n:]
        trial=np.zeros_like(x);trial[idx]=np.maximum(res.x,0.)
        gain=reward-b[pa].sum(1)[p]
        rc=gain+res.ineqlin.marginals[:n][k]
        violation=float(rc[allowed].max())
        score=reward@trial-base
        print('route',it,cols,round(score,5),round(violation,6),flush=True)
        if score>best+1.e-6:best=score;flow=trial
        if violation<=1.e-6:break
        active=(trial>1.e-10)|(allowed&(rc>1.e-6))
        if active.sum()>250000:
            active=(trial>1.e-10)
    return flow,b
def score(info,h,x):
    k,l,path,gate,limit,profit,wait,n,ne,cap,F,w,dw,vals,p,pa=info
    ix=np.arange(ne)
    return float((vals-w[k]*dw[ix,h][pa].sum(1)[p])@x-F[ix,h].sum())


def solve(n,d,a,out,deadline):
    import freight28
    assert n=='P0028-large'
    start=time.time()
    with np.load(Path(__file__).resolve().parents[1]/'runs'/(n+'_23')/'solution.npz',allow_pickle=False) as data:
        # verify() computes arithmetic residuals on binary values.
        s={k:data[k].astype(float) for k in data.files}
    check=freight28.verify(d,a,s)
    assert check['passed'],check
    best=check['objective']
    for p in Path(__file__).resolve().parents[1].joinpath('runs').glob(n+'_*/solution.npz'):
        try:
            with np.load(p,allow_pickle=False)as z:candidate={k:z[k].astype(float)for k in z.files}
            v=freight28.verify(d,a,candidate)
            if v['passed']and v['objective']>best:s=candidate;best=v['objective']
        except (KeyError,ValueError,IndexError,AssertionError):pass
    info=setup(d,a)
    prep=prepare(d,a,s,info)
    seen=set()
    history=[]
    rng=np.random.default_rng(241228+int(__import__("os").environ["OR_ATTEMPT"])*1381)
    att=0
    f=prep[0]
    seen.add(tuple(f))
    incumbent=s
    deadline=min(deadline,start+4060.)
    # First reprice every path under the start's fixed frequencies.
    x,b1=routing(d,a,info,f,s['flow'],prep[-1],min(deadline-8,start+90))
    if score(info,f,x)>best+1.e-5:
        z=pack(a,info,f,x)
        ok=freight28.verify(d,a,z)
        if ok['passed'] and ok['objective']>best:
            incumbent=z;best=ok['objective']
    while time.time()<deadline-21 and att<200:
        if incumbent is not s:
            s=incumbent
            prep=prepare(d,a,s,info)
        f,moving,hi,lo,price,old,uniq,gain,valid,priority,b=prep
        # Rotate global, terminal-centric, origin/destination and rated link exchanges.
        mode=att%9
        ids=np.flatnonzero(moving)
        if mode in (0,5):
            select=moving.copy()
        elif mode in (1,2,3):
            chosen=np.zeros(len(f),bool)
            # Shared approach/trunk or trunk/delivery pricing at a terminal.
            cent_a=([2,4,6,0,3,5,1,7][(att//9)%8] if mode==1 else rng.integers(8))
            cent_b=rng.integers(10)
            if mode!=3:
                chosen[np.arange(4)*8+cent_a]=True
                chosen[32+10*cent_a+np.arange(10)]=True
            if mode!=1:
                chosen[32+10*np.arange(8)+cent_b]=True
                chosen[112+3*cent_b+np.arange(3)]=True
            select=moving&chosen
        else:
            prop=.10+2*priority+.18*(f==0)
            cnt=min(len(ids),[16,23,30,42][att%4])
            sel=rng.choice(ids,cnt,replace=False,p=prop[ids]/prop[ids].sum())
            select=np.zeros(len(f),bool);select[sel]=True
        scale=[0.,.25,.60,.80,.12][att%5]
        variant=scale*(b1-b)+rng.normal(0.,scale*.27,len(f))
        top=4 if mode in (0,1,6,7) else 4 if mode in (2,4,8) else 2
        T=deadline-time.time()-15
        if T<3:break
        route_start=time.time()
        res=grouped(d,a,s,info,prep,select,top,variant,min(T,85 if mode in (0,5) else 34),force=att>0,maxchanges=12 if mode in (0,5) else 7)
        att+=1
        if res is None:continue
        h,flow=res
        if tuple(h) in seen:continue
        seen.add(tuple(h))
        baseline=score(info,h,flow)
        if baseline<best-30000:continue
        # Obtain the best shipment split on the new frequency pattern, pricing all paths.
        if deadline-time.time()>20:
            flow,b2=routing(d,a,info,h,flow,.7*b1+.3*b,min(deadline-8,time.time()+120))
        value=score(info,h,flow)
        history.append((att,value))
        print('frequency',att,value,best,round(time.time()-route_start,2),flush=True)
        if value>best+1.e-5:
            z=pack(a,info,h,flow)
            ok=freight28.verify(d,a,z)
            if ok['passed'] and ok['objective']>best+1.e-5:
                incumbent=z;best=ok['objective']
                if deadline-time.time()>20:b1=b2
                np.savez_compressed(Path(out)/'freight23_improved.npz',**incumbent)
                print('verified improvement',best,flush=True)
    return dict(solution=incumbent,method='Four-layer OD group service activation exchanges with all-path reduced-cost pricing and fixed-frequency routing LP',details=dict(block_solver_calls=calls,block_solver_seconds=used,block_solver_wins=wins,attempts=att,patterns=len(seen),objective=best,accepted=best>check['objective']+1.e-5))
