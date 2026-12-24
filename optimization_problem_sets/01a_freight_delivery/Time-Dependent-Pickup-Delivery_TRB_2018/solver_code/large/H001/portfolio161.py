"""Build exchange routes for all customers. Use the LP only to select columns for a binary portfolio."""
from recombine import *
from price161 import diversify
import improve161 as imp
from scipy.optimize import linprog
from scipy.sparse import vstack
@njit(cache=True)
def exchanges(init,D,shadow,seed):
    np.random.seed(seed)
    early=np.empty(W);late=np.empty(W);load=np.empty(W,dtype=np.int64)
    out=np.zeros((120000,40),dtype=np.int16);cnt=0
    for k in range(len(init)):
        s0=np.full(W,N,dtype=np.int64)
        l0=init[k,0];s0[1:l0+1]=init[k,1:l0+1]
        picks=np.empty(l0//2,dtype=np.int64);at=0
        for i in range(1,l0+1):
            if s0[i]<n:picks[at]=s0[i];at+=1
        # Each route can release one or two requests. The incoming jobs may be
        # occupied by another vehicle. The binary model must balance all transfers.
        for t1 in range(-1,len(picks)):
            for t2 in range(t1,len(picks)):
                if t1<0 and t2>=0:continue
                seq=s0.copy();m=l0
                if t1>=0:m=drop(seq,m,picks[t1])
                if t2>t1:m=drop(seq,m,picks[t2])
                tr=polish(seq,m,early,late,load,D)
                active=np.zeros(n,dtype=np.uint8)
                for x in seq[1:m+1]:
                    if x<n:active[x]=1
                cand=np.zeros(n);pi=np.empty(n,dtype=np.int64);di=pi.copy()
                for x in range(n):
                    if active[x]:continue
                    tt,i,j=insert(seq,m,early,late,load,x,D)
                    if i>=0:
                        cand[x]=max(.001,profit[x]-shadow[x]-(tt-tr)*.68+np.random.random()*2)
                        pi[x]=i;di[x]=j
                for z in range(8 if t2>t1 else 15):
                    x=np.argmax(cand)
                    if cand[x]==0 or cnt+2>=len(out):break
                    cand[x]=0.
                    work=seq.copy();add(work,m,x,pi[x],di[x])
                    mm=m+2;ret=envelope(work,mm,early,late,load)
                    out[cnt,0]=mm;out[cnt,1:mm+1]=work[1:mm+1];cnt+=1
                    if t2==t1 and z>=3:continue
                    y0=-1;pri=-1e5;ii=-1;jj=-1
                    for y in range(n):
                        if y==x or active[y]:continue
                        ty,i,j=insert(work,mm,early,late,load,y,D)
                        if i>=0:
                            val=profit[y]-shadow[y]-.45*(ty-ret)+np.random.random()
                            if val>pri:y0=y;pri=val;ii=i;jj=j
                    if y0>=0:
                        add(work,mm,y0,ii,jj)
                        mm+=2
                        polish(work,mm,early,late,load,D)
                        out[cnt,0]=mm;out[cnt,1:mm+1]=work[1:mm+1];cnt+=1
    return out[:cnt]
def save_new(chosen,objective):
    seq=np.full((36,W),N,dtype=np.int64);lens=np.zeros(36,dtype=np.int64)
    for k,r in enumerate(chosen):
        lens[k]=r[0];seq[k,1:lens[k]+1]=r[1:lens[k]+1]
    assert len(chosen)==36
    folder=root/'portfolio';folder.mkdir(exist_ok=True)
    oldroot=imp.root
    try:
        imp.root=folder
        imp.encode(seq,lens,objective)
    finally:imp.root=oldroot
    (root/'regrouped.json').write_bytes((folder/'trial.json').read_bytes())
def compress(rows,values):
    keep=[];seen=set()
    for k in np.argsort(-values):
        ids=rows[k,1:rows[k,0]+1]
        sig=np.sort(ids[ids<n]).tobytes()
        if sig not in seen:seen.add(sig);keep.append(k)
    return rows[keep],values[keep]
def optimize(limit,seed):
    def elapsed():return time.monotonic()-start
    rng=np.random.default_rng(seed)
    init=rows_from(root/'stage1'/'solution.json')
    rows,vals=load_pool()
    best=evaluate(init,D).sum()
    save_new(init,best)
    print('base sets',len(rows),best,elapsed(),flush=True)
    shadow=np.zeros(n)
    for part in range(9):
        if elapsed()>limit-12:break
        if part>0:
            if part%2:
                extra=exchanges(init,D,shadow,seed+part)
            else:
                extra=diversify(init,D,shadow,seed+part,180)
            np.save(root/f'exchange_{part}.npy',extra)
            print('additional routes',len(extra),'time',elapsed(),flush=True)
            rows,vals=compress(np.vstack([rows,extra]),np.r_[vals,evaluate(extra,D)])
        req=incidence(rows)
        assert req.data.max()==1
        cover=np.asarray(req.sum(axis=1)).ravel()
        print('part',part,'sets',len(rows),'covered',sum(cover>0),'seconds',round(elapsed(),3),flush=True)
        b=np.ones(n)
        # Continuous dual prices are for this library only. No global upper bound.
        lp=linprog(-vals,A_ub=req,b_ub=b,A_eq=np.ones((1,len(vals))),b_eq=[36],method='highs-ds',
              options={'threads':1,'parallel':False,'time_limit':min(9,max(.3,limit-elapsed()))})
        if lp.success:
            shadow=np.maximum(0,-lp.ineqlin.marginals)
            excess=shadow@req-lp.eqlin.marginals[0]-vals
            print('pool LP',-lp.fun,'incumbent',best,'time',elapsed(),flush=True)
            if -lp.fun-best<1.e-6:continue
        else:
            excess=-vals*.06
        # For each attempted update, a variable can substitute at most one
        # incumbent vehicle. Changes are applied together, including lost jobs.
        for turn in range(2):
            if elapsed()>limit-2:break
            if turn==1 and lp.success and -lp.fun-best<1e-6:break
            count=[750,2800][turn]
            idx=np.argsort(excess+turn*rng.uniform(0,.25,len(rows)))[:count]
            cur=incidence(init);base=evaluate(init,D)
            common=(cur.T@req[:,idx]).toarray()
            parent=(common+rng.uniform(0,.45,common.shape)).argmax(axis=0)
            useful=(np.abs(vals[idx]-base[parent])>1.e-8)|(common.max(axis=0)*2!=rows[idx,0])
            idx=idx[useful];parent=parent[useful]
            if not len(idx):continue
            changes=vals[idx]-base[parent]
            group=coo_matrix((np.ones(len(idx)),(parent,np.arange(len(idx)))),shape=(36,len(idx))).tocsc()
            A=vstack((group,req[:,idx]-cur[:,parent]),format='csc')
            rhs=np.r_[np.ones(36),1-np.asarray(cur.sum(axis=1)).ravel()]
            bt=min([5,10][turn],max(.2,limit-elapsed()-1))
            res=milp(-changes,integrality=np.ones(len(idx),dtype=np.uint8),bounds=Bounds(0,1),
              constraints=LinearConstraint(A,-np.inf,rhs),options={'threads':1,'parallel':False,'time_limit':bt,'mip_rel_gap':.00001})
            print('binary',turn,len(idx),res.status,res.fun,'seconds',round(elapsed(),3),flush=True)
            if res.x is None:continue
            chosen=np.flatnonzero(res.x>.5)
            trial=init.copy();trial[parent[chosen]]=rows[idx[chosen]]
            v=evaluate(trial,D).sum()
            if v>best+1e-6:
                best=v;init=trial;save_new(init,best)
                print('regrouped',best,'changed',len(chosen),flush=True)
        shadow*=rng.uniform(.6,.94) if part%2==0 else 1.0
    print('final',best,elapsed(),flush=True)
if __name__=='__main__':optimize(float(sys.argv[1]),int(sys.argv[2]))

