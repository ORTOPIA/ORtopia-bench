"""Recombine routes as binary substitutions in an incumbent, with optional restricted neighborhoods.
Run python -B recombine.py 110 16120. Produces regrouped.json only. Use save.py to validate.
"""
from improve161 import *
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import coo_matrix
import warnings
warnings.filterwarnings('ignore',message='Unrecognized options detected')
@njit(cache=True)
def evaluate(rows,D):
    value=np.empty(len(rows))
    for r in range(len(rows)):
        m=rows[r,0];u=N;t=0.;money=-2.3;load=0
        for j in range(1,m+1):
            v=rows[r,j]
            t+=D[u,v]
            assert t<=hi[v]+1e-7
            t=serve(v,t)
            if v<n:money+=profit[v]
            else:
                found=False
                for x in range(1,j):
                    if rows[r,x]==v-n:found=True
                assert found
            load+=q[v]
            assert 0<=load<=7
            u=v
        t+=D[u,N]
        assert load==0 and t<=meter[-1]+1e-7
        value[r]=money-.36*timeof(t)
    return value
def rows_from(p):
    r,m=decode(p)
    z=np.zeros((36,40),dtype=np.int16)
    for j,u in enumerate(m):
        z[j,0]=u;z[j,1:u+1]=r[j,1:u+1]
    return z
def load_pool():
    cached=root/'library.npz'
    if cached.exists():
        z=np.load(cached);return z['rows'],z['values']
    initial=rows_from(root/'solution.json')
    chunks=[initial,rows_from(root.parent/'solution.json'),rows_from(root.parent/'from_n1/solution.json')]
    chunks.extend(np.load(p) for p in sorted(root.glob('pool*.npy')))
    rows=np.concatenate(chunks)
    del chunks
    print('raw',len(rows),flush=True)
    rows=np.unique(rows,axis=0)
    values=evaluate(rows,D)
    print('unique paths',len(rows),flush=True)
    seen={}
    for k in np.argsort(-values):
        ids=rows[k,1:rows[k,0]+1]
        sig=np.sort(ids[ids<n]).tobytes()
        if sig not in seen:seen[sig]=int(k)
    keep=list(seen.values())
    rows=rows[keep];values=values[keep]
    np.savez(cached,rows=rows,values=values)
    return rows,values
def incidence(rows):
    used=(np.arange(rows.shape[1])[None,:]<=rows[:,0,None])&(np.arange(rows.shape[1])[None,:]>=1)&(rows<n)
    i,j=np.nonzero(used)
    return coo_matrix((np.ones(len(i)),(rows[i,j],i)),shape=(n,len(rows))).tocsc()
def rebuild(chosen,objective):
    seq=np.full((36,W),N,dtype=np.int64);lens=np.zeros(36,dtype=np.int64)
    for k,r in enumerate(chosen):
        lens[k]=r[0];seq[k,1:lens[k]+1]=r[1:lens[k]+1]
    assert len(chosen)==36
    encode(seq,lens,objective)
    (root/'regrouped.json').write_bytes((root/'trial.json').read_bytes())
def search_pool(limit,seed):
    rng=np.random.default_rng(seed)
    rows,values=load_pool()
    req=incidence(rows)
    init=rows_from(root/'solution.json')
    best=evaluate(init,D).sum()
    rebuild(init,best)
    print('unique sets',len(rows),'start',best,'load time',time.monotonic()-start,flush=True)
    it=0
    while time.monotonic()-start <limit-1:
        left=limit-(time.monotonic()-start)
        cur=incidence(init);base=evaluate(init,D)
        common=(cur.T@req).toarray()
        mapping=np.argmax(common,axis=0)
        # Assign each alternative to the existing vehicle sharing most requests.
        # Any incumbent can stay as-is; replacing it removes its prior orders.
        if it%4==3:
            mapping=np.argmax(common+rng.uniform(0,1.5,common.shape),axis=0)
        gain=values-base[mapping]
        cap=[14,35,100,25][it%4]
        active=(gain> -cap)&(gain!=0)
        if it%4==0:active&=common.max(axis=0)>=4
        alt=np.where(active)[0]
        parent=mapping[alt]
        from scipy.sparse import vstack
        group=coo_matrix((np.ones(len(alt)),(parent,np.arange(len(alt)))),shape=(36,len(alt))).tocsc()
        A=vstack((group,req[:,alt]-cur[:,parent]),format='csc')
        rhs=np.r_[np.ones(36),1-np.asarray(cur.sum(axis=1)).ravel()]
        c=-gain[alt];bt=min(18 if it%4==0 else 28,max(1,left-.5))
        res=milp(c,integrality=np.ones(len(c),dtype=np.uint8),bounds=Bounds(0,1),
             constraints=LinearConstraint(A,-np.inf,rhs),options={'threads':1,'parallel':False,'time_limit':bt,'mip_rel_gap':.00001})
        print(it,len(alt),'restricted solve',res.status,res.fun,'seconds',round(time.monotonic()-start,2),flush=True)
        if res.x is not None:
            chosen=alt[res.x>.5]
            trial=init.copy()
            trial[mapping[chosen]]=rows[chosen]
            score_now=evaluate(trial,D).sum()
            if score_now>best+1.e-6:
                best=score_now;init=trial
                rebuild(init,best)
                print('regrouped',best,flush=True)
        it+=1
        if it>60:break
if __name__=='__main__':search_pool(float(sys.argv[1]),int(sys.argv[2]))

