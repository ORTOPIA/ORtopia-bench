"""Full-instance route pool, priced by the pointwise minimum cost of one complete trip."""
import os,sys,json,io,base64,time,warnings
from pathlib import Path
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS','NUMBA_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[k]='1'
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
base=here.parent
for k in ('TMPDIR','TMP','TEMP','NUMBA_CACHE_DIR'):os.environ[k]=str(here)
sys.path.insert(0,str(base/'upper'))
from model import np,decode,encode,T,C,S,q,lo,hi,M,N,FIX,task,sha
from verify import verify,checker
from scipy.optimize import linear_sum_assignment,milp,Bounds,LinearConstraint
from scipy.sparse import csc_matrix
from scipy.optimize._highspy._core import _Highs
from numba import njit
assert __debug__
def read(p):return json.loads(p.read_bytes())
def current():
    d=read(base.parents[1]/'continuation161.json')['instances']['P0494-large']
    candidate=base.parents[1]/d['candidate'];strict=read(candidate.parent/'verified.json')
    assert strict['passed'] and strict['strict'] and strict['objective']==d['upper_bound']
    file=candidate.parent/'solution.npz'
    assert sha(file)==read(candidate.parent/'result.json')['raw_candidate_sha256']
    with np.load(file) as x:r=decode(x)
    assert abs(encode(r)[1]-d['upper_bound'])<1.e-6
    return d,r,file
def tax(knots):
    rates=np.concatenate([p*256+(q-p)*256*np.arange((v-u)*256,dtype=np.int64)//((v-u)*256) for (u,p),(v,q) in zip(knots,knots[1:])])
    return np.r_[0,np.cumsum(rates)]/65536.
@njit(cache=True)
def G(tab,x):
    v=x*256.;i=int(v)
    if i>=len(tab)-1:return tab[-1]
    return tab[i]+(v-i)*(tab[i+1]-tab[i])
@njit(cache=True)
def price_all(arr,sizes,T,C,S,lo,hi,tab):
    n=len(S);rows=len(arr)
    costs=np.empty(rows);duration=np.empty(rows);start=np.empty(rows)
    breaks=np.empty(32)
    for k in range(rows):
        p=n;d=0.;cash=0.;j=0
        for a in range(sizes[k]):
            i=arr[k,a]
            d+=T[p,i];cash+=C[p,i]
            breaks[j]=lo[i]-d;breaks[j+1]=hi[i]-d
            d+=S[i];p=i;j+=2
        d+=T[p,n];cash+=C[p,n];duration[k]=d
        best=1.e30;at=0.
        for ix in range(j+109):
            x=breaks[ix] if ix<j else (ix-j)*4.
            if x<0.:continue
            v=cash+G(tab,x+d)-G(tab,x)
            for h in range(0,j,2):v+=3.*max(0.,breaks[h]-x,x-breaks[h+1])
            if v<best:best=v;at=x
        costs[k]=best;start[k]=at
    return costs,duration,start
def value(pool,tab):
    ar=np.full((len(pool),16),-1,np.int32)
    for i,p in enumerate(pool):ar[i,:len(p)]=p
    return price_all(ar,np.array(list(map(len,pool)),np.int32),T,C,S,lo,hi,tab)
def flatten(r):return [tuple(map(int,p)) for row in r for p in row]
def coverage():
    covered=np.zeros(N,np.int64);sets=set()
    for f in sorted((base/'lower').glob('round_*/route_seeds_*.npz')):
        with np.load(f) as z:
            sets.update(tuple(sorted(int(i) for i in row if i>=0)) for row in z['routes'])
    for ids in sets:
        covered[list(ids)]+=1
    return covered
def complements(paths,near,rng,counts,amount=30):
    """Expose both halves of rare-task exchanges, including two-for-one moves."""
    owner={i:p for p in paths for i in p}
    assert len(owner)==N
    out=set()
    targets=np.argsort(counts+.99*rng.random(N))[:amount]
    for a in targets:
        i=int(a);p=owner[i]
        x=tuple(v for v in p if v!=i)
        room=16-int(q[list(x)].sum())
        for k in near[i,:32]:
            j=int(k);r=owner[j]
            if i in r:continue
            free=16-int(q[list(r)].sum())
            for group in [(j,)]+[(j,b)for b in r if b!=j]:
                w=int(q[list(group)].sum())
                if w>room or free+w<q[i]:continue
                y=tuple(v for v in r if v not in group)
                for pos in range(len(y)+1):out.add(y[:pos]+(i,)+y[pos:])
                for pos in range(len(x)+1):
                    out.add(x[:pos]+group+x[pos:])
                    if len(group)==2:out.add(x[:pos]+tuple(reversed(group))+x[pos:])
    return out
def historic():
    pool=set()
    for k in ('upper','early','escapes','partition','two_wave'):
        for f in sorted((base/k).glob('round_*/solution.npz')):
            with np.load(f)as z:pool.update(flatten(decode(z)))
    for f in sorted((base/'lower').glob('round_*/route_seeds_*.npz')):
        with np.load(f)as z:
            for row in z['routes']:
                p=tuple(int(i)for i in row if i>=0)
                if p and len(set(p))==len(p) and q[list(p)].sum()<=16:pool.add(p)
    return pool
def extend(pool,paths,near,rng,drop=1,close=12):
    candidates=set(pool);candidates.update(paths)
    for row in paths:
        load=int(q[list(row)].sum())
        for ix in range(len(row)):
            a=row[ix]
            cut=row[:ix]+row[ix+1:]
            if len(cut)>0:candidates.add(cut)
            room=16-load+q[a]
            for val in near[a,:close]:
                v=int(val)
                if v in row or q[v]>room:continue
                for j in range(len(cut)+1):
                    candidates.add(cut[:j]+(v,)+cut[j:])
            if drop>=2 and len(row)>=3:
                j=int(rng.integers(0,len(row)-1))
                v=cut[j];stub=cut[:j]+cut[j+1:]
                candidates.add(stub)
                for idx in near[a,:close]:
                    b=int(idx)
                    if b in row or q[b]>room+q[v]:continue
                    for h in range(len(stub)+1):
                        candidates.add(stub[:h]+(b,)+stub[h:])
        if load<16:
            for a in row:
                for val in near[a,:close]:
                    v=int(val)
                    if v in row or q[v]+load>16:continue
                    for j in range(len(row)+1):candidates.add(row[:j]+(v,)+row[j:])
    return sorted(candidates)
def compress(arr,tab,required):
    price,duration,start=value(arr,tab)
    top={}
    for i,p in enumerate(arr):
        key=tuple(sorted(p))
        if key not in top or price[i]<price[top[key]]:top[key]=i
    ix=np.array(sorted(set(top.values()).union(i for i,p in enumerate(arr) if p in required)))
    return [arr[i] for i in ix],price[ix],duration[ix],start[ix]
def master(pool,price,count,seconds,limit_changes=None,old=None,flex=0):
    rows=[];cols=[]
    for i,p in enumerate(pool):
        rows.extend(p);cols.extend([i]*len(p));rows.append(N);cols.append(i)
    b=[1.]*N+[count]
    low=list(b);high=list(b)
    low[-1]-=flex;high[-1]+=flex
    if limit_changes:
        for i,p in enumerate(pool):
            if p not in old:rows.append(N+1);cols.append(i)
        low.append(0.);high.append(float(limit_changes))
    mat=csc_matrix((np.ones(len(rows)),(rows,cols)),shape=(len(low),len(pool)))
    h=_Highs()
    for k,v in (('output_flag',False),('threads',1),('time_limit',float(seconds)),('mip_rel_gap',1.e-6)):
        h.setOptionValue(k,v)
    n=len(pool);ix=np.arange(n,dtype=np.int32)
    h.addRows(len(low),np.asarray(low,np.float64),np.asarray(high,np.float64),0,np.zeros(len(low)+1,np.int32),np.empty(0,np.int32),np.empty(0,np.float64))
    h.addCols(n,np.asarray(price,np.float64),np.zeros(n),np.ones(n),mat.nnz,mat.indptr,mat.indices,mat.data)
    h.changeColsIntegrality(n,ix,np.ones(n,np.uint8))
    if old:
        seed=np.array([float(p in old) for p in pool])
        assert seed.sum()==count
        h.setSolution(n,ix,seed)
    h.run()
    x=np.asarray(h.getSolution().col_value)
    if len(x)!=n:return None
    chosen=np.flatnonzero(x>.5)
    exact=sorted(i for k in chosen for i in pool[k])
    if abs(len(chosen)-count)>flex or exact!=list(range(N)):return None
    return chosen

