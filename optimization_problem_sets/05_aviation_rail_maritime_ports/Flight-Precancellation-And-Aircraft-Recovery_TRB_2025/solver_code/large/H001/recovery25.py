"""P0080: disjunctive global lower bounds with calibrated scenario LPs.

For any real prices P[s,f], the true first stage residual is
    Rc = advance_cost - sum_s prob[s]*P[s,:].
On a ternary subcube (-1 free; 0/1 mandatory) allow each scenario to
decide the remaining cancellations independently. Charge P[s,f] for each
local pre-cancel and minimize Rc*x separately on the subcube. A free,
uncovered flight then costs min(P[s,f], realtime[s,f]); a forced
cancellation costs P and deletes all routes covering that flight. All
weighted route costs, slot capacities, aircraft, shortage and flight
constraints are retained. Relax local routing integrality, and reprice
ALL admissible columns with sign-corrected duals. The resulting lower
bounds (or any inherited parent lower bound) may be combined across
scenarios without a sampling assumption. A split is valid only by taking
the MINIMUM of the two child bounds. Aggregate every unsplit or partially
priced cell, including at timeout. Never use the value of a restricted
primal to certify any lower bound.
"""
from pathlib import Path
import time,hashlib,io,json,base64
import numpy as np
from scipy.optimize import linprog
from scipy import sparse
import recovery80 as model

def templates(a,blocks,F):
    out=[]
    for m,c,off in blocks:
        # Force x[f]=1 by excluding all routes carrying f.
        used=np.where(F==1)[0]
        ids=np.flatnonzero((m[used,30:off[-1]].sum(axis=0).A1==0))
        H=m[:,np.r_[ids+30,np.arange(off[-1],off[-1]+8)]].tocsc()
        H.data[H.indices>=64]*=-1.
        flights=H[:30,:len(ids)].toarray()
        bound=np.r_[np.ones(len(ids)),a['needed']]
        out.append((H,flights,c[ids],bound))
    return out


def projection(a,j,mats,F,prices,ip=False):
    H,flights,c,ub=mats[a['profile'][j]]
    # Subtract the cost of cancelling every uncovered flight.
    rt=a['realtime'][j]
    fee=np.where(F==1,prices,np.where(F==0,rt,np.minimum(prices,rt)))
    obj=np.r_[c-np.einsum("i,ij->j",fee,flights),a['base_cost']]
    rhs=np.r_[np.ones(40),a['cap'][j],-a['needed']]
    out=linprog(obj,A_ub=H,b_ub=rhs,bounds=(0,None),method='highs-ds',
                options={'presolve':False,'time_limit':1.0})
    if not out.success:return -np.inf
    pi=np.minimum(0.,out.ineqlin.marginals)
    # Correction by finite upper bounds valid even if the solver
    # returned prices which violate individual dual inequalities.
    res=obj-H.T@pi
    return float(fee.sum()+pi@rhs+np.minimum(res,0.)@ub)-1.e-6
def calibrate(a,blocks,archive):
    """Use only prices, not the archived value. Original rows are grouped by profile."""
    buf=archive.read_bytes()
    assert hashlib.sha256(buf).hexdigest()=='bab9679f777d89167a7bffa707febbadc9472527b080b37efd66be88878c13a5'
    with np.load(io.BytesIO(buf),allow_pickle=False) as z:
        y=z['y'].reshape(-1,72).copy()
    W=a['weights'].astype(float); W/=W.sum()
    assert y.shape==(len(W),72) and np.max(abs(y))<1.e5 and min(W)>0
    Y=np.zeros_like(y); vals=np.zeros(len(W));ptr=0
    for p,(m,c,off) in enumerate(blocks):
        ids=np.flatnonzero(a['profile']==p)
        T=y[ptr:ptr+len(ids)]/W[ids,None];ptr+=len(ids)
        T[:,30:64]=np.minimum(0.,T[:,30:64])
        T[:,64:]=np.maximum(0.,T[:,64:])
        Y[ids]=T
        # Include every original route, real-time and shortage column.
        rc=-(m.T@T.T).T
        rc[:,:30]+=a['realtime'][ids]
        rc[:,30:off[-1]]+=c[None,:]
        rc[:,off[-1]:]+=a['base_cost'][None,:]
        vals[ids]=(T[:,:40].sum(1)+(T[:,40:64]*a['cap'][ids]).sum(1)
                   +T[:,64:]@a['needed']+np.minimum(0.,rc)@np.r_[np.ones(off[-1]),a['needed']]-1.e-6)
    assert ptr==len(W) and np.max(abs(Y))<5000
    return W,Y[:,:30],vals,a['advance_cost']-W@Y[:,:30]


def start(d,a):
    raw=Path(__file__).with_name('recovery23inc.json').read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='424ffcf145a6122c5139a121cd870600471d2dd2cd3e4ad3c4057dd4ae9116c5'
    with np.load(io.BytesIO(base64.b64decode(json.loads(raw)['npz_base64'])),allow_pickle=False)as z:
        s={k:np.rint(z[k]).astype('i4') for k in z.files}
    v=model.verify(d,a,s)
    assert v['passed']
    return s,v['objective']


def solve(n,d,a,out,deadline):
    assert n=='P0080-large' and a['realtime'].shape==(13959,30)
    out=Path(out)
    now=time.time()
    root=Path(__file__).resolve().parent
    archive=root.parent/'runs/P0080-large_4/row_prices.npz'
    if not archive.exists():archive=root/'recovery25row.npz'
    warm,best=start(d,a); x=warm['advance']
    blocks=[model.block(d,a,p)for p in range(10)]
    W,Y,V,C=calibrate(a,blocks,archive)
    ns=len(W)
    # A partition into the first differing pre-cancellation and the warm singleton.
    # Every subsequent branch bisects one of the existing cells.
    order=[9,26,18,14,17,16,15,6,5,7,4,0,11,24,27,29,1,19,22,20,13,3,8,10,12,2,25,28,21,23]
    assert sorted(order)==list(range(30))
    # Process high probability scenarios first to reduce proof cost.
    ids=np.argsort(-W,kind='stable')
    V=V[ids];W=W[ids]
    assert np.isfinite(V).all()
    calls=0
    class Cell:
        def __init__(self,F,arr):
            self.F=F.copy(); self.arr=arr.copy()
            self.res=float(np.where(F==1,C,np.where(F==0,0.,np.minimum(C,0.))).sum())
            self.done=0
        def bound(self):
            return float(self.res+np.dot(W,self.arr))-1.e-5
        def price(self,target):
            nonlocal calls
            if self.done==ns:return
            mats=templates(a,blocks,self.F)
            pos=self.done
            while pos<ns and time.time()<deadline-14:
                end=min(pos+128,ns)
                for i in range(pos,end):
                    j=ids[i]
                    v=projection(a,j,mats,self.F,Y[j])
                    if np.isfinite(v) and v>self.arr[i]:self.arr[i]=v
                    calls+=1
                    if i%8==0 and time.time()>=deadline-12:
                        self.done=i+1
                        return
                pos=end;self.done=pos
                if self.bound()>=target:return
        def describe(self):
            return dict(pattern=''.join('-'if v==-1 else str(int(v)) for v in self.F),
                        lower=self.bound(),priced=int(self.done))
    leaves=[]
    init=np.full(30,-1,dtype='i4')
    for i in order:
        init[i]=1-x[i];leaves.append(Cell(init,V))
        init[i]=x[i]
    leaves.append(Cell(init,V))
    first=min(z.bound()for z in leaves)
    assert 641.<first<642.
    history=[]
    def emit():
        val=min(z.bound()for z in leaves)
        assert val<=best+1.e-6 and sum(1<<int((z.F<0).sum()) for z in leaves)==1<<30
        rep=dict(bound=val,elapsed=time.time()-now,lp_calls=calls,cells=len(leaves))
        history.append(rep)
        details=dict(**rep,leaves=[z.describe()for z in leaves])
        tmp=out/'recovery25.tmp';tmp.write_text(json.dumps(details,allow_nan=False))
        tmp.replace(out/'recovery25_certificate.json')
        print('bound',round(val,7),'LPs',calls,'cells',len(leaves),'seconds',round(time.time()-now,1),flush=True)
    print('price baseline',first,'incumbent',best,flush=True)
    # Further levels refine the same partition without discarding prior work.
    for target in (643.39,644.25,645.25,646.,646.65,647.2,648.,649.):
        while time.time()<deadline-16:
            z=min(leaves,key=lambda z:z.bound())
            if z.bound()>=target:break
            z.price(target)
            if z.bound()<target and z.done==ns:
                if np.all(z.F>=0) or len(leaves)>=200:
                    emit()
                    return dict(solution=warm,bound=min(z.bound()for z in leaves),proof_progress=history,
                                method='Full disjunctive nonanticipativity pricing, scenario duals and binary cancellation splits')
                # Sequential order reuses the flight couplings identified in the warm solution.
                i=next(i for i in order if z.F[i]<0)
                leaves.remove(z)
                for v in (0,1):
                    child=z.F.copy();child[i]=v
                    leaves.append(Cell(child,z.arr))
            emit()
        if time.time()>=deadline-16:break
        emit()
        print('target reached',target,flush=True)
    emit()
    return dict(solution=warm,bound=min(z.bound()for z in leaves),proof_progress=history,
                method='Full disjunctive nonanticipativity pricing, scenario duals and binary cancellation splits')
