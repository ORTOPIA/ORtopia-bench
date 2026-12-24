"""Rational primal and KKT proof for three-period exact dispatch. All activities,
equalities, multiplier signs and stationarity checked over Q before export."""
from common import *
from fractions import Fraction as F
import numpy as np,scipy.sparse as sp
sys.path.insert(0,str(ROOT/'exactlib'))
sys.path.insert(0,str(CASE.parent/'_revised'))
from engine import gurobi
d=json.loads((CASE/'public/instance.json').read_bytes(),parse_float=F)
n=len(d['pv']);m=len(d['battery'])
T=3
v=0
def group(sz):
    global v
    z=np.arange(v,v+math.prod(sz)).reshape(sz);v+=z.size;return z
A=group((n,T,m));P=group((T,n));S=group((n,T));B=group((T,m));start=A.size
eqs=[]
def constraint_rows():
    cap=d['battery_cap'];r=d['ramp'];E=d['energy']
    for t in range(3):
        for i in range(n):
            yield {P[t,i]:1},d['pv_cap'][i]*d['solar'][t],False
            yield {S[i,t]:-1},0,False
    for i in range(-1,n):
        a=B if i<0 else A[i]
        for j in range(m):
            yield {k:1 for k in a[:,j]},3*E[j],False
            for t,k in enumerate(a[:,j]):
                yield {k:1},cap[j],False
                for e in (1,-1):
                    if i>=0:yield {k:e,B[t,j]:-e},d['response'][i][j],False
                    if t:yield {k:e,a[t-1,j]:-e},r[j],False
    for t in range(T):
        yield {k:1 for k in [*P[t],*B[t]]},d['load'][t],True
        for i in range(n):
            c={k:1 for k in A[i,t]};c.update({k:-1 for k in B[t]});c[S[i,t]]=1;c[P[t,i]]=-1
            yield c,0,True
# gradient of objective multiplied by 120000*n
def gradient(x):
    g={}
    for k in P.flat:g[k]=2*n*x[k]
    for k in B.flat:g[k]=2*n*(x[k]+200)
    for k in S.flat:g[k]=20*x[k]+600
    return g
def axpy(u,w,c):
    for k,t in w.items():
        x=u.get(k,0)+t*c
        if x:u[k]=x
        else:u.pop(k,None)
def dot(c,y):return sum(a*y[k]for k,a in c.items())
def verify(y,mults):
    assert len(y)==v and min(y)>=0
    g=gradient(y);seen=0
    for h,(c,rhs,eq)in enumerate(constraint_rows()):
        slack=rhs-dot(c,y)
        if slack<0 or (eq and slack):raise ValueError(('primal',h,eq,float(slack)))
        z=mults.get(h,0)
        if z:
            assert (eq or z>0) and not slack,(h,eq,float(z),float(slack))
            axpy(g,c,z);seen+=1
    assert seen==len(mults) and not any(g.values()),'not stationary'
    val=(sum(n*y[k]**2 for k in P.flat)+sum(n*y[k]*(y[k]+400)for k in B.flat)+sum(y[k]*(10*y[k]+600)for k in S.flat))/(n*120000)
    print('EXACT KKT',float(val),'multipliers',seen,flush=True)
    return val
def solve():
    from flint import fmpq,fmpq_mat
    opt=np.load(OUT/'opt.npz')
    raw=np.concatenate([opt[k].ravel()for k in ['a','p','s','b']])
    active=[]
    for h,(c,rhs,eq) in enumerate(constraint_rows()):
        if eq or float(rhs)-dot(c,raw)<1e-6:
            active.append((h,c,F(rhs),eq))
    print('active',len(active),flush=True)
    # Find a sparse supporting subset numerically. The certificate itself will ignore the resulting values.
    ridx,idx,data=zip(*((i,j,q)for i,(_,c,_,_)in enumerate(active)for j,q in c.items()))
    M=sp.csr_matrix((np.asarray(data,dtype=float),(ridx,idx)),shape=(len(active),v))
    model=gurobi('support-dual');model.Params.Threads=1;model.Params.Method=1;model.Params.TimeLimit=90
    model.Params.FeasibilityTol=1e-8
    lb=np.array([-np.inf if eq else 0. for h,c,rhs,eq in active])
    u=model.addMVar(len(active),lb=lb)
    g0=gradient(raw);g=np.array([g0.get(i,0.) for i in range(v)])/n
    model.addConstr(M.T@u<=-g+1e-6);model.addConstr(M.T@u>=-g-1e-6)
    model.setObjective(np.where(lb==0.,1.,0.)@u)
    model.optimize();print('support',model.Status,flush=True)
    if not model.SolCount:raise ValueError('failed')
    support=u.X
    print('positive',np.sum(abs(support)>1e-5),flush=True)
    basis={};used=[];order=sorted(range(len(active)),key=lambda j:(abs(support[j])<1.e-5,len(active[j][1])))
    for id in order:
        h,c,rhs,eq=active[id];red={}
        c=c.copy()
        while c:
            pivot=min(c)
            alpha=c.pop(pivot)
            if pivot not in basis:
                inv=F(1,1)/alpha
                basis[pivot]=({k:v0*inv for k,v0 in c.items()},rhs*inv)
                used.append((pivot,h,alpha,red,eq))
                break
            t,r=basis[pivot];axpy(c,t,-alpha);rhs-=alpha*r;red[pivot]=alpha
        else:assert not rhs
    print('rank',len(basis),flush=True)
    free=[i for i in range(start,v)if i not in basis]
    print('free',len(free),flush=True)
    weights=np.zeros(v,dtype=int);constant=np.zeros(v,dtype=int)
    weights[P]=n;weights[B]=n;weights[S]=10;constant[B]=200*n;constant[S]=300
    form={};gram=[{}for z in free];rhs0=[F()for z in free];mapping={k:i for i,k in enumerate(free)}
    for k in range(v-1,start-1,-1):
        if k in basis:
            t,val=basis[k];c={}
            for j,a in t.items():
                other,b0=form[j];val-=b0*a
                axpy(c,other,-a)
        else:c={mapping[k]:F(1)};val=F()
        form[k]=(c,val)
        for j,a in c.items():
            axpy(gram[j],c,a*int(weights[k]));rhs0[j]-=a*(int(weights[k])*val+int(constant[k]))
    def q(t):return fmpq(int(t.numerator),int(t.denominator))
    mtx=fmpq_mat([[q(row.get(i,0))for i in range(len(free))]for row in gram])
    sol=mtx.solve(fmpq_mat([[q(t)]for t in rhs0]))
    print('solved exact system',flush=True)
    y=[F()]*v
    for i,j in enumerate(free):y[j]=F(str(sol[i,0]))
    for i in range(v-1,-1,-1):
        if i in basis:
            t,r=basis[i];y[i]=r-dot(t,y)
        elif i<start:y[i]=F(str(raw[i]))
    print('max movement',max(abs(float(y[i])-raw[i])for i in range(v)),flush=True)
    g=gradient(y);coef={}
    for i in sorted(basis):
        a0=-g.pop(i,0);coef[i]=a0;axpy(g,basis[i][0],a0)
    assert not any(g.values())
    nu={}
    for pivot,h,alpha,red,eq in reversed(used):
        z=coef[pivot]/F(alpha)
        if z:nu[h]=z
        for j,t0 in red.items():coef[j]-=z*t0
    neg=[(h,float(nu[h]))for h,c,r,eq in active if not eq and nu.get(h,0)<0]
    print('negative',len(neg),sorted(neg,key=lambda p:p[1])[:8],flush=True)
    value=verify(y,nu)
    opt={k:[float(y[j])for j in arr.flat]for k,arr in zip(['post','pv','shortage','battery'],[A,P,S,B])}
    submit(dict(decisions=opt),'exact KKT projected to JSON')
    proof=dict(primal=list(map(str,y)),dual={str(k):str(z)for k,z in nu.items()},fraction=str(value))
    bound(float(value),'rational-KKT','对完整原模型以精确有理数复核所有原始约束、对偶符号、互补松弛和驻点条件。目标凸且可行域为多面体，因此证书覆盖全局。',proof)
    s=gapinfo();s['exact']=True;s['exact_value']=str(value);commit(s)
    (OUT/'certified').write_text('rational KKT',encoding='utf8')
if __name__=='__main__':
    if len(sys.argv)>1:
        ev=read(sys.argv[1])['proof']
        assert verify(list(map(F,ev['primal'])),{int(k):F(t)for k,t in ev['dual'].items()})==F(ev['fraction'])
    else:solve()

