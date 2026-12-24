from common import *
sys.path.insert(0,str(CASE.parent/'_revised'))
import numpy as np,scipy.sparse as sp
from morev import resp
from engine import gurobi
d=read(CASE/'public/instance.json')
rows=d['markets'];N=len(rows)
n,c,b,m,a=np.array([r[6:]for r in rows]).T
I,J,G=np.array(d['edges']).T;E=len(G)
H=sp.csr_matrix((np.repeat([1.,-1.],E),(np.tile(np.arange(E),2),np.r_[I,J])),shape=(E,N))
g=np.array([row[0]//4 for row in rows]);L=max(g)+1;ones=np.ones(N)
A=sp.csr_matrix((n,(g,np.arange(N))),shape=(L,N))
D=sp.vstack((A,sp.csr_matrix(n.reshape(1,N)))).tocsr()
target=np.r_[A@np.ones(N)*d['period_floor'],d['target']]
kink=(2*b*(32300-c)-m+a*(c/32300)**2)/b
def sales(x):
    lo=c.copy();hi=np.minimum(x+c+(m-a)/b,32300.)
    for k in range(42):
        p=(lo+hi)*.5
        up=m+b*x-2*b*(p-c)-a*(c/p)**2>0
        lo=np.where(up,p,lo);hi=np.where(up,hi,p)
    return m+b*(x+c-p)-a*(c/p)**2
def solve(x,capped):
    ll=c.copy();uu=c+(m+b*x)/(2*b)
    for j in range(40):
        p=(ll+uu)*.5
        ok=m+b*x-2*b*(p-c)-a*(c/p)**2>0
        ll=np.where(ok,p,ll);uu=np.where(ok,uu,p)
    h=2*a*c**2/(b*p**3)
    t=np.where(capped,b,b/(2-h))
    z=np.where(capped,m+b*(c-32300)-a*(c/32300)**2,(m-a*(c/p)**2-h*b*(p-c))/(2-h))
    q=gurobi('rebate');q.Params.Threads=1;q.Params.TimeLimit=40;q.Params.BarConvTol=1e-11;q.Params.Method=2
    u=q.addMVar(N,ub=3500)
    q.addConstr(H@u<=G-1e-7);q.addConstr(H@u>=-G+1e-7)
    q.addConstr((D@sp.diags(t))@u>=target-D@z+1e-6)
    q.setObjective((n*z)@u+u@(sp.diags(n*t)@u))
    q.optimize()
    if not q.SolCount:return None
    r=np.clip(u.X,0,3500)
    # restore feasibility with a small uniform price increase
    for _ in range(6):
        s=sales(r)
        if np.min(D@s-target)>=1.e-8:break
        r=np.minimum(3500,r+max((target-D@s+2.e-7)/(D@(.48*b*(r<3499.99)))))
    return r
seed=np.array(incumbent()['decisions']['rebate'])
cases=[np.load(path)for path in sorted(OUT.glob('cut_*.npy'),reverse=True)]
best=gapinfo()['value']
for j,rx in enumerate(cases+[seed]):
    if remaining()<120:break
    x=rx
    for i in range(15):
        if remaining()<75:break
        capped=x>=kink;z=solve(x,capped)
        if z is None:break
        obj=n@(z*sales(z));diff=np.linalg.norm(z-x)
        print(j,i,obj,diff,np.sum((z>=kink)!=capped),flush=True)
        if obj<best-.001:
            best=obj
            p,q,_=zip(*(resp(r,row)for r,row in zip(z,rows)))
            submit(dict(decisions=dict(rebate=z.tolist(),price=list(p),quantity=list(q))),'min-cut response projection '+str(j)+' '+str(i))
        x=z
        if diff<.001:break

