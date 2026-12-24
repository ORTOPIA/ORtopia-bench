"""Global conjugate upper bound after local active-set Newton solves."""
from common import *
import numpy as np,scipy.sparse as sp
sys.path.insert(0,str(CASE.parent/'_revised'))
from engine import gurobi
d=read(CASE/'public/instance.json');v=incumbent()['decisions'];N=len(v['scale'])
n,beta,omega=map(lambda k:np.asarray(v[k]),('scale','arc','speed'));b=n*beta/np.pi;y=n*np.sqrt(beta*omega)/np.pi
x=np.stack([n,b,5*y])
A,E,K=np.array(d['profiles']).T
Z=np.array([r[-1]for r in d['points']]);w=np.array([r[3]for r in d['points']],float)
W=sum(w);A=A/5;E=E/3125
I,J,L=np.array(d['gates']).T;G=len(L)
adj=sp.csr_matrix((np.ones(2*G),(np.tile(np.arange(G),2),np.r_[I,J].astype(int))),shape=(G,N))
dif=adj.copy();dif.data[1::2]=-1
group=sp.csr_matrix((w,(Z,np.arange(N))),shape=(7,N))
M=sp.bmat([[group,None,None],[None,None,group],[None,adj,None],[None,None,dif],[None,None,-dif],[None,sp.eye(N),None]],format='csr')
sn,sy=np.array(d['budgets']).T
rhs=np.r_[sn,sy*5,L,np.full(G*2,.09),np.ones(N)]
eps=np.r_[np.full(7,1e-5),np.full(7,5e-5),np.full(G,3.e-6),np.full(G*2,1.5e-5),np.full(N,3.e-6)]
q=np.array([-3.,-1.,5.])
Q=np.outer(q,q)-np.diag(q)
def val(x):
    n,b,f=x
    return (w@(A*f-E*f**5/(b*n**3)-K*n*n))/W
def cert(mu):
    mu=np.maximum(0,mu)
    mu[-N:]+=1e-11
    cost_n,cost_b,cost_f=(M.T@mu).reshape(3,-1)/w
    net=np.maximum(A-cost_f,0)
    # For any positive b price, minimize price*b+E*f^5/(b*n^3) by AM-GM.
    # Optimize f/n, then n>=0 analytically.
    ret=.6*net*np.cbrt(net**2/(25*E*cost_b))
    gain=w@((np.maximum(0,ret-cost_n)**2)/(4*K))
    a=(mu@rhs+gain)/W;z=a+mu@eps/W
    print('upper',a,z,'min b price',min(cost_b),flush=True)
    if a+1.e-10<gapinfo()['other']:
        bound(a+1.e-10,'regional-conjugate','对原数学约束取非负乘子。覆盖成本与五次耗能用算术几何平均值消去覆盖，逐点对服务规模比和规模解析取上确界。另存检查容差放宽后的上界。',dict(multiplier=mu.tolist(),input_domain_upper=a+1.e-10,checker_tolerance_upper=z+1.e-10))
print('start',val(x),np.min(x,axis=1),np.max(x,axis=1),flush=True)
for it in range(9):
    n,b,f=x
    cost=w*E*f**5/(b*n**3)
    grad=q[:,None]*cost/x
    grad[0]+=2*K*w*n;grad[2]-=w*A
    H=sp.bmat([[sp.diags(Q[i,j]*cost/x[i]/x[j]+(2*K*w if i==0 and j==0 else 0))for j in range(3)]for i in range(3)],format='csr')
    model=gurobi('local');model.Params.Threads=1;model.Params.Method=2
    model.Params.BarConvTol=1e-12;model.Params.BarIterLimit=180;model.Params.TimeLimit=80
    model.Params.FeasibilityTol=1e-9;model.Params.OptimalityTol=1e-9
    z=model.addMVar(3*N,lb=-.3*x.ravel(),ub=.3*x.ravel())
    ct=model.addConstr(M@z<=rhs-M@x.ravel())
    model.setObjective(grad.ravel()@z+.5*(z@(H@z)))
    model.optimize()
    print(it,model.Status,model.Runtime,flush=True)
    if not model.SolCount:break
    step=z.X.reshape(3,-1)
    cert(-ct.Pi)
    old=val(x)
    for kk in (1.,.5,.25,.125,.0625):
        v=x+step*kk
        if val(v)>=old-2e-10:break
    x=v;n,b,f=x
    print('trial',val(x),np.abs(step).max(),np.max(M@x.ravel()-rhs),flush=True)
    beta=np.pi*b/n;omega=np.pi*(f/5)**2/(n*b)
    if val(x)>gapinfo()['value']:
        submit(dict(decisions=dict(scale=n.tolist(),speed=omega.tolist(),arc=beta.tolist())),'continuous Newton '+str(it))
    if np.abs(step).max()<1e-8:break

