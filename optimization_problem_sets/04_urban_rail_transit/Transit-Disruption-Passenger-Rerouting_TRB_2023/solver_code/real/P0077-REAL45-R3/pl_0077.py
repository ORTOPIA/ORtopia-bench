from api import *
import numpy as np
import gurobipy as gp
from fractions import Fraction as Q
def run():
    cells=x['cells'];n=len(cells);h=np.array([v[0]for v in cells]);d=np.array([v[2]for v in cells]);H=int(max(h)+1)
    obs=np.array([[float(Q(j))for j in v[-1]]for v in cells]);mu=obs.mean(axis=1);dc=obs-mu[:,None]
    per=np.zeros((H,4));np.add.at(per,h,obs);pc=per-per.mean(axis=1)[:,None]
    stress=np.array(x['stress']);beta=np.array(x['beta']);eta=np.array(x['eta'])*mu
    S=(stress[d]+stress[4])/2
    rho=float(Q(x['rho']))
    # Covariance = diag(mu/2)+dc*dc'/6. Design scores via 4 directional aggregations.
    D=np.linalg.cholesky(np.diag(mu/2)+(dc@dc.T)/6)
    def candidate(p,u1,u2,v1,v2,u3,bd,tag):
        p=np.clip(p,0,1);u1=np.maximum(u1,0);u2=np.maximum(u2,0);v1=np.maximum(v1,0);v2=np.maximum(v2,0);u3=max(0,u3)
        v=beta[:,1]+p*(beta[:,0]-beta[:,1]);w=v+S.T@(eta*(2*p-1))
        terms=[u1,-u2,v1[h],-v2[h],np.full(n,u3)]
        y=np.array([w-sum(terms)]+terms)@D
        obj=v@mu+rho*np.linalg.norm(y[0])+dc.max(axis=1)@u1-dc.min(axis=1)@u2+pc.max(axis=1)@v1-pc.min(axis=1)@v2
        residual=float(np.max(abs(y.sum(axis=0)-w@D)))
        assert residual<1.e-6
        save('min',obj,dict(p=np.column_stack([p,1-p]),u1=u1,u2=u2,v1=v1,v2=v2,u3=u3,y=y,objective_value=obj),
             bound=bd,proof=False,method=tag,checks=dict(exposure_residual=residual,method='response and Cholesky replay'))
    lower=float(mu@beta.min(axis=1))
    candidate(np.ones(n)*.5,np.zeros(n),np.zeros(n),np.zeros(H),np.zeros(H),0,lower,'Equal split, nominal demand lower bound')
    # Maximize the worst-demand evaluation of the best recommendation. Any feasible scenario gives a bound.
    m=model('uncertainty');m.Params.BarQCPConvTol=1.e-9;m.Params.NumericFocus=1
    u=m.addVars(n,lb=-rho,ub=rho);t=m.addVars(4,lb=-rho,ub=rho)
    m.addConstr(gp.quicksum(z*z for z in list(u.values())+list(t.values()))<=rho*rho)
    z=m.addVars(n,lb=dc.min(axis=1).tolist(),ub=dc.max(axis=1).tolist())
    for i in range(n):
        m.addConstr(z[i]==math.sqrt(mu[i]/2)*u[i]+gp.quicksum(dc[i,j]*t[j]/math.sqrt(6.) for j in range(4)))
    for j in range(H):
        m.addRange(gp.quicksum(z[i]for i in np.flatnonzero(h==j)),min(pc[j]),max(pc[j]))
    m.addConstr(z.sum()<=0)
    mu_min=np.min(mu);price=m.addVars(4,lb=-gp.GRB.INFINITY)
    for j in range(4):m.addConstr(price[j]==gp.quicksum((stress[4,i]+stress[j,i])/2*z[i]for i in range(n)))
    f=m.addVars(n,lb=-gp.GRB.INFINITY)
    for i in range(n):
        for j in range(2):m.addConstr(f[i]<=beta[i,j]*(mu[i]+z[i])+(1-2*j)*eta[i]*price[d[i]])
    m.setObjective(f.sum(),gp.GRB.MAXIMIZE);m.optimize()
    if m.SolCount:
        dz=np.array([a.X for a in z.values()])
        dz-=max(0,dz.mean()+1.e-11)
        # Scaling an interior ray preserves individual, period, cone and total constraints.
        r=np.bincount(h,dz);avg=np.where(dz>=0,dc.max(axis=1),-dc.min(axis=1));pt=np.where(r>=0,pc.max(axis=1),-pc.min(axis=1))
        length=np.linalg.norm(np.linalg.solve(D,dz))
        nz=(abs(r)>0)
        dz*=min(1,1/max(length/rho,np.max(abs(dz)/avg),np.max(abs(r[nz])/pt[nz])))*(1-1.e-7)
        q=beta*(mu+dz)[:,None]+(eta*(S@dz))[:,None]*np.array([1,-1])[None,:]
        assert sum(dz)<0 and np.linalg.norm(np.linalg.solve(D,dz))<rho and np.all(dz>=dc.min(axis=1)) and np.all(dz<=dc.max(axis=1))
        assert np.all(np.bincount(h,dz)>=pc.min(axis=1)) and np.all(np.bincount(h,dz)<=pc.max(axis=1))
        lower=max(lower,float(q.min(axis=1).sum())-1.e-6)
        write(OUT/'uncertainty.json',dump(dict(deviation=dz,lower=lower)))
    m.dispose()
    m=model('policy');m.Params.BarQCPConvTol=1.e-9;m.Params.NumericFocus=1
    p=m.addVars(n,ub=1.);u1=m.addVars(n);u2=m.addVars(n);v1=m.addVars(H);v2=m.addVars(H);u3=m.addVar()
    w=m.addVars(n,lb=-gp.GRB.INFINITY);a=m.addVars(4,lb=-gp.GRB.INFINITY);e=m.addVars(4,lb=-gp.GRB.INFINITY);r=m.addVar()
    for j in range(4):
        m.addConstr(a[j]==gp.quicksum((2*p[i]-1)*eta[i]for i in np.flatnonzero(d==j)))
        m.addConstr(e[j]==gp.quicksum(dc[i,j]*w[i]/math.sqrt(6.)for i in range(n)))
    obj=gp.LinExpr()
    for i in range(n):
        b=beta[i,1]+p[i]*(beta[i,0]-beta[i,1])
        m.addConstr(w[i]==b+gp.quicksum(.5*(stress[j,i]+stress[4,i])*a[j]for j in range(4))-u1[i]+u2[i]-v1[h[i]]+v2[h[i]]-u3)
        obj+=b*mu[i]+max(dc[i])*u1[i]-min(dc[i])*u2[i]
    for i in range(H):obj+=max(pc[i])*v1[i]-min(pc[i])*v2[i]
    m.addConstr(gp.quicksum(.5*mu[i]*w[i]*w[i]for i in range(n))+gp.quicksum(t*t for t in e.values())<=r*r)
    m.setObjective(obj+rho*r);m.optimize()
    if m.SolCount:
        candidate(*[np.array([v.X for v in y.values()])for y in (p,u1,u2,v1,v2)],u3.X,lower,'Conic optimization with independent adversarial demand certificate')

