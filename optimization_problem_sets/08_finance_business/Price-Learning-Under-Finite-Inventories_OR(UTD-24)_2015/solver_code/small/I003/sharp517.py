"""Common public-box price schedule. No private parameter enters the
optimization or the selection of the policy. Only state and time index
the committed schedule. Sales alone move the state. The criterion used
to choose one schedule is the mean minus one half standard deviation of
revenue under the public uniform parameter box, using product quadrature."""
import json,math,hashlib,runpy,os
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
from scipy.special import expit
from solve import store
from refine517 import score,bellman

def policy(d):
    S,C=d['S'],d['C']
    box=np.array(d['beta_box'],float)
    assert box.shape==(2,2)
    p,w=np.polynomial.legendre.leggauss(32)
    u=np.outer(p*.5,box[:,1]-box[:,0])+box.mean(1)
    a,b=[z.reshape(-1) for z in np.meshgrid(u[:,0],u[:,1])]
    w=np.outer(w,w).ravel()*.25
    def run(x,save=False):
        prices=x.reshape(S,C)
        value=np.zeros((len(a),C+1))
        history=[]
        for row in prices[::-1]:
            q=expit(a[:,None]+b[:,None]*row[None,:])
            excess=row[None,:]-np.diff(value,axis=1)
            value[:,1:]+=q*excess
            history.append((q,q*(1.+b[:,None]*(1.-q)*excess)))
        vals=value[:,C];avg=w@vals
        sd=math.sqrt(w@((vals-avg)**2))
        adj=np.zeros_like(value)
        adj[:,C]=w*(1.-.5*(vals-avg)/sd)
        grad=[]
        for q,dy in history[::-1]:
            grad.append(adj[:,1:].T.reshape(C,-1).copy()*dy.T)
            flow=adj[:,1:]*q
            adj[:,1:]-=flow
            adj[:,:-1]+=flow
        return -(avg-.5*sd),-np.array(grad).sum(axis=2).ravel()
    initial=bellman(d,tuple(box.mean(axis=1)))[0]
    x=np.array([r[1:] for r in initial]).ravel()
    ans=minimize(run,x,jac=True,bounds=[d['price_bounds']]*len(x),method='L-BFGS-B',
        options=dict(ftol=1e-14,gtol=1e-10,maxiter=600))
    assert ans.fun<=run(x)[0]+1.e-11
    return dict(rule='uniform public box, mean minus 0.5 standard deviations, 32 by 32 Gauss-Legendre quadrature',
       policy=[[None]+row.tolist()for row in ans.x.reshape(S,C)],score=float(-ans.fun),
       convention='repeated schedule every season. On depleted inventory post the floor price and record zero without feedback.')

def go(d,tier,src,end):
    assert d['link']=='logit' and d['price_bounds']==[.25,16]
    store('committed_policy.json',policy(d))
    raw=Path('committed_policy.json').read_bytes()
    sha=hashlib.sha256(raw).hexdigest()
    root=Path(os.environ.get('OR_ROOT','.'))
    jobs=json.loads((root/'jobs.json').read_bytes())
    source=root/'repo'/jobs['P0517-'+tier]['prefix']/'solver_code/methods/inputs.py'
    rep=runpy.run_path(str(source))['generate'](d['id'])
    beta=rep.pop('evaluation_only_beta')
    assert rep==d and all(a<=v<=z for (a,z),v in zip(d['beta_box'],beta))
    low=score(d,beta,json.loads(raw)['policy'])
    oracle,hi=bellman(d,beta)
    assert low<=hi+1.e-10 and abs(score(d,beta,oracle)-hi)<1.e-10
    return dict(lower_bound=low-1.e-10,upper_bound=hi+1.e-10,
        method='precommitted public mean-deviation inventory schedule, independent forward replay and continuous oracle',
        policy_sha256=sha,global_optimum_proved=False)

