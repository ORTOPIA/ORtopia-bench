from common import *
from scipy.optimize import milp, linprog, Bounds, LinearConstraint
import scipy.sparse as sp
first,second,short,long,mu,diag,factor,wt,base,h1,h2=[a[k] for k in 'first second short long mu diagonal factor trip_weight base eta_first eta_second'.split()]
B=(wt*base).sum(axis=1)
ALL=float(B.sum())
h1=h1*wt; h2=h2*wt
ok2=8*long<=10*base+1
S=65536
def evaluate(x,price,gradient=False):
    one=x[first];two=~one & x[second]
    good=two & ok2
    phi=np.column_stack((x,one|good))
    m=(phi*mu).sum(axis=1)-a['threshold']; var=(phi*diag).sum(axis=1); f=(phi*factor).sum(axis=1)
    def risk(m,v,f):
        p=m.clip(0)**2
        return p/(p+n*v+f**2)
    q=risk(m,var,f)*x
    c1=price[first]*h1;c2=price[second]*h2
    c=np.sum(one*c1+two*c2,axis=1)
    w=B+5*np.sum(wt*(one*short+two*long),axis=1)
    cost=q@c
    ratio=q@w/ALL
    if not gradient:
        load=np.bincount(np.where(one,first,second).ravel(),weights=((one*h1+two*h2)*q[:,None]).ravel(),minlength=n)
        return cost,ratio,load,q
    # Derivatives of aggregate cost and coverage at the current set. Include exact self flip.
    dv=1-2*x.astype(int)
    dq=np.maximum(0,m)**2+n*var+f**2
    dmg=2*np.maximum(m,0)*(n*var+f**2)/dq**2*x
    dvr=-n*q/dq; df=-2*f*q/dq
    dqphi=(dmg[:,None]*mu[:,1:]+dvr[:,None]*diag[:,1:]+df[:,None]*factor[:,1:])
    i=np.arange(n)[:,None]
    def accum(v1,v2,target):
        l1=v1-v2*x[second]
        l2=v2*(~one)
        p=dqphi*target[:,None]
        z1=q[:,None]*l1+p*~(ok2&x[second])
        z2=q[:,None]*l2+p*(~one&ok2)
        return np.bincount(first.ravel(),weights=z1.ravel(),minlength=n)+np.bincount(second.ravel(),weights=z2.ravel(),minlength=n)
    qact=risk(m+mu[:,0]*(~x),var+diag[:,0]*(~x),f+factor[:,0]*(~x))
    return cost,ratio,c*qact+accum(c1,c2,c), (w*qact+accum(5*wt*short,5*wt*long,w))/ALL
def electricity(x,load,K=12,wall=0):
    # source assignment, signed ring flow split into two nonnegative arcs, flow sum zero for DC.
    j=idx[x];J=len(j); expected=load[j]
    L=np.floor(expected-0.1).astype(int) if wall else expected
    cheap=a['shipping']+a['plant_cost'][:,None]+a['renew_cost'][:,None]
    near=np.argsort(cheap[:,j],axis=0)[:K].ravel()
    target=np.tile(j,K)
    costs=np.tile(L,K)*cheap[near,target]
    r=a['renew_cost'];l=a['line_cost']
    obj=np.r_[costs,l+r-np.roll(r,-1),l-r+np.roll(r,-1)]
    prod=sp.csc_array((np.tile(L,K),(near,np.arange(K*J))),shape=(n,J*K))
    balance=sp.eye(n,format='csc')-sp.csc_matrix((np.ones(n),((idx+1)%n,idx)),shape=(n,n))
    power=sp.hstack([prod,balance,-balance],format='csc')
    eq=sp.vstack([sp.hstack([sp.eye(J)]*K+[sp.csc_matrix((J,2*n))]),sp.csc_matrix(np.r_[np.zeros(K*J),np.ones(n),-np.ones(n)][None,:])],format='csc')
    gen=a['renew_cap']; demand=np.r_[np.ones(J),0]
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        if not wall:
            sol=linprog(obj,A_ub=sp.vstack([power,-power]),b_ub=np.r_[gen,np.zeros(n)],A_eq=eq,b_eq=demand,method='highs',options={'threads':1})
            assert sol.success,sol
            y=r-sol.ineqlin.marginals[:n]+sol.ineqlin.marginals[n:]
            # Cheapest consistent node power price everywhere.
            for _ in range(6):y=np.minimum(y,np.minimum(l+np.roll(y,-1),np.roll(y+l,1)))
            prices=a['site_cost']+np.min(a['shipping']+(a['plant_cost']+y)[:,None],axis=0)
            return sol.fun+a['site_cost'][j]@expected,prices,y
        rows=sp.vstack([eq,power],format='csc')
        lo=np.r_[demand,np.zeros(n)]; hi=np.r_[demand,gen]
        sol=milp(obj,integrality=1,bounds=Bounds(np.zeros(len(obj)),np.r_[np.ones(J*K),np.full(2*n,20000)]),constraints=LinearConstraint(rows,lo,hi),options={'threads':1,'time_limit':wall,'mip_rel_gap':.0002,'disp':True})
    if sol.x is None: return None
    ass=np.rint(sol.x[:J*K]).astype(int).reshape(K,J)
    src=np.zeros(n,dtype=int);src[j]=(near.reshape(K,J)*ass).sum(0)
    flows=np.rint(sol.x[-2*n:-n]-sol.x[-n:]).astype(int)
    assert flows.sum()==0
    theta=np.r_[0,-np.cumsum(flows)[:-1]]
    theta-=(theta.min()+theta.max())//2
    assert abs(theta).max()<=100000
    return dict(decisions=dict(opened=x.astype(int).tolist(),producer=src.tolist(),angles=theta.tolist()))
def initial():
    init=a['site_cost']+np.min(a['shipping']+(a['plant_cost']+a['renew_cost'])[:,None],axis=0)
    x=np.zeros(n,bool)
    x[np.argsort(init)[:590]]=1
    return x,init
