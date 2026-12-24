"""Two independent fixed-law two-stage warehouse oracles.
Scenario probing chooses x only. Bounds use independent convolution and a convex subgradient, no sampling."""
import time
import numpy as np
from scipy.optimize import minimize
from scipy.stats import qmc
from scipy.fft import rfft,irfft,next_fast_len
from solve import store

def one(d,w,end):
    n=d['stores']; W=float(d['warehouse_units']); disp=d['disposal']
    h,b,c=(np.array(d[k],float) for k in ('holding','shortage','shipping'))
    m=c-disp
    assert d['periods']==2 and np.min(m)>0 and np.min(b-m)>0
    a=np.array(d['demand_labels'])
    edge=np.r_[d['raw_support'][0],(a[1:]+a[:-1])/2,d['raw_support'][1]]
    low=np.array(d['low_mass_by_type'])
    mass=np.column_stack([low,(1-low[:,None])*np.array(d['high_weights'])])
    assert np.max(abs(mass.sum(1)-1))<1.e-13 and np.min(mass)>0 and np.min(np.diff(edge))>0
    typ=(np.arange(n)+w)%2
    prob=np.c_[np.zeros(2),mass.cumsum(axis=1)]
    prob[:,-1]=1.
    mu=(mass@((edge[1:]+edge[:-1])*0.5))[typ]
    def cdf(v):
        v=np.array(v,float)
        return np.where(typ==0,np.interp(v,edge,prob[0]),np.interp(v,edge,prob[1]))
    def inv(v):
        return np.where(typ==0,np.interp(v,prob[0],edge),np.interp(v,prob[1],edge))
    def target(s):
        # Unique unconstrained order-up-to level under marginal warehouse price s.
        # When the linear part vanishes the maximizer can jump. Use the right limit.
        u=(b-m-s)/(b+h)
        return np.where(u<=0,0,inv(u))
    def put(x):
        # E[(x-D)+], exact piecewise integrals
        y=0.
        for j,(l,r)in enumerate(zip(edge,edge[1:])):
            y=y+mass[typ,j]*(np.maximum(x-l,0)**2-np.maximum(x-r,0)**2)/(2*(r-l))
        return y
    def g(x):
        return (m-b)*x + b*mu + (b+h)*put(x)
    def gp(x):
        return (m-b)+(b+h)*cdf(x)
    maxprice=max(b-m)
    # Sample average approximation is used as a proposal ONLY, not to compute either bound.
    draws=inv(qmc.Sobol(n,scramble=True,seed=83177).random_base2(13))
    def cost_grad(x):
        z=np.maximum(x-draws,0.)
        B=W-sum(x)
        l=np.zeros((len(draws),1));r=l+maxprice
        for j in range(28):
            mid=(l+r)*.5
            excess=np.maximum(target(mid)-z,0).sum(axis=1,keepdims=True)>B
            l=np.where(excess,mid,l);r=np.where(excess,r,mid)
        s=(l+r)*.5;t=np.maximum(z,target(s))
        val=g(x).sum()+np.mean((g(t)-m*z+s*(t-z)).sum(1)-s[:,0]*B)
        grad=gp(x)+(s+np.where(x>draws,np.maximum(gp(z),-s)-m,0.)).mean(axis=0)
        return val,grad
    r=minimize(cost_grad,np.full(n,W/(2*n)),method='SLSQP',jac=True,bounds=[(0,edge[-1])]*n,
        constraints=[dict(type='ineq',fun=lambda x:W-.01-x.sum(),jac=lambda x:-np.ones(n))],options=dict(ftol=1.e-9,maxiter=45))
    x=np.maximum(0.,r.x);B=W-sum(x)
    assert B>0 and np.min(x)>=0
    # At s=0 integrate fixed x and unconstrained second-order recourse exactly.
    # v(z,s)=g(max(y(s),z)) + s*(max(y(s),z)-z) - m*z.
    y0=target(0.)
    base=W*disp+sum(g(x))
    grad=gp(x)
    for i in range(n):
        cuts=np.unique(np.clip(np.r_[edge,x[i],x[i]-y0[i],x[i]-edge],edge[0],edge[-1]))
        for l,r in zip(cuts,cuts[1:]):
            mid=(l+r)*.5
            length=(r-l)/2
            density=mass[typ[i],np.searchsorted(edge,mid)-1]/np.diff(edge)[np.searchsorted(edge,mid)-1]
            for zval in np.maximum(x[i]-np.array([mid-length/np.sqrt(3.),mid+length/np.sqrt(3.)]),0.):
                u=max(y0[i],zval)
                base+=density*length*(g(u)[i]-m[i]*zval)
                if zval>0:grad[i]+=density*length*(gp(u)[i]-m[i])
    def certify(J,H):
        # S(s) is total volume requested for unconstrained second-stage marginal price s.
        # Recourse cost increment is integral E[(S(s)-B)+] ds. Its x_i derivative is
        # P(D_i>=x_i) P(S_-i>B-y_i) + P(D_i<=x_i-y_i) P(S_-i>B).
        size=next_fast_len((int(H*edge[-1])+4)*n+10)
        grid=np.arange(int(H*edge[-1])+4,dtype=float)/H
        thresholds=np.arange(size)/H
        def at(s):
            y=target(s);inactive=cdf(x-y)
            if sum(y)<=B-1e-8:
                return 0.,0.,np.zeros(n),np.zeros(n),np.zeros(n),np.zeros(n),inactive
            # Distribution of floor(H*min(y_i,(D_i-x_i+y_i)+)), grid-rounding error <=1/H.
            tgrid=grid[1:,None]
            cp=np.where(tgrid>y,1.,cdf(x-y+tgrid))
            pm=np.diff(cp,axis=0,prepend=np.zeros((1,n))).T
            assert np.min(pm)>-1e-10 and np.max(abs(pm.sum(1)-1))<1e-8
            phi=rfft(pm,n=size,axis=1)
            exclude=np.empty_like(phi);exclude[0]=1
            exclude[1:]=np.cumprod(phi[:-1],axis=0)
            exclude[-2::-1]*=np.cumprod(phi[:0:-1],axis=0)
            # cumulative tails for all leave-one-out sums
            tails=irfft(exclude,n=size,axis=1)
            tails=np.cumsum(tails[:,::-1],axis=1)[:,::-1]
            assert np.max(abs(tails[:,0]-1.))<1.e-7
            def get(z):
                k=np.floor(np.broadcast_to(z,(n,))*H).astype(int)+1
                return np.where(k>=size,0,tails[np.arange(n),np.clip(k,0,size-1)])
            a=get(B-y+1.e-8);aa=get(B-y-(n-1)/H-1.e-8)
            e=get(B+1.e-8);ee=get(B-(n-1)/H-1.e-8)
            full=irfft(phi.prod(axis=0),n=size)
            assert abs(float(full.sum())-1.)<1.e-7
            lo=float(np.sum(full*np.maximum(thresholds-B,0)))
            hi=float(np.sum(full*np.maximum(thresholds+n/H-B,0)))
            return max(0,lo-2.e-6),hi+2.e-6,a,aa,e,ee,inactive
        # Positive-part expectation and leave-one-out tail probabilities are decreasing in s.
        # Inactive probability increases, so mix opposite endpoints for the product bounds.
        vals=[0.,0.];sglo=grad.copy();sghi=grad.copy();p=1-cdf(x)
        prev=at(0);start=0.
        knots=np.unique(np.r_[np.linspace(0,maxprice,J+1),b-m])
        steps=0
        for s in knots[1:]:
            if time.monotonic()>end-1:raise TimeoutError
            now=at(s)
            step=s-start;start=s;steps+=1
            vals[0]+=step*now[0];vals[1]+=step*prev[1]
            sglo+=step*(p*now[2]+prev[6]*now[4])
            sghi+=step*(p*prev[3]+now[6]*prev[5])
            prev=now
            if now[1]==0:break
        # Given any scenario price, the total objective minus h_i*(x_i-D_i)+
        # remains convex: its slope jump at the demand kink is b_i - min(b_i,m_i+s)>=0.
        # Take the optimal scenario price at x as a fixed dual support for all new x'.
        slack=2e-5
        sglo-=slack;sghi+=slack
        assert np.all(sglo<=sghi)
        # For each i minimize the support under either endpoint subgradient.
        def loss(g):
            a=cdf(x)-g/h
            z=np.where(a>=1,W,np.where(a<=0,0.,inv(a)))
            return g*(z-x)+h*(put(z)-put(x)-cdf(x)*(z-x))
        correction=np.minimum(0,np.minimum(loss(sglo),loss(sghi))).sum()
        # Reserve additional numerical error for piecewise polynomial integrals, FFT and arithmetic.
        return dict(lower=base+vals[0]+correction-.0001,upper=base+vals[1]+.0001,
            dual_loss=float(correction),recourse=vals,gradient_lo=sglo.tolist(),gradient_hi=sghi.tolist(),
            price_mesh=J,units_per_stock=H,steps=steps)
    rs=[]
    for J,H in [(320,180),(900,460),(1800,900)]:
        try:rec=certify(J,H)
        except TimeoutError:
            if rs:break
            raise
        assert rec['upper']>=rec['lower']
        rs.append(rec)
        if rec['lower']>=rec['upper']*.997:break
    return dict(lower=max(r['lower']for r in rs),upper=min(r['upper']for r in rs),x=x.tolist(),remaining=B,base=base,rounds=rs)
def refine(d,tier,fn,end):
    worlds={str(w):one(d,w,end) for w in range(2)}
    store('inventory.json',dict(environments=worlds,proof='Two-period continuous known-law oracles. Stage two water-filling with common marginal price. Convex lower support for any first allocation. Probability and cost corrections use monotone price brackets and independent grid convolution, not sample estimates. Numerical error margins included.'))
    return dict(lower_bound={k:v['lower']for k,v in worlds.items()},upper_bound={k:v['upper']for k,v in worlds.items()},
                method='Two-stage continuous-demand oracle in each environment: convex subgradient support and clipped-stock convolutions with bounding price sums')

