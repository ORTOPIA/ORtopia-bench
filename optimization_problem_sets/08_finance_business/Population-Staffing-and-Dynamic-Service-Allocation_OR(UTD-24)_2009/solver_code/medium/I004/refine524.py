import numpy as np
import math,time
from scipy.optimize import linprog
from scipy.special import gammaln

def thresholds(w,d):
    a=np.r_[0.,np.cumsum(d[:-1])]
    v=w-a
    z=np.unique(np.r_[-a,v])
    for l,r in zip(z,z[1:]):
        q=(l+r)/2
        I=(v>=q)
        K=(-a<q)
        if not np.any(I) or not np.any(K):continue
        yield float(r-l),I,K

class Eval:
    def __init__(self,p,N):
        g=self.g=p['gamma'][0]
        self.c=np.array(p['c'],float)
        self.w=g*np.array(p['p'],float)
        self.d=(p['mu'][-1]-g)*np.array(p['p'],float)
        self.n=len(self.w)
        T=p['T']
        weights=[];means=[];curvature=0.;times=[]
        self.T=T
        atoms=p['arrival_law']['atoms']
        total=sum(a['weight'] for a in atoms)
        for atom in atoms:
            prob=atom['weight']/total
            x=np.zeros(self.n)
            m=np.asarray(atom['rates'],float)
            for i,(l,r) in enumerate(zip(atom['knots'],atom['knots'][1:])):
                t=r-l
                k=int(math.ceil(N*t/T))
                h=t/k
                u=h*(np.arange(k)+.5)[:,None]
                b=(m[i+1]-m[i])/t
                v=m[i]-g*x
                def mean(s):
                    return x+(v-b/g)*(-np.expm1(-g*s))/g+b*s/g
                means.append(mean(u))
                times.extend((l+h*np.arange(k)).tolist())
                weights.extend([prob*h]*k)
                # For any fixed vertex cover rule, supporting integrated
                # value is bounded via a time-grid mixture of exact min-cut
                # expectations, *not* a derivative approximation in time.
                # Expected max cardinality is 1-Lipschitz in each Poisson mean;
                # its second partials are second differences bounded by 1.
                # Midpoint error <= h^3/24 sup[(sum |mean'|)^2 + sum |mean''|].
                # Apply to the optimal value at arbitrary fixed staffing,
                # including the idle-cost term. Uniform in staffing.
                f=np.exp(-g*h*np.arange(k))
                D=abs(b/g).sum()+f*abs(v-b/g).sum()
                E=g*f*abs(v-b/g).sum()
                curvature+=prob*h**3/24*np.sum(D**2+E)
                x=mean(t)
        self.mu=np.concatenate(means,axis=0)
        self.h=np.array(weights)
        self.times=np.array(times)
        self.const=float(self.h@(self.mu@self.w))
        self.err=curvature
        # The convolution for adjacent residuals only needs entries
        # through 2*test_capacity. Omitted Poisson masses are in the last
        # (overflow) cell. 256-point linear convolution avoids wraparound.
        j=np.arange(171)
        ar=self.mu.T[:,:,None]
        B=np.exp(-ar+j*np.log(ar)-gammaln(j+1))
        self.poisson=np.fft.rfft(B,n=256,axis=2)
        self.cdf=B.cumsum(2)
        self.base=np.zeros((len(self.h),2))
        self.base[:,0]=1.

    def residual(self,i,D,v):
        # X=(N_i-free)^+ truncated at next capacity + 1.
        # D contains the distribution of free seats in REVERSE order.
        cap=D.shape[1]-1
        y=np.fft.irfft(np.fft.rfft(D,n=256,axis=1)*self.poisson[i],n=256,axis=1)
        M=np.empty((len(D),v+2))
        M[:,0]=y[:,:cap+1].sum(1)
        M[:,1:v+1]=y[:,cap+1:cap+v+1]
        M[:,-1]=1-M[:,:-1].sum(1)
        return M

    def card(self,B,I,K,prices):
        # For each direction, removing a pool leaves two independent
        # chain components. The unmatched amount reaching that pool
        # is obtained by serving along the chain toward the removed pool.
        # The positive-part excess at a node is the corresponding
        # difference between the two choices of that node in a min-cut.
        n=self.n
        b=B*K
        zero=lambda k: np.pad(self.base,((0,0),(0,k)))
        def free(x):
            z=x[:,:-1].copy()
            z[:,-1]+=x[:,-1]
            return z
        val=np.zeros(len(self.h))
        msg=zero(0)
        right=[]
        for i in reversed(range(n)):
            z=free(msg)
            cap=z.shape[1]-1
            if I[i]:
                # E min(Poisson(mu_i), b_i + spare_{i+1}).
                k=b[i]+np.arange(cap,-1,-1)
                cdf=self.cdf[i]
                F1=cdf[:,np.maximum(0,k-1)]*(k>0)
                val+=np.sum(z*(self.mu[:,i,None]*F1+k*(1-cdf[:,k])),axis=1)
                msg=self.residual(i,z,b[i])
            else:msg=zero(b[i])
            right.append(msg)
        score=float(val@self.h)
        if not prices:return score,None,None
        # An infinitesimal common increase (decrease) of all capacities
        # selects the smallest (largest) pool subset among min covers.
        # Include i iff the two directional residuals sum to > (>=) b_i.
        small=np.zeros(n);big=np.zeros(n)
        left=zero(b[0])
        for i in range(n):
            if K[i]:
                q=right[n-1-i].cumsum(1)[:,-2::-1]
                a=left[:,:-1]
                strict=1.-(a*q).sum(1)
                weak=1.-(a[:,:-1]*q[:,1:]).sum(1)
                small[i]=strict@self.h
                big[i]=weak@self.h
            if i+1<n:
                left=self.residual(i,free(left),b[i+1]) if I[i] else zero(b[i+1])
        return score,small,big

    def objective(self,b,bonus,prices=True):
        if not bonus:return self.single(b,False,prices)
        original=self.h,self.mu,self.poisson,self.cdf,self.base,self.const,self.c,self.d
        groups=np.floor(np.exp(-self.g*(self.T-self.times))*54).astype(int)
        f=float(self.c@b);g=self.c.copy();h=self.c.copy()
        for j in np.unique(groups):
            ids=groups==j
            self.h,self.mu,self.poisson,self.cdf,self.base=(original[0][ids],original[1][ids],
                 original[2][:,ids],original[3][:,ids],original[4][ids])
            self.const=float(self.h@(self.mu@self.w))
            self.c=np.zeros_like(g)
            self.d=original[-1]*(1-math.exp(-self.g*(self.T-self.times[ids].min())))
            v,q,r=self.single(b,True,prices)
            f+=v;g+=q;h+=r
        self.h,self.mu,self.poisson,self.cdf,self.base,self.const,self.c,self.d=original
        return f,g,h

    def single(self,b,bonus,prices=True):
        b=np.array(b,dtype=int)
        assert min(b)>=0 and max(b)<=80
        delta=self.d if bonus else self.d*0
        cost=self.const+float(self.c@b)
        g,h=self.c.copy(),self.c.copy()
        for dt,I,K in thresholds(self.w,delta):
            val,m,M=self.card(b,I,K,prices)
            cost-=dt*val
            if prices:
                g-=dt*m
                h-=dt*M
        return float(cost),g,h

    def allowance(self,bonus):
        dt=sum(q for q,*_ in thresholds(self.w,self.d if bonus else self.d*0))
        return (dt+max(self.w))*self.err+1.e-4

def support(cuts,c):
    # Use nonnegative weights to combine all supporting hyperplanes.
    # Add payroll whenever necessary to make the resulting slope >= 0.
    slopes=np.array([c]+[r[1] for r in cuts])
    vals=np.array([0.]+[r[0] for r in cuts])
    sol=linprog(-vals,A_ub=-slopes.T,b_ub=np.zeros(len(c)),A_eq=np.ones((1,len(vals))),b_eq=[1.],bounds=(0,None),method='highs')
    if not sol.success:raise ValueError(sol.message)
    w=np.maximum(0.,sol.x)
    w[0]+=float(np.maximum(0,(-(w@slopes)+1.e-7)/c).max())
    w/=w.sum()
    assert np.min(w@slopes)>=0.
    return float(w@vals),w,-sol.ineqlin.marginals

def refine(d,end):
    tier='medium'
    p=d['parameters']
    n=p['m']
    assert p['activity_class']==list(range(1,n+1))+list(range(1,n))
    assert p['activity_pool']==list(range(1,n+1))+list(range(2,n+1))
    assert p['gamma']==[.125]*n and p['mu']==[.125]*n+[.140625]*(n-1)
    coarse=Eval(p,112)
    mean=(coarse.h@coarse.mu)/p['T']
    x0=np.rint(mean).astype(int)
    use=[]
    def seek(prices,first,steps):
        cuts=[];best=(float('inf'),None)
        x=np.array(first,int)
        seen=set()
        for k in range(steps):
            if time.monotonic()+25>=end and k>0:break
            key=tuple(x)
            if key in seen:break
            seen.add(key)
            f,g,h=coarse.objective(x,prices)
            if f<best[0]:best=f,x.copy()
            for grad in (g,h):
                cuts.append((f-grad@x,grad,x.copy()))
            lower,w,target=support(cuts,coarse.c)
            if best[0]-lower<1.e-3:break
            radius=max(1.,8*(.84**k))
            y=np.clip(np.rint(target),np.maximum(0,best[1]-radius),np.minimum(80,best[1]+radius))
            new=np.rint(y).astype(int)
            if tuple(new) in seen:
                direction=np.where(g<-.001,1,np.where(h>.001,-1,0))
                new=np.clip(x+direction,0,80)
            x=new
        return best,cuts
    (cost,staff),_=seek(False,x0,32)
    # Directly search fixed staffing vectors, including non-neighbor
    # transfers between seats covered by different skill chains.
    for length in (-3,2,3,-2,2,-1,1,1,-1):
        if time.monotonic()+240>=end:break
        for i in range(n):
            for j in [-1,*range(max(0,i-6),min(n,i+7))]:
                if i==j or time.monotonic()+240>=end:continue
                y=staff.copy();y[i]+=length
                if j>=0:y[j]-=length
                if y.min()<0 or y.max()>80:continue
                val=coarse.objective(y,False,False)[0]
                if val<cost-1.e-7:cost,staff=val,y
    (_,test),cuts=seek(True,staff,42)
    _,mix,_=support(cuts,coarse.c)
    cand=[tuple(x[2])for x,w in zip(cuts,mix[1:]) if w>1.e-9]
    cand=list(dict.fromkeys([tuple(test),*cand]))
    fine=Eval(p,3300)
    ub=fine.objective(staff,False,False)[0]+fine.allowance(False)
    checks=[]
    for k,x in enumerate(cand):
        if time.monotonic()+90>end and k>0:break
        f,g,h=fine.objective(x,True)
        for grad in (g,h):
            checks.append((f-grad@x,grad,np.array(x)))
    lb,mix,_=support(checks,fine.c)
    lb-=fine.allowance(True)
    assert lb<=ub
    return dict(lower_bound=lb,upper_bound=ub,method='exponential premium partition, signed staffing moves, Poisson population coupling; chain matching cut dual and actual-population maximum-weight staffing')
