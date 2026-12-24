"""Two-class continuous staffing certificate for P0524-small.

Write g=1/8, delta=1/64. Class 2 exits at g*n2 regardless of service.
Operate pool 2 for class 2 first, then as many class 1 as possible;
fill pool 1 with remaining class 1. This gives the instantaneous penalty
q(n,x,y) = g*[max(0,n1-x,n1+n2-x-y) + 1.25*(n2-y)^+].
It also minimizes total expected cost for fixed real staffing x,y.

Proof. Couple any policy with this rule using the same arrivals and
class-2 total death clocks, and shared deaths for class 1 up to the
minimum of the two intensities, marking departures by their conditional
types. The other policy's class-1 cross service can exceed the free
pool-2 capacity by e >=0 (positive part). At its own state, its cost is
>=q+g*.25*e since displaced service of class 2 costs more. Let D be
the positive part of (priority n1 minus other n1). Then generator drift
of D is <= -g*D+delta*e, including at equality. Indeed priority cross
service min(n1,(y-n2)^+) is increasing in n1. Thus expected integral of
gD is <= delta times expected integral of e. The possible reduction
in q is <= gD and delta < g*.25. This even works conditional on the
entire intensity path, and priority is adapted to the original filtration.

The priority process does not depend on x. For y in [a,b] with integer
endpoints, the process for b is stochastically smaller (larger cross
capacity), by the same coupling. Smaller arrivals give smaller processes
since class-1 death intensity at equal class-1 count decreases in n2.
Evaluate q on that smaller process with the actual staffing (x,y).
The resulting objective is piecewise affine with break lines x,y,x+y
integral, hence its minimum over this strip has integral coordinates.
For a substrip within one unit, there are no such intersections in its
interior. It suffices to minimize in real x at each fractional endpoint
using the weighted quantile of residual demand. This does NOT assume that staffing for the original problem is integral.

Per intensity segment, bracket each arrival by stepwise minimum/maximum.
Block births above caps in each chain. This is monotone for the lower.
For the upper use a union bound on blocked arrivals through time T via
the dominating all-slow infinite-server Poisson marginal, followed by
Cauchy-Schwarz for the cost on a path that ever hits an overflow.
Uniformization uses nonnegative recurrences. Each omitted Poisson tail
is bounded geometrically, including the integrated weights. Additional
outward allowance 0.001 for floating-point operations. Numerical bounds,
not a declaration of exact optimality.
"""
from pathlib import Path
import math,sys,time,hashlib,json
import numpy as np
from numba import njit
@njit
def advance(p,area,y,l1,l2,h):
    # one uniformization step for a time slab
    nx,ny=p.shape
    rate=36.
    a=l1/rate;b=l2/rate
    c=np.empty_like(p);u=np.empty_like(p);v=np.empty_like(p)
    w=np.empty_like(p)
    for i in range(nx):
        for j in range(ny):
            u[i,j]=(.125*i+.015625*min(i,max(0,y-j)))/rate
            v[i,j]=(.125*j)/rate
            c[i,j]=1.-u[i,j]-v[i,j]-(a if i+1<nx else 0.)-(b if j+1<ny else 0.)
            assert c[i,j]>=0.
    z=rate*h
    m=int(math.ceil(z+11*math.sqrt(z)+26))
    weight=np.empty(m+1);integral=np.empty(m+1)
    weight[0]=math.exp(-z)
    for k in range(1,m+1):weight[k]=weight[k-1]*z/k
    assert weight[m]*z/(m+1)/(1-z/(m+2))<1.e-17
    tail=0.
    for k in range(m,-1,-1):
        integral[k]=tail/rate
        tail+=weight[k]
    end=np.zeros_like(p)
    for k in range(m+1):
        for i in range(nx):
            for j in range(ny):
                t=p[i,j];end[i,j]+=weight[k]*t;area[i,j]+=integral[k]*t
                a1=p[i-1,j]*a if i>0 else 0.
                a2=p[i,j-1]*b if j>0 else 0.
                d1=p[i+1,j]*u[i+1,j] if i+1<nx else 0.
                d2=p[i,j+1]*v[i,j+1] if j+1<ny else 0.
                w[i,j]=t*c[i,j]+a1+a2+d1+d2
        p,w=w,p
    return end
def solve(d,h=1.,goal=.002):
    p=d['parameters'];atoms=p['arrival_law']['atoms']
    assert p['activity_class']==[1,2,1] and p['activity_pool']==[1,2,2]
    assert (p['T'],p['gamma'],p['mu'],p['c'],p['p'])==(120,[.125,.125],[.125,.125,.140625],[8,9],[1.,1.25])
    assert all(t['knots']==[0,60,120] for t in atoms)
    assert h in (.25,.5,1.,2.)
    A,B=86,96
    lm=np.max(np.concatenate([t['rates']for t in atoms]),axis=0)+1.e-11
    assert lm[0]<3.1 and lm[1]<3.9
    prob=120*sum(l*math.exp(-8*l+k*(1+math.log(8*l/k)))for l,k in zip(lm,[A,B]))
    caploss=120*sum(w*math.sqrt(prob*(8*l+(8*l)**2))for w,l in zip([.125,.15625],lm))
    # If one pool alone costs 504 or more it cannot improve the known upper.
    # The outside region has lower bound 504 regardless of any incumbent.
    total=sum(t['weight']for t in atoms)
    grid={}
    def distribution(y,upper):
        y=float(y)
        if (y,upper) in grid:return grid[y,upper]
        avg=np.zeros((A+1,B+1))
        for t in atoms:
            v=np.asarray(t['rates']);mass=np.zeros_like(avg);mass[0,0]=1.
            area=np.zeros_like(avg)
            for l,r in zip(v,v[1:]):
                q=np.linspace(l,r,int(60/h)+1)
                vals=np.maximum(q[:-1],q[1:])+1.e-11 if upper else np.minimum(q[:-1],q[1:])-1.e-11
                for a,b in vals:mass=advance(mass,area,y,a,b,h)
            assert abs(mass.sum()-1)<1.e-9 and abs(area.sum()-120)<1.e-7
            avg+=area*(t['weight']/total)
        grid[y,upper]=avg
        return avg
    i,j=np.indices((A+1,B+1))
    def opt(area,y):
        # Residual count n1 after using spare capacity in pool 2.
        r=np.maximum(0,i-np.maximum(0,y-j))
        ix=np.argsort(r.ravel())
        # payroll slope 8, unit penalty .125, total horizon 120.
        w=area.ravel()[ix];v=r.ravel()[ix]
        x=float(v[np.searchsorted(np.cumsum(w),w.sum()-8/.125)])
        cost=8*x+9*y+.15625*(area*np.maximum(0,j-y)).sum()+.125*(np.maximum(0,v-x)*w).sum()
        return float(cost),x,y
    lower=[];uppers={}
    def branch(a,b):
        area=distribution(b,False)
        points=range(a,b+1) if b-a>1 else (a,b)
        v,x,y=min(opt(area,k) for k in points)
        lower.append((v-.001,a,b,x,y))
        if y not in uppers:
            v,x,y=opt(distribution(y,True),y)
            uppers[y]=(v+.001+caploss,x,y)
    branch(0,56)
    while True:
        lo,a,b,x,y=min(lower);hi,X,Y=min(uppers.values())
        lo=min(504.,lo)
        print('staffing',a,b,X,Y,lo,hi,flush=True)
        assert lo<=hi and hi<504
        if hi-lo<=goal*hi or b-a<=.0625:break
        lower.remove(min(lower));m=(a+b)//2 if b-a>1 else (a+b)/2
        branch(a,m);branch(m,b)
    return dict(lower_bound=lo,upper_bound=hi,method='priority coupling, continuous staffing strip cuts and uniformized two-class occupation measures',
                proof_data=dict(slabs=round(120/h),caploss=caploss,strip_bounds=sorted(lower),upper_policies=sorted(uppers.values()),
                policy='pool 2: class 2 then class 1. pool 1: remaining class 1',staff=[X,Y],caps=[A,B],allowance=.001))
if __name__=='__main__':
    n,src,out,sec=sys.argv[1:];assert n=='P0524-small'
    inp=Path(src).read_bytes();sha=hashlib.sha256(inp).hexdigest()
    assert sha=='345872959354f0251c412a1d10e6a86fb439b8e26ae93c6d33d688cbf7649d43'
    z=solve(json.loads(inp),.25,.0006)
    Path(out).with_name('staff524_certificate.json').write_text(json.dumps(z.pop('proof_data')))
    z.update(case_key=n,instance_sha256=sha,inputs=[sha,None])
    Path(out).write_text(json.dumps(z,allow_nan=False))

