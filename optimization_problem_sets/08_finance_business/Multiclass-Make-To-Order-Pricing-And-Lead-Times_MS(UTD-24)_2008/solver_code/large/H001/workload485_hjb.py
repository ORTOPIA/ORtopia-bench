"""Riccati-guided policy search and interval certificates over the entire reflected workload domain."""
from fractions import Fraction as F
from workload485_witness import mul,div,point,minus,add,check
POSITION=1<<32
CONTROL=1<<22


def suggest(co,k,M,perturb=(0.,0.)):
    import numpy as np
    alpha,kappa,var,width,fee=(sum(map(float,co[key]))/2 for key in ('alpha','kappa','variance','width','boundary'))
    A=var*fee/(2*width);quad=fee*fee/(4*alpha);lin=kappa*fee
    t=np.linspace(0.,1.,M+1);mid=(t[:-1]+t[1:])/2;opt=lin*mid-quad*mid*mid
    low=float(max(0.,np.max(opt)));high=max(A+float(np.max(opt))+1,low+1)
    for _ in range(55):
        q=(low+high)/2
        if np.mean(A/(q-opt))>1:low=q
        else:high=q
    weights=A/(high-opt)
    weights*=np.exp(perturb[0]*np.cos(2*np.pi*mid)+perturb[1]*np.sin(2*np.pi*mid))
    x=np.r_[0.,np.cumsum(weights)/weights.sum()];xx=np.rint(x*POSITION).astype('<i8');xx[0]=0;xx[-1]=POSITION
    p=np.rint(np.clip(fee*mid/(2*alpha)-kappa,-k,k)*CONTROL).astype('<i4')
    return xx,p


def bounds(co,k,x,controls):
    M=len(controls);check(2<=M<=262144 and len(x)==M+1 and int(x[0])==0 and int(x[-1])==POSITION)
    alpha=co['alpha'];ka=co['kappa'];fee=co['boundary']
    amp=div(mul(co['variance'],fee),mul(point(2),co['width']))
    lo=None;hi=None
    for j,pc in enumerate(controls):
        dx=int(x[j+1])-int(x[j]);p=F(int(pc),CONTROL);check(dx>0 and abs(p)<=k)
        slope=F(POSITION,M*dx)
        # The test potential's spatial derivative is boundary_fee*j/M at knot j.
        # Boundary Itô terms cancel exactly for either reflecting regulator.
        y=(fee[0]*j/M,fee[1]*(j+1)/M)
        drift=mul(amp,point(slope))
        # Minimizing over the full real line is a valid lower relaxation of the action box.
        low=drift[0]+mul(ka,y)[0]-y[1]**2/(4*alpha[0])
        xx=(p+ka[0],p+ka[1]);cost=alpha[1]*max(abs(xx[0]),abs(xx[1]))**2
        high=drift[1]+cost+mul(point(-p),y)[1]
        lo=low if lo is None else min(lo,low);hi=high if hi is None else max(hi,high)
    return lo,hi


def independently_replay(co,k,x,policy):
    # Direct check of the Itô inequalities by interval minimization on each original
    # workload interval, using explicit endpoint enumeration for coefficient products.
    M=len(policy);check(2<=M<=262144 and len(x)==M+1 and x[0]==0 and x[-1]==POSITION);l,u=None,None
    a0,a1=co['alpha'];cc=co['boundary'];kap=co['kappa'];var=co['variance'];wide=co['width']
    for j,tick in enumerate(policy):
        f=F(int(tick),CONTROL);dx=x[j+1]-x[j];check(dx>0 and -k<=f<=k)
        lo=cc[0]*F(j,M);hi=cc[1]*F(j+1,M)
        dl=F(POSITION,M*dx)*var[0]*cc[0]/(2*wide[1]);du=F(POSITION,M*dx)*var[1]*cc[1]/(2*wide[0])
        # Completing the square eliminates the unrestricted drift in the lower inequality.
        bound=dl+min(z*y for z in kap for y in (lo,hi))-hi*hi/(4*a0)
        chosen=du+a1*max((f+v)**2 for v in kap)+max(-f*lo,-f*hi)
        l=bound if l is None else min(l,bound);u=chosen if u is None else max(u,chosen)
    check(l<=u);return l,u


def stationary_crosscheck(co,x,p):
    # Width and variance intervals enter monotone exponent bounds. Exact integral
    # of exp(z*t) on t in [0,1] is enclosed by a convergent power series. Intermediate
    # endpoints are rounded outwards to keep the independent check compact.
    sc=1<<72
    def floor(a):return F(a.numerator*sc//a.denominator,sc)
    def ceil(a):return -floor(-a)
    def powseries(z,mean):
        v=F(1);num=F(1);k=0
        while True:
            k+=1;v=v*z/(k+int(mean));num+=v
            if k>=10 and abs(z)/(k+2)<F(1,2) and abs(v)*2<1/sc:
                rem=2*abs(v*z)/(k+1);return floor(num-rem),ceil(num+rem)
    density=point(1);normal=point(0);cost=point(0)
    for j,raw in enumerate(p):
        dx=F(x[j+1]-x[j],POSITION);f=F(int(raw),CONTROL);width=mul(co['width'],point(dx))
        z=div(mul(point(-2*f),width),co['variance'])
        avg=(powseries(z[0],True)[0],powseries(z[1],True)[1]);mass=mul(width,mul(density,avg))
        normal=add(normal,mass);runs=[(f+v)**2 for v in co['kappa']]
        if f+co['kappa'][0]<=0<=f+co['kappa'][1]:runs.append(F(0))
        cost=add(cost,mul(mass,mul(co['alpha'],(min(runs),max(runs)))))
        ef=(powseries(z[0],False)[0],powseries(z[1],False)[1]);ll,rr=mul(density,ef);density=(floor(ll),ceil(rr))
    cost=add(cost,mul(point(F(1,2)),mul(co['variance'],mul(co['boundary'],density))))
    return div(cost,normal)
