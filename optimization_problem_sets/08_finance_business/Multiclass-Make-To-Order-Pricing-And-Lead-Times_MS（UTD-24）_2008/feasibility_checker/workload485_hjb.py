"""P0485 registered large-instance feasibility checks."""

from fractions import Fraction as F
from workload485_witness import check

POSITION=1<<32

CONTROL=1<<22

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
