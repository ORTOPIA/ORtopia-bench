from math import exp,sqrt,pi,erfc
from statistics import NormalDist
from fractions import Fraction
import numpy as np
def verify(x,p,history):
    n=x["cells"];D=x["loss_denominator"];a=Fraction(x["tail"]);af=float(a);mu=x["loss_mean"];sd=x["loss_sd"]
    q=Fraction(p["witness"]["threshold_exact"]);nd=NormalDist()
    grid=np.fromiter((round(D*(mu+sd*nd.inv_cdf(1-af+af*(j+.5)/n))) for j in range(n)),dtype=np.int64,count=n)
    # Compare integer ticks against the exact rational cut without floating point classification.
    lim=(q*D).__floor__();mask=grid<=lim;k=int(mask.sum());summed=int(np.sum(grid[mask]))
    cost=(k*q-Fraction(summed,D))*a/n
    root=p["witness"]["gaussian_equation_41_numerical_root"]
    zn=nd.inv_cdf(1-af);zr=(root-mu)/sd
    f=(root-mu)*(.5*erfc(zn/sqrt(2))-.5*erfc(zr/sqrt(2)))+sd*(exp(-zr*zr/2)-exp(-zn*zn/2))/sqrt(2*pi)
    ok=(k==p["witness"]["active_atoms"] and k>=1 and np.all(grid[1:]>grid[:-1]) and cost==Fraction(x["budget"])
        and abs(f-float(cost))<1e-10*max(1.,float(cost)) and float(q)==p["value"]==p["upper_bound"]==p["lower_bound"]
        and p["claim"]=="finite_optimal" and x["variables"]==n+1==x["constraints"])
    return dict(passed=bool(ok),issues=[] if ok else ["Atom transport budget, Gaussian check or threshold failed"],value=float(q),variables=n+1,constraints=n+1)

