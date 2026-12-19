from fractions import Fraction
from statistics import NormalDist
from math import sqrt,exp,pi
import numpy as np
D=1<<36
def make_instance(base,instance_id,seed,target):
    p=base["parameters"];w=np.asarray(p["portfolio_weights"]);norm=p["ground_norm"]
    a=np.asarray(norm["matrix"])
    assert np.array_equal(a,np.diag(np.diag(a))) and np.all(np.diag(a)>0)
    mu=-float(w@np.array(p["nominal"]["mean"]))
    sd=sqrt(float(w@np.array(p["nominal"]["covariance"])@w))
    coords=[abs(Fraction(float(i))/Fraction(float(d))) for i,d in zip(w,np.diag(a))]
    if norm["order"]==1:dual=max(coords)
    elif norm["order"]=="infinity":dual=sum(coords)
    elif norm["order"]==2:dual=Fraction(sqrt(float(sum(i*i for i in coords))))
    else:raise ValueError("Unsupported ground norm")
    budget=dual*Fraction(float(p["wasserstein_radius"]))
    n=target+7+seed%31
    return dict(id=instance_id,seed=seed,target=target,variables=n+1,constraints=n+1,cells=n,loss_mean=mu,loss_sd=sd,
                tail=str(Fraction(p["tail_probability"])),budget=str(budget),loss_denominator=D)

def advance(x,history):
    n=x["cells"];a=Fraction(x["tail"]);af=float(a);mu=x["loss_mean"];sd=x["loss_sd"]
    z=NormalDist();nom=mu+sd*z.inv_cdf(1-af)
    y=np.fromiter((round(D*(mu+sd*z.inv_cdf(1-af+af*(j+.5)/n))) for j in range(n)),np.int64,count=n)
    assert np.all(np.diff(y)>0)
    cs=np.cumsum(y)
    capacity=Fraction(x["budget"])*D*n/a
    low,high=0,n
    while low<high:
        k=(low+high)//2
        if k*int(y[k])-(int(cs[k-1]) if k else 0)<=capacity:low=k+1
        else:high=k
    k=low
    q=(capacity+int(cs[k-1]))/(D*k)
    za=z.inv_cdf(1-af)
    def cost(v):
        zv=(v-mu)/sd
        return (v-mu)*(z.cdf(zv)-z.cdf(za))+sd*(exp(-zv*zv/2)-exp(-za*za/2))/sqrt(2*pi)
    lo=nom;hi=max(nom+1,float(q)+1)
    while cost(hi)<float(Fraction(x["budget"])):hi+=hi-nom
    for _ in range(75):
        mid=(lo+hi)/2
        if cost(mid)<float(Fraction(x["budget"])):lo=mid
        else:hi=mid
    return {"operation":"finish","result":{"sense":"max","value":float(q),"claim":"finite_optimal","lower_bound":float(q),"upper_bound":float(q),
        "witness":{"threshold_exact":str(q),"active_atoms":k,"excess_rule":"max(0,q-y_i)","gaussian_equation_41_numerical_root":(hi+lo)/2},
        "proof":"Nonnegative per-atom excesses have lower epigraph bound q-y_i. Their least possible weighted sum is strictly increasing at the certified root. The root exhausts the transport budget. The separate Gaussian root uses the analytic truncated-normal first moment."}}

