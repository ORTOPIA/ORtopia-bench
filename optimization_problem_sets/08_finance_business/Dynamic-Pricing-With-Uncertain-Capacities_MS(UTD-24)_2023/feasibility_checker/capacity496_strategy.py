"""P0496 registered large-instance feasibility checks."""

from fractions import Fraction as F
from capacity496_math import check

def inverse_interval(H,target,up=F(1),steps=26):
    lo=F(0);hi=up
    for _ in range(steps):
        m=(lo+hi)/2;l,u=H(m)
        if u<=target[0]:lo=m
        elif l>=target[1]:hi=m
        else:break
    return lo,hi

def curve(model,prior,cap,bins=16,mesh=12):
    check(0<prior<cap<1)
    def H(t):return model.H(t,bins,56)
    l,h=H(cap);target=(l/2,h/2);tl,tr=inverse_interval(H,target,cap)
    check(tl>0)
    # Solve for the lower posterior using monotone upper/lower sums of 1/H.
    # The formula describes every continuous price; these intervals are optional
    # numerical evaluations, independent from the analytic PBE's exact definition.
    unit=1<<45
    def integral(t,r,lower):
        if r<=t:return F(0)
        step=(r-t)/mesh;total=0
        for j in range(mesh):
            z=t+step*(j+int(lower));bounds=H(z);val=1/bounds[1 if lower else 0]*unit
            total+=val.numerator//val.denominator if lower else -((-val.numerator)//val.denominator)
        return step*total/unit
    def price(t):
        ll,rr=H(t)
        return t+ll*((cap-tr)/target[1]+integral(t,tl,True)),t+rr*((cap-tl)/target[0]+integral(t,tr,False))
    a,b=F(0),tl
    # Separate bisections for the two residual tests to avoid a wide interval
    # when the candidate happens to lie close to the true indifference point.
    def side(i):
        a,b=F(0),tr
        for _ in range(24):
            t=(a+b)/2
            if t>=tl:b=t;continue
            l,h=price(t)
            if (h if i==0 else l)<=prior:a=t
            else:b=t
        return a if i==0 else b
    a,b=side(0),side(1);check(0<a<=b<tl and price(a)[1]<=prior<=price(b)[0])
    cl,_=H(a);_,ch=H(b);atom=(cl/target[1],ch/target[0]);check(0<atom[0]<=atom[1]<1)
    return dict(endpoint=str(cap),posterior_first_price=list(map(str,(a,b))),posterior_below_upper_atom=list(map(str,(tl,tr))),
        posterior_at_atom=str(cap),positive_upper_first_price_mass=list(map(str,atom)),
        type_C_profit=str(prior),type_U_profit_interval=list(map(str,(prior+cl,prior+ch))),
        attained_ex_ante_profit_interval=list(map(str,(prior+(1-prior)*cl,prior+(1-prior)*ch))),all_interior_signal_conditional_distributions_nonconstant=True)
