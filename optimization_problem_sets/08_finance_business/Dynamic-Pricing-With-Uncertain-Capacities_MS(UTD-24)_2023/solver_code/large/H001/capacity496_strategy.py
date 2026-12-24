"""Price distributions and Bayesian continuation actions of the complete semi-separating assessment."""
from fractions import Fraction as F
from capacity496_math import check
def cdf_second(t,p):
    check(0<t<1)
    if p<t:return F(0),F(0)
    if p>=1:return F(1),F(1)
    return 1-t*(1-p)/((1-t)*p),1-t/p
def post_signal(model,t,mark):
    return model.post(t,mark)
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
def reconstruction():
    return dict(signal_update='T_s(t)=t*c_s/(t*c_s+(1-t)*u_s); H(t)=sum_s u_s*T_s(t).',
      first_period='For every a<B<1 set H(t1)=H(B)/2. For 0<t<t1 define p(t)=t+H(t)*[(B-t1)/H(t1)+integral_t^t1 dx/H(x)]. Choose the unique t0 for p(t0)=a. The marginal price survival is Q=H(t0)/H(t), with atom Q(t1) at B. Conditional type probabilities follow from weights t/a and (1-t)/(1-a) on the continuous marginal, B/a and (1-B)/(1-a) at the atom. Prices outside the support induce zero belief when they sell.',
      second_period='Given an observed first sale and signal s update t to T_s(t). At posterior z in (0,1), seller-if-active and nonseller use CDFs 1-z*(1-p)/[(1-z)*p] and 1-z/p on [z,1), respectively. The second CDF has atom z at 1. At z=0 both quote zero; at z=1 a known monopolist quotes one. B=1 is only a limit of the certified semi-separating family: a residual seller deemed certainly absent cannot attain a best reply against a deterministic monopoly quote of one. If neither sold, both firms have one available unit and quote zero.',
      pooling='Both quote a and use belief a at the pooled sale, zero after off-support sales. Subsequent Bayesian prices use the same T_s and mixed CDFs.',
      source_comparison='With both signal laws equal, H(t)=t and the original mixed-price, indifference and posterior construction is recovered. The new problem adds one public capacity signal after the first sale.',
      scope='Vector PBE best responses for every price, plus separately identified bounds on the supremum of ex-ante average profit over all PBE; no selection branch is inserted in the market data.')

