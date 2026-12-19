"""P0053 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    C,T,N=d['counties'],d['periods'],d['cap'];K=N.bit_length()
    shapes={'x':(C,),'z':(C,),'bit':(C,K),'product':(C,K),'fund':(T,C),'rate':(T,C),'state':(T,6),'excess':(1,)}
    if any(k not in s or np.shape(s[k])!=i or not np.isfinite(s[k]).all() for k,i in shapes.items()):return dict(passed=False)
    x,z,bit,pr,b,r,state,h=[np.asarray(s[k]) for k in shapes];l=1/N;low=a['low'];high=a['high']
    worst=0.
    def violation(*terms):
        nonlocal worst
        for y in terms:worst=max(worst,float(np.max(y,initial=0)))
    violation(a['n']-x,x-N,abs(x-np.rint(x)),abs(x-bit@(2**np.arange(K))),abs(bit-np.rint(bit)),-bit,bit-1,
              abs(pr-bit*z[:,None]),abs(z-1/x),-h,x.sum()-N-h)
    violation(low-b,b-high,b.sum(1)-a['budget'],b[:-1]-b[1:]-d['drop'],d['rmin']-r)
    violation(low*z+l*b-l*low-r,high*z+b-high-r,r-high*z-l*b+l*high,r-b-low*z+low)
    alpha,eps,delta,beta,gamma,phi,sigma,zeta,mu=a['rates']
    S,P,I,A,R,D=state[:-1].T
    tx=(b[:-1].sum(1)-r[:-1]@a['n'])/d['mat']
    change=np.column_stack((eps*P+delta*R-alpha*S,alpha*S-(eps+gamma+beta)*P,beta*P-phi*I,
                            gamma*P+sigma*R+phi*I-(zeta+mu)*A-tx,zeta*A+tx-(delta+sigma)*R,mu*A))
    violation(-state,abs(state[0]-a['initial']),abs(np.diff(state,axis=0)-d['delta']*change))
    objective=float(d['lambda_D']*state[-1,5]+d['lambda_A']*state[:,3].sum()+d['lambda_pr']*(a['prescription']@x)+
                    d['lambda_SVI']*(a['svi']@x)+d['lambda_Pop']*(a['pop']@b.sum(0))+d['lambda_inf']*h[0])
    return dict(passed=worst<=8e-5,max_violation=worst,objective=objective,new_facilities=int(np.rint(x-a['n']).sum()),
                total_funded=float(b.sum()),actual_product_relaxation_max=float(np.max(abs(r-b*z))))
