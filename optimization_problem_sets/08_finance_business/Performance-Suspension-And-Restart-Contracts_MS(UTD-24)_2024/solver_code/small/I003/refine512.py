"""Original work/suspension contract with costly restart. No cooldown or stage restriction."""
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from solve import store
import math

def refine(d,tier,fn,end):
    r,rho,mu,ml,b,c,R,K,bar=(d[k]for k in ('r','rho','mu','mu_low','b','c','R','K','W_max'))
    beta=b/(mu-ml);delta=rho-r;v=ml*R/r;G=(mu*R-c)/r
    assert G>v and delta>0 and K>0
    k=math.sqrt(2*r/mu)/beta
    H=math.log(2*k*(G-v)*r/rho)/k
    assert H<min(bar,mu*beta/rho)
    # Continuous work with IC jump beta, pay excess at H, suspend forever at W=0.
    # f(w)=cosh(k*(H-w))/cosh(kH), flat above H. No negative jumps, so
    # f(w+beta)-f(w)-beta f'(w)<=beta^2*k^2 f(w)/2. Thus E exp(-r tau)<=f(H).
    ruin=1/math.cosh(k*H)
    lower=G-rho*H/r-(G-v)*ruin-K-1.e-7
    upper=G+1.e-7
    cert=dict(k=k,cap=H,ruin_bound=ruin,gross=G,salvage=v,lower=lower,upper=upper,
        policy='Always work, flow b, drift rho W - mu beta, at each success add beta and pay excess over H. Starting at H pay initial K; suspend forever at W=0. E discounted bonus cost <= H + (rho-r) H/r by promise dynamics. Cosh discounted stopping certificate.')
    if tier=='small':
        # V=principal payoff + promise. For a concave, nondecreasing supersolution,
        # all larger IC jumps and all random switching martingales are dominated.
        # A fixed action subsolution needs neither concavity nor suspension constraints.
        # Check both one-sided slopes at every grid knot. All residuals are affine
        # between knots since beta is a whole number of mesh cells. V is flat above H.
        records=[]
        def grid(cap,q,superior):
            h=beta/q;J=round(cap/h);X=h*np.arange(J+1)
            assert 0<X[-1]<min(bar,mu*beta/rho)
            ia=[];ja=[];va=[];rhs=[]
            def row(items,y):
                idx=len(rhs)
                for j,vv in items:
                    ia.append(idx);ja.append(j);va.append(vv)
                rhs.append(y)
            for j in range(J+1):
                if superior:
                    if j<J:row([(j,1.),(j+1,-1.)],0.)
                    if j>0 and j<J:row([(j-1,1.),(j,-2.),(j+1,1.)],0.)
                for t in (j-1,j):
                    if not 0<=t<J:continue
                    sg=1. if superior else -1.
                    vel=(rho*X[j]-mu*beta)/h
                    row([(t,-sg*vel),(t+1,sg*vel),(j,-sg*(r+mu)),(min(J,j+q),sg*mu)],sg*(delta*X[j]-r*G))
                    if superior:
                        vv=rho*X[j]/h
                        row([(t,-vv),(t+1,vv),(j,-r)],delta*X[j]-r*v)
            if superior:row([(J,-r)],delta*X[-1]-r*G)
            M=coo_matrix((va,(ia,ja)),shape=(len(rhs),J+1)).tocsr()
            bounds=[(v,100.)if superior else (-100.,v)]+[(-100.,100.)]*J
            obj=np.ones(J+1)/J if superior else -np.ones(J+1)/J
            res=linprog(obj,A_ub=M,b_ub=rhs,bounds=bounds,method='highs',options={'time_limit':45.})
            if not res.success:return None
            V=res.x
            if superior:
                V=np.r_[V[0],V[0]+np.cumsum(np.maximum(0.,np.minimum.accumulate(np.diff(V))))]
            err=max(float(np.max(M@V-rhs)),0.)/r+2.e-6
            V=V+(err if superior else -err)
            val=float(np.max(V-X))-(0 if superior else K)
            return dict(cap=X[-1],q=q,value=val,promise=float(X[np.argmax(V-X)]),V=V.tolist(),residual_correction=err,upper=superior)
        for q in (5,14,32):
            ub=grid(.72,q,True)
            if ub is not None:
                records.append(ub);upper=min(upper,ub['value'])
            for cap in (.15,.23,.30,.36,.44,.54):
                lb=grid(cap,q,False)
                if lb is not None:
                    records.append(lb);lower=max(lower,lb['value'])
                if upper-lower < 1.e-10*upper:break
            if upper-lower<1.e-10*upper:break
        cert.update(PL=records,proof='On each cell V=principal payoff+W is affine. For an upper certificate require V concave nondecreasing; rV >= rG-(rho-r)W+(rho W-mu beta)Vprime+mu(V(W+beta)-V(W)) and rV >= rv-(rho-r)W+rho WVprime. Extend constantly after cap. For lower use first inequality reversed on [0,cap] with V(0)<=v, initial promise maximizing V-W, clipped beta strategy as before. All lower values include initial charge K.')
    assert lower<=upper
    store('restart.json',cert)
    return dict(lower_bound=lower,upper_bound=upper,method='Full-horizon contract via capped promise and discounted ruin bound; small uses piecewise-linear verification inequalities')

