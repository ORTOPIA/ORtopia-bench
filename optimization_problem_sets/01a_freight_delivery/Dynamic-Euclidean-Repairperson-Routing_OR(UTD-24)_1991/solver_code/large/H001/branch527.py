import numpy as np,math,time

def go(d,a,end):
    assert d['arrival_rate']=='1/4' and d['service_times']==['1/2','3/2']
    assert d['service_probabilities']==['1/2','1/2'] and d['server_count']==d['speed']==1
    L=d['coordinate_denominator']
    X=np.column_stack((a['x'],a['y']))/L
    w=a['weight']/a['weight'].sum()
    hub=X.T@w
    for _ in range(200):
        v=X-hub
        t=w/np.maximum(np.linalg.norm(v,axis=1),1.e-13)
        hub=(X.T@t)/sum(t)
    # Dual affine minorant of the sum of distances, on the unit box.
    v=X-hub
    radius=np.linalg.norm(v,axis=1)
    V=v/np.maximum(radius[:,None],1.e-11)
    median=float(w@np.sum(X*V,axis=1)-np.maximum(0,w@V).sum())-1e-10
    D=np.hypot(X[:,0,None]-X[:,0],X[:,1,None]-X[:,1])
    rho=l=.25
    pair=float(w@D@w)
    lower=1+(l*1.25/2+rho*pair+(1-rho)*median)/(1-rho)
    def evaluate(h):
        r=np.linalg.norm(X-h,axis=1)
        assert min(r)>1.e-10
        G=r[:,None]+r[None,:]-D
        B=1+2*r
        eb2=w@(1.25+4*r+4*r*r)
        eb=w@B
        assert l*eb<1.
        # theta_i=E[exp(-lY)|i]. On 0<=x<=r_i, P(R>x|i)=1-theta_i exp(l*x).
        # k,kk integrate the piecewise linear and squared saving factors.
        # m integrates R*(1-min(1,R/r_i)) against l*exp(l R).
        z=l*r
        k=kk=m=0.
        for n in range(18):
            t=z**n/math.factorial(n)
            k=k+t/(n+1)
            kk=kk+2*t/(n+2)
            m=m+l*r*r*t/((n+2)*(n+3))
        g=G@w
        avg=w@g
        gb=G@(w*B);g2=(G*G)@w
        # In the second moment balance of Y, E[R^2]=E[Y^2]-2 E[R]/l.
        # Condition the mixed saving term E[g_i*R_i] on the current site
        # and substitute E[R_i]=B_i+E[R]-g_i+sum_j w_j G_ij k_j theta_j
        #                         -(1-theta_i)/l.
        div=2/l-2*eb+2*avg
        const=(eb2-w@(2*gb-g2)-2*w@(g*(B-g-1/l)))/div
        coef=(2*gb*k-g2*kk+2*g*m-2*g/l-2*k*(G@(w*g)))/div
        base=1+w@r+const-avg
        slope=coef+g*k
        # The first moment gives w @ ((1+l*g*k)*theta)=1-l*eb+l*avg.
        # Bound theta below by the dominating return-to-hub virtual
        # workload transform and above by Y>=S_i+r_i. Maximize the
        # affine mean response time by a scalar dual price.
        psi=.5*(math.exp(-l*.5)+math.exp(-l*1.5))
        transform=psi*np.exp(-2*l*r)
        lo=transform*(1-l*eb)/(w@transform)
        # Conditional on predecessor i and new site j, the lowest
        # possible synchronized completion occurs at R=0 or R=r_i.
        # Thus Y' >= S_j+r_j+min(r_j,D_ij), with i independent of j.
        hi=psi*np.exp(-l*r)*(w@np.exp(-l*np.minimum(r[None,:],D)))+1.e-12
        # Lower bound the residual transform using the independent
        # tilted service mean; upper bound by concavity of -x log x.
        tilted=(.5*math.exp(-.5*l)+1.5*math.exp(-1.5*l))/(2*psi)
        Z=l*G
        J=np.ones_like(Z)
        np.divide(np.expm1(Z),Z,out=J,where=abs(Z)>1.e-11)
        F=1+l*r[:,None]*J
        H=np.exp(Z)
        # For fixed theta, Jensen gives -(log(theta)+l*r)*theta for
        # the tail. Maximise the scalar tail over each current interval.
        for _ in range(14):
            x=np.clip(np.exp(-1-l*r),lo,hi)
            tail=np.maximum(0.,-x*(np.log(x)+l*r))
            newlo=transform*((w*lo)@F+(w*(l*tilted)*lo)@H)
            newhi=transform*((w*hi)@F+(w*tail)@H)
            lo=np.maximum(lo,newlo-1.e-9);hi=np.minimum(hi,newhi+1.e-9)
            assert np.all(lo<=hi+1.e-9)
        price=1+l*g*k
        target=1-l*eb+l*avg
        sel=np.argsort(slope/price)[::-1]
        volume=w*price
        j=min(len(w)-1,np.searchsorted(np.cumsum((hi-lo)[sel]*volume[sel]),target-volume@lo))
        eta=(slope/price)[sel[j]]
        residual=slope-eta*price
        upper=base+eta*target+w@np.maximum(lo*residual,hi*residual)
        return float(upper),dict(hub=h.tolist(),theta_price=float(eta),load=float(l*eb))
    upper,rule=min([evaluate(hub),evaluate(X.T@w),evaluate(np.array([.5,.5]))],key=lambda z:z[0])
    import scipy.optimize as opt
    def f(h):
        nonlocal upper,rule
        if time.monotonic()+12>=end:raise TimeoutError
        r=np.linalg.norm(X-h,axis=1)
        if min(r)<1.e-8 or l*(1+2*(w@r))>.999:return 1.e3
        u,v=evaluate(h)
        if u<upper:upper,rule=u,v
        return u
    try:
        opt.minimize(f,hub,bounds=[(0,1)]*2,method='Nelder-Mead',options=dict(xatol=1.e-7,maxiter=390))
    except TimeoutError:pass
    assert lower<=upper
    return dict(lower_bound=float(lower-1.e-7),upper_bound=float(upper+1.e-7),
        method='stationary overlap-pair lower and FCFS interrupted return via coupled predecessor conditional transform enclosures')
