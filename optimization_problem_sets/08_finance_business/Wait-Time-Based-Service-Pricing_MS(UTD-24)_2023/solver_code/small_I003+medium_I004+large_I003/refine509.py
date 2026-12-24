"""Long-run wait-dependent pricing, quadratic service utility and linear cost of waiting.
Bound the full continuous-time control via the average-reward generator on a PL bias.
No finite-horizon menu values are used as bounds.
"""
import math, time
import numpy as np
from solve import store

def refine(d,tier,fn,end):
    a=d['utility_linear_coefficient_eighths']/8;lam=d['arrival_rate_eighths']/8
    C=d['service_cap_minutes'];c=d['waiting_cost_quarter_units']/4
    assert a>C and c>0 and d['empty_initial_workload']
    # U(t)=a*t-t^2/2. Interior duration t is induced by p=a-t iff t^2/2 >= c*w.
    # At duration C, choose the maximum feasible price satisfying participation.
    U=a*C-C*C*.5
    W=U/c
    def run(H):
        h=1/H;N=round(H*W);M=round(H*C)
        assert N*h==W and M*h==C
        nodes=np.arange(N+1)*h;dur=np.arange(M+1)*h
        y=np.sqrt(2*c*nodes)
        G=np.ceil(y*H).astype(int)
        pay=(a-dur)*dur
        caps=np.minimum(pay[-1],U-c*nodes)
        k0=np.maximum(1,G).tolist();cap=caps.tolist()
        V=np.empty(N+M+1)
        def sweep(g):
            if time.monotonic()>end-1:raise TimeoutError
            V[N:]=-g*dur
            for i in range(N-1,-1,-1):
                v=V[i+M]+cap[i]
                k=k0[i]
                if k<M:
                    v=max(v,float(np.max(pay[k:M]+V[i+k:i+M])))
                    # Real-valued tie duration (except at zero).
                    if i:
                        t=y[i];b=t*H-(k-1)
                        v=max(v,t*(a-t)+(1-b)*V[i+k-1]+b*V[i+k])
                opt=V[i+1]+h*g
                V[i]=min(opt,(opt-h*lam*v)/(1-h*lam))
            return lam*(np.max(pay+V[:M+1])-V[0])-g
        l=0.;r=lam*a*a/4
        assert sweep(l)>0 and sweep(r)<0
        for _ in range(43):
            mid=(l+r)/2
            if sweep(mid)>0:l=mid
            else:r=mid
        sweep((l+r)/2)
        assert np.isfinite(V).all() and max(abs(V))<1.e6
        # At each workload node, the function on each admissible interval in t is
        # a concave quadratic with curvature -2. The maximum chord error is h^2/4.
        # Include all knots, the exact participation breakpoint and cap option.
        Mlo=np.zeros(N+1)
        for i in range(N+1):
            u=max(V[i],V[i+M]+cap[i])
            if k0[i]<M:
                u=max(u,np.max(pay[k0[i]:M]+V[i+k0[i]:i+M]))
            if y[i]<=C:
                t=y[i];k=min(M-1,int(H*t));s=t*H-k
                u=max(u,t*(a-t)+(1-s)*V[i+k]+s*V[i+k+1])
            Mlo[i]=u
        # M(w) maximizes revenue+V(w+t). Feasible durations shrink with workload and
        # cap revenue does not increase. Thus M(v)<=M(u)+max(0,sup V')*(v-u), v>=u.
        slopes=np.diff(V)*H;inc=h*max(0.,max(slopes))
        u=V[:N];v=V[1:N+1]
        low=-slopes[:N]+lam*np.maximum(0,Mlo[1:]-inc-np.maximum(u,v))
        up=-slopes[:N]+lam*np.maximum(0,Mlo[:-1]+inc+.25*h*h-np.minimum(u,v))
        # Above W all events give zero service, and at zero there is no drift.
        g0=lam*(Mlo[0]-V[0]);tail=-slopes[N:]
        lo=float(min(g0,min(low),min(tail)))-1.e-7
        hi=float(max(g0+lam*h*h/4,max(up),max(tail)))+1.e-7
        assert 0<lo<=hi
        return lo,hi,V
    records=[]
    for H in [512,1024,2048,4096]:
        try:lo,hi,V=run(H)
        except TimeoutError:
            if records:break
            raise
        np.save('bias509_%d.npy'%H,V)
        records.append(dict(grid_per_minute=H,low=lo,high=hi))
        if lo>=hi:break
    lo=max(t['low']for t in records);hi=min(t['high']for t in records)
    store('hjb.json',dict(records=records,utility='a t - t^2/2',waiting='w * waiting_cost_quarter_units / 4',
        policy='At the observed workload maximize payment + V(w+t) among zero, interior duration >= sqrt(2 c w), and feasible cap. Scalar maximization by pricing p=a-t in the interior and p=min(a-C,(U(C)-cw)/C) at cap. For every linear segment of V use its clipped quadratic maximizer.',
        proof='Pointwise average-reward generator inequalities on [0,U(C)/c+C]. Continuous piecewise affine bounded V telescopes by Poisson compensation. Its knots above zero have zero drift occupation; zero and the post-admission tail were treated independently.'))
    return dict(lower_bound=lo,upper_bound=hi,method='Bounded piecewise-linear bias, continuous Poisson HJB residual enclosure; quadratic utility and linear wait')

