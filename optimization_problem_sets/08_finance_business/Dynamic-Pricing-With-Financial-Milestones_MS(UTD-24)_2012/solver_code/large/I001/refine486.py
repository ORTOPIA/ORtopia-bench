"""Sales-count HJB supersolution over continuous-time posted prices.
Retain every sales milestone exactly. Revenue shortfalls are nonpositive
in profit, so dropping them is a relaxation for every posted-price policy.
A Hermite proposal is enclosed using convexity of the Bellman Hamiltonian.
"""
import numpy as np
from scipy.integrate import solve_ivp
from solve import store

def refine(d,tier,fn,end):
    L,C,P=d['Lambda'],d['C'],d['p_bar']
    assert d['F']=={'family':'uniform'} and L>0 and P>0
    assert np.all(np.asarray(d['beta_2'])>=0)
    times=sorted({0,*d['sales_target_times'],*d['revenue_target_times'],d['T']})
    assert len(d['xi'])==len(times)==1+len(d['beta_1'])
    # Backwards ODE: H_i = sup_p L(1-p/P)(p+V_{i+1}-V_i),
    # a convex function of V even when the price optimizer is at a cap.
    def H(V):
        g=V[...,1:]-V[...,:-1]
        p=np.clip((P-g)*.5,0,P)
        y=np.zeros_like(V)
        y[...,:-1]=L*(1-p/P)*(p+g)
        return y
    v=np.zeros(C+1)
    error=0.
    details=[]
    for j in range(len(times)-2,-1,-1):
        v-=d['beta_1'][j]*np.maximum(0,d['xi'][j+1]-np.arange(C+1))
        dt=times[j+1]-times[j]
        K=max(16,int(np.ceil(128*dt)))
        t=np.linspace(0,dt,K+1)
        sol=solve_ivp(lambda t,u:H(u),[0,dt],v,t_eval=t,method='DOP853',rtol=3e-11,atol=1e-11)
        assert sol.success and np.max(abs(sol.y[:,0]-v))<1e-10
        w=sol.y.T
        # Hermite on steps: V=sum B^3_k * a_k. Then H(V) <= sum B^3_k H(a_k).
        # Degree-elevate the derivative from 2 to 3 before comparing.
        slope=H(w)
        h=dt/K
        a=np.stack([w[:-1],w[:-1]+slope[:-1]*(h/3),w[1:]-slope[1:]*(h/3),w[1:]],axis=1)
        dy=(3/h)*np.diff(a,axis=1)
        left,mid,right=dy[:,0],dy[:,1],dy[:,2]
        deriv=np.stack([left,(left+2*mid)/3,(2*mid+right)/3,right],axis=1)
        residual=np.max(H(a)-deriv,axis=(1,2))
        err=h*float(np.sum(np.maximum(0.,residual)))
        # Add integrated residual to all states, which leaves H unchanged.
        # This is a supersolution between milestone jumps.
        error+=err
        details.append(dict(block=j,mesh=K,residual_integral=err))
        np.save('sales_hjb_%d.npy'%j,a,allow_pickle=False)
        v=w[-1].copy()
    assert np.isfinite(v).all()
    store('sales_hjb.json',dict(blocks=details,error=error,proposed_value=float(v[0]),
        method='convex Hamiltonian, degree-elevated Hermite derivative and integrated Bernstein upper envelope'))
    return dict(upper_bound=float(v[0])+error+1.e-5,
        method='continuous-time sales milestone HJB with integrated Bernstein supersolution error',
        scope='uniform willingness to pay, full continuous posted-price control; relax revenue penalties only')

