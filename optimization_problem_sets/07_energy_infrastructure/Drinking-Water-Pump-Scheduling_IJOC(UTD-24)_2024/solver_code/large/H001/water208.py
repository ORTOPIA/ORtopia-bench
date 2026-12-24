"""Flow-direction MILP-PW for cyclic distribution networks with multiple pumping stations."""
import numpy as np


def verify(d,a,sol):
    J,R,K,T=d['junctions'],d['reservoirs'],d['tanks'],d['periods'];N=J+R+K;E=len(a['pipes']);V=len(a['valves']);P=len(a['pumps']);rhs=[]
    h=sol['head'];f=sol['flow'];y=sol['direction'];v=sol['valve'];qT=sol['tank_flow'];links=np.vstack([a['pipes'],a['valves'],a['pumps']]);u,z=links.T
    if h.shape!=(N,T+1) or f.shape!=(len(u),T) or y.shape!=f.shape or v.shape!=(V,T) or qT.shape!=(K,T) or any(np.any((x!=0)&(x!=1)) for x in (y,v)):return dict(passed=False,objective=0.)
    def violation(x):rhs.append(float(np.max(x)))
    def equal(x):violation(np.abs(x))
    violation(a['low_head'][:,None]-h);violation(h-a['high_head'][:,None]);equal(h[J:J+R]-a['reservoir_heads']);equal(h[-K:,0]-a['initial_head']);violation(h[-K:,0]-h[-K:,-1]);violation(abs(qT)-85.)
    equal(a['area'][:,None]*np.diff(h[-K:],axis=1)+qT);net=np.zeros((N,T));np.add.at(net,u,f);np.add.at(net,z,-f);equal(net[:J]+a['demand']);violation(-net[J:J+R]);equal(net[-K:]-qT)
    cap=np.r_[a['pipe_max'],a['valve_max'],a['max_flow']];violation(f-cap[:,None]*y);violation(-f-cap[:,None]*(1-y));on=y[-P:];fq=f[-P:];violation(a['min_flow'][:,None]*on-fq);peak=np.r_[a['pipe_max'],a['valve_max']]
    dh=h[u,:-1]-h[z,:-1];violation(abs(f[E:E+V])-a['valve_max'][:,None]*v);equal(dh[E:E+V]*v)
    mass=np.zeros((N,T));np.add.at(mass,u,1-y);np.add.at(mass,z,y);violation(1-mass[:J]);out=np.zeros((N,T));np.add.at(out,u,y);violation(1-out[J:J+R]);
    steps=np.diff(on,axis=1);up=steps>0;down=steps<0;violation(up.sum(axis=1)-a['max_starts']);
    for dt,bit,status in [(d['tau_on'],up,on),(d['tau_off'],down,1-on)]:
        for j in range(min(T-1,dt)+1):
            if j<T-1:violation(bit[:,:T-1-j].astype(int)-status[:,1+j:])
    signed=2*y[:E]-1;loss=dh[:E]*signed;violation(-loss);q=abs(f[:E]);alpha=d['alpha'];pts=a['pipe_max'][:,None]*a['pipe_fractions'];r=(a['resistance']*a['length'])[:,None];first=r*pts**alpha;deriv=r*alpha*pts**(alpha-1)
    pp=a['min_flow'][:,None]+(a['max_flow']-a['min_flow'])[:,None]*a['pump_fractions'];pval=a['intercept'][:,None]-a['curve'][:,None]*pp**2;pgrad=-2*a['curve'][:,None]*pp;gain=-dh[-P:]*on
    def check(q,h,pts,values,grad,mask,convex):
        side=1 if convex else -1;pos=(q[:,:,None]>pts[:,None,:]).sum(axis=2)-1;pos=np.clip(pos,0,pts.shape[1]-2);i=np.arange(len(q))[:,None]
        xx=pts[i,pos];slope=(values[i,pos+1]-values[i,pos])/(pts[i,pos+1]-xx)
        secant=values[i,pos]*mask+slope*(q-xx*mask);violation(side*(h-secant));
        for k in range(pts.shape[1]):violation(side*((values[:,k,None]-grad[:,k,None]*pts[:,k,None])*mask+grad[:,k,None]*q-h))
    check(q,loss,pts,first,deriv,1,True);check(fq,gain,pp,pval,pgrad,on,False);violation(-gain)
    err=max(0.,*rhs);value=float((a['tariff']*fq+a['fixed_cost']*on).sum())
    return dict(passed=bool(np.all(np.isfinite(rhs)) and np.isfinite(value) and err<=2.e-5),objective=value,maximum_relaxation_violation=err,
                nonlinear_pipe_law_residual=float(np.max(abs(loss-r*q**alpha))),nonlinear_pump_law_residual=float(np.max(abs((a['intercept'][:,None]-a['curve'][:,None]*fq**2)*on-gain))),
                pipe_directions_reversed_between_periods=int(((f[:E].min(axis=1)<-1e-4)&(f[:E].max(axis=1)>1e-4)).sum()),
                pump_starts=int(up.sum()),open_valve_periods=int(v.sum()),net_storage_gained=float(a['area']@(h[-K:,-1]-h[-K:,0])))
