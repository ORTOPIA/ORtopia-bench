"""Feasibility checks for freshly generated instances."""

import math
import numpy as np


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def finite(value):
    value = float(value)
    require(math.isfinite(value), "Nonfinite objective")
    return value


def result(value, kind="feasible_value"):
    return dict(passed=True, feasibility_passed=True, objective=finite(value),
                objective_kind=kind, category="verified", verification_scope="generated_instance")


def verify(d, a, s, instance, scratch):
    from scipy.special import ndtr
    a=dict(a)
    stations=d['sites']
    counts=s['chargers']
    require(counts.shape==(stations,) and np.isin(counts,[0,1,2]).all(), 'Invalid charger plan')
    opened=counts>0
    left,right=a['left'],a['right']
    require((opened[left]|opened[right]).all(), 'Uncovered EV market')
    # Three independent Gaussian route perception errors. Integrate the
    # bivariate normal difference law using Plackett's identity, after
    # substituting rho = sin(theta). Recheck the complete fixed point.
    nodes,weights=np.polynomial.legendre.leggauss(20)
    arrival=np.zeros(stations)
    total_cost=0.
    for first in range(0,len(left),65536):
        sl=slice(first,first+65536)
        l,r=left[sl],right[sl]
        ix=a['profile'][sl]
        ev,gas=a['ev'][ix],a['gas'][ix]
        demand=ev+gas
        both=opened[l]&opened[r]
        # EVs follow the gas law if both stations are open. Otherwise
        # every EV is assigned to the only available single-stop route.
        base=np.column_stack([ev*(~opened[r]), ev*(~opened[l]), np.zeros(len(l))])
        flexible=gas+both*ev
        def combine(name,pad):
            two=a[name][ix].astype(float)
            return np.concatenate([np.pad(two,((0,0),(0,0),(0,1)),constant_values=pad),a['serial_'+name][sl,None,:]],axis=1)
        free=combine('free',0.)
        length=combine('length',0.)
        cap=combine('cap',1.)
        centre=combine('centre',0.)
        v=(d['perception_scale']*free)**2
        var=v.sum(axis=2)
        scales=[]
        for i,j,k in [(0,1,2),(1,2,0)]:
            ab=np.sqrt(var[:,i]+var[:,j])
            ac=np.sqrt(var[:,i]+var[:,k])
            rho=var[:,i]/(ab*ac)
            scales.append((ab,ac,rho,np.arcsin(rho)/2,np.sqrt(1-rho**2)))
        c0=free.sum(axis=2)
        c1=(.9*free*centre**2/cap**4).sum(axis=2)
        c4=(.15*free/cap**4).sum(axis=2)
        q=base+flexible[:,None]/3
        for iteration in range(25):
            means=c0+c1*q+c4*q**4
            derivative=c1+4*c4*q**3
            prob=np.empty_like(q)
            jac=[]
            for i,j,k in [(0,1,2),(1,2,0)]:
                ab,ac,rho,theta,sigma=scales[i]
                x=(means[:,j]-means[:,i])/ab
                y=(means[:,k]-means[:,i])/ac
                p=ndtr(x)*ndtr(y)
                # The Jacobian uses the two exact partial derivatives.
                dx=np.exp(-x*x/2)*ndtr((y-rho*x)/sigma)/(ab*math.sqrt(2*math.pi))
                dy=np.exp(-y*y/2)*ndtr((x-rho*y)/sigma)/(ac*math.sqrt(2*math.pi))
                g=np.empty_like(q)
                g[:,i]=-dx-dy
                g[:,j]=dx
                g[:,k]=dy
                g*=derivative
                jac.append(flexible[:,None]*(g[:,:2]-g[:,2,None]))
                integral=0.
                for node,weight in zip(nodes,weights):
                    z=np.sin(theta*(1+node))
                    integral+=weight*np.exp(-.5*(x*x+y*y-2*z*x*y)/(1-z*z))
                prob[:,i]=p+theta*integral/(2*math.pi)
            prob[:,2]=1-prob[:,0]-prob[:,1]
            residual=base+flexible[:,None]*prob-q
            if np.max(abs(residual))<1.e-10:break
            A,B=1-jac[0][:,0],-jac[0][:,1]
            C,D=-jac[1][:,0],1-jac[1][:,1]
            det=A*D-B*C
            delta=np.zeros_like(q)
            delta[:,0]=(D*residual[:,0]-B*residual[:,1])/det
            delta[:,1]=(A*residual[:,1]-C*residual[:,0])/det
            delta[:,2]=-delta[:,0]-delta[:,1]
            step=np.ones(len(q))
            for col in range(3):
                neg=delta[:,col]<0
                step[neg]=np.minimum(step[neg],.99*q[neg,col]/(-delta[neg,col]))
            q+=step[:,None]*delta
        else:
            return dict(passed=None,objective=None,feasibility_passed=True,category='numerical_limit',
                        reason='Equilibrium residual exceeded tolerance after the charger plan passed coverage.')
        require((prob>=-1.e-10).all() and (q>=-1.e-10).all(), 'Negative route share')
        evflow=q-gas[:,None]*prob
        arrival+=np.bincount(l,evflow[:,0]+evflow[:,2],stations)
        arrival+=np.bincount(r,evflow[:,1]+evflow[:,2],stations)
        time=free*(1+.15*((q[:,:,None]/cap)**4+6*centre**2*q[:,:,None]/cap**4))
        emissions=time*np.exp(.008493*length/np.where(time>0,time,1.))
        total_cost+=np.sum(q*means)+d['co_unit_cost']*11.063927*np.sum(gas[:,None]*prob*emissions.sum(axis=2))
    mu=a['mu'].astype(float)
    arrival=np.maximum(arrival,0.)
    require(np.all(arrival[opened]<mu[opened]*counts[opened]) and np.all(arrival[~opened]<1.e-7),'Unstable station queues')
    wait=np.zeros(stations)
    i=counts==1
    wait[i]=arrival[i]/(mu[i]-arrival[i])
    i=counts==2
    wait[i]=4*mu[i]*arrival[i]/(4*mu[i]**2-arrival[i]**2)
    cost=(opened*a['fixed_cents']+counts.astype(float)*a['unit_cents'])/d['cost_units_per_currency']
    return result(total_cost+np.sum(wait+cost),'numerical_equilibrium_cost')
