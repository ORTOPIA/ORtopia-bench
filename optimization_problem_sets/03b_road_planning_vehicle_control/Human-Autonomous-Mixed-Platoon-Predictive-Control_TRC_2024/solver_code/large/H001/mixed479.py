"""Original single-human GP platoon horizon with constrained spacing and fitted training data."""
from pathlib import Path
import json
import numpy as np

PARENT='868961bc6fc3610f1dc523010146720afa8ba6aae92fdcc805d9fdfe42972916'
TRAINING_HASH='d19ee372e9c2e35a7499d3d0ca0a8480e35d907ea0c5f2cd3f58c0306514ba98'
GP=dict(c=[-2.0,1.5625,-.65625,.140625],b=[.09375,-.359375,.4140625,-.1015625],
        L=[[4,.5],[.5,2]],signal=1/64,noise=1/32,
        training=[[9.34375,9.4375],[9.59375,12.25],[9.84375,11.5],[9.9375,9.125],[10.34375,8.875],
                  [10.40625,11.4375],[10.75,8.8125],[11.09375,9.125]],
        residual=[-.0625,-.03125,0.,-.03125,0.,.09375,.0625,-.125])
UNIT=64
BASE=660  # 10.3125 m/s in 1/64 m/s.


def gp_predictor(d):
    g=d['gp'];p=np.array(g['training']);metric=np.linalg.inv(np.array(g['L']))
    def kernel(x):
        shift=np.asarray(x)[:,None,:]-p[None,:,:];return g['signal']*np.exp(-.5*np.einsum('nsi,ij,nsj->ns',shift,metric,shift))
    A=kernel(p)+g['noise']*np.eye(len(p))
    beta=np.linalg.solve(A,np.array(g['residual']));inv=np.linalg.inv(A)
    def posterior(points):
        k=kernel(points)
        return k@beta,g['signal']-np.einsum('ti,ij,tj->t',k,inv,k)
    return posterior

def risk(d,tail_speed):
    from scipy.special import ndtri
    v=np.r_[np.asarray(d['av_history'])/UNIT,tail_speed]
    h=np.empty(len(v));h[:4]=np.array(d['hv_history'])/UNIT
    c=np.array(d['gp']['c']);b=np.array(d['gp']['b'])
    for t in range(4,len(v)):h[t]=b@v[t-4:t][::-1]-c@h[t-4:t][::-1]
    mean,var=gp_predictor(d)(np.c_[h[3:-2],v[3:-2]])
    nominal=np.r_[0.,np.cumsum((h[4:-1]-tail_speed[:-1])/4)]
    full=nominal+np.r_[0.,np.cumsum(mean/4)+ndtri(float(d['quantile_probability']))*np.sqrt(np.cumsum(var/16))]
    return nominal,full

def unconstrained(d,a):
    from scipy.linalg import eigh_tridiagonal,solveh_banded
    n=d['horizon'];m=d['platoon_size'];R,Q,B=d['weights'];initial=a['initial']/UNIT;ref=a['reference']/UNIT
    # Exact temporal diagonalization of the strictly convex quadratic objective.
    diag=np.full(n,2.);diag[-1]=1;vals,U=eigh_tridiagonal(diag,-np.ones(n-1))
    rhs=np.outer(U[0]*(16*R),initial);rhs[:,0]+=Q*(U.T@ref)
    bd=np.full(m,2.*B);bd[0]=B+Q;bd[-1]=B
    band=np.zeros((2,m));band[0,1:]=-B
    for t in range(n):
        band[1]=bd+vals[t]*(16*R)
        rhs[t]=solveh_banded(band,rhs[t],lower=False,check_finite=False)
    return np.vstack((initial,U@rhs))

def stable_witness(d,a):
    n=d['horizon'];v=np.empty((n+1,d['platoon_size']),'i2')
    v[0]=a['initial']
    for t in range(n):v[t+1]=v[t]+np.clip(BASE-v[t],-80,80)
    return v

def diagnostic(d,a):
    v=unconstrained(d,a);safe=stable_witness(d,a)/UNIT
    nominal,r=risk(d,v[:,-1]);_,s=risk(d,safe[:,-1]);extra=d['human_extra_ticks']/(4*UNIT)
    p=np.r_[a['position'][None,:]/(4*UNIT),a['position'][None,:]/(4*UNIT)+np.cumsum(v[:-1]/4,axis=0)]
    p2=np.r_[a['position'][None,:]/(4*UNIT),a['position'][None,:]/(4*UNIT)+np.cumsum(safe[:-1]/4,axis=0)]
    return dict(free_nominal_human_gap_required=float(nominal.max()),free_full_human_gap_required=float(r.max()),
                free_human_gap_violated_nodes=int((r>extra).sum()),free_human_excess=float(r.max()-extra),
                free_av_gap_violations=int((p[:,:-1]-p[:,1:]<20-1e-9).sum()),
                safe_human_extra_required=float(s.max()),safe_av_gap_margin=float((p2[:,:-1]-p2[:,1:]-20).min()),
                independent_accelerations=d['horizon']*d['platoon_size'],control_dependent_adjacency_rows=(d['horizon']-1)*(d['platoon_size']-1))

