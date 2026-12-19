"""Certify lower and upper rational bounds on the reconstructed joint driving SDP."""
import argparse
import hashlib
import json
import os
import time
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

import clarabel
import numpy as np
import sympy as sy
from scipy.sparse import csc_matrix




def q(x):
    return F(str(x))


def fraction_matrix(x):
    return sy.Matrix(x).applyfunc(lambda z: sy.Rational(str(z)))


def fl(x):
    return np.asarray(x, dtype=float)


def upper_sqrt(x, scale=10**18):
    assert x >= 0
    value=F(x)
    a=isqrt((value.numerator * scale**2)//value.denominator)
    if a*a*value.denominator < value.numerator*scale**2:
        a+=1
    return F(a,scale)


def stats(x):
    rows=fraction_matrix(x["rows"])
    w=fraction_matrix(x["weights"])
    mass=sum(w)
    mu=rows.T*w/mass
    cov=rows.T*sy.diag(*w)*rows/mass-mu*mu.T
    return mu,cov


def describe(case):
    n=len(case["stages"])
    assert n==case["PH"]+1
    mu,S=stats(case["static_joint"])
    rho=(mu.T*S.inv()*mu)[0]
    g3,g4=map(q,(case["gamma3"],case["gamma4"]))
    A=g4*S-mu*mu.T
    H1=g4*S-3*mu*mu.T/4
    H2=4*g3*S
    e=4*g3+3*rho-g4
    only_first=e>=0 and e**2>=36*g3*rho
    assert all(H1[:i,:i].det()>0 and H2[:i,:i].det()>0 for i in range(1,5))
    dt,tau,jam,lo,hi,cap=map(q,(case[k] for k in ("delta_t","tau_min","s_jam","u_min","u_max","v_limit")))
    C=fraction_matrix([[1,tau],[0,1],[1,0],[0,1]])
    x0=fraction_matrix(case["x_obs"])
    drows=[]
    constants=[]
    limits=[]
    redrange=list(map(q,case["red_interval"]))
    for j,step in enumerate(case["stages"]):
        offset=sy.Matrix([x0[0]+j*dt*x0[1],x0[1]])
        B=sy.zeros(2,n)
        for i in range(j):
            B[0,i]=dt**2*(j-i-F(1,2))
            B[1,i]=dt
        drows.append(-2*C*B)
        constants.append(mu-2*C*offset)
        base,wide=stats(step["raw_ipv"])
        base2,tight=stats(step["headway_ipv"])
        assert base==base2
        safety=[(sy.Matrix([[0,1]]),cap,"speed"),
                (sy.Matrix([[1,tau]]),base[0]-jam-upper_sqrt(q(case["gamma2"])*tight[0,0]/(1-q(case["gamma2"]))),"headway")]
        if redrange[0]<=step["t"]<=redrange[1]:
            safety.append((sy.Matrix([[1,0]]),base[0]-jam-upper_sqrt(q(case["gamma1"])*wide[0,0]/(1-q(case["gamma1"]))),"red"))
        # The frozen input family has rational square roots exactly. No tightening
        # of an irrational safety radius is permitted in the global lower-bound proof.
        for gamma,var in ((q(case["gamma2"]),tight[0,0]),(q(case["gamma1"]),wide[0,0])):
            squared=gamma*var/(1-gamma)
            assert upper_sqrt(squared)**2==squared
        for row,bound,name in safety:
            limits.append((row*B, bound-(row*offset)[0],name+str(j)))
    return n,mu,A,(H1,H2),only_first,lo,hi,drows,constants,limits


def solve(case):
    n,mu,A,H,only_first,lo,hi,D,d0,limits=describe(case)
    centers=(mu/2,2*mu)
    factors=[np.linalg.cholesky(fl(h)).T for h in H]
    extra=0 if only_first else 1
    dim=n+n*(1+5*extra)
    c=np.zeros(dim)
    rows=[]
    rhs=[]
    for a,h,_ in limits:
        row=np.zeros(dim)
        row[:n]=fl(a).ravel()
        rows.append(row);rhs.append(float(h))
    for i in range(n):
        for sign,bnd in ((1,hi),(-1,-lo)):
            row=np.zeros(dim);row[i]=sign
            rows.append(row);rhs.append(float(bnd))
    num_linear=len(rows)
    cones=[clarabel.NonnegativeConeT(num_linear)]
    for j in range(n):
        k=n+j*(1+5*extra)
        dprime=np.zeros((4,dim))
        dprime[:,:n]=fl(D[j])
        c[:n]+=fl(centers[extra].T*D[j]).ravel()
        parts=[]
        if only_first:
            parts.append((0,k,dprime,fl(d0[j]).ravel()))
        else:
            s=k+2
            c[s:s+4]+=fl(centers[0]-centers[1]).ravel()
            split=np.zeros((4,dim));split[:,s:s+4]=np.eye(4)
            parts=[(0,k,split,np.zeros(4)),(1,k+1,dprime-split,fl(d0[j]).ravel())]
        for h,ep,bmat,bvec in parts:
            row=np.zeros(dim);row[ep]=-1
            c[ep]=1
            rows.append(row);rhs.append(0)
            rows.extend(-factors[h]@bmat);rhs.extend(factors[h]@bvec)
            cones.append(clarabel.SecondOrderConeT(5))
    settings=clarabel.DefaultSettings()
    settings.verbose=False;settings.max_iter=400
    settings.tol_gap_abs=1e-10;settings.tol_gap_rel=1e-10;settings.tol_feas=1e-10
    ans=clarabel.DefaultSolver(csc_matrix((dim,dim)),c,csc_matrix(rows),np.asarray(rhs),cones,settings).solve()
    assert str(ans.status) in ("Solved","AlmostSolved"),str(ans.status)
    def rational_vec(v):
        return sy.Matrix([sy.Rational(str(float(t))) for t in v])
    orig=rational_vec(ans.x[:n])
    minimum=sy.ones(n,1)*lo
    # All safety rows have nonnegative control coefficients, so contraction from
    # componentwise minimum preserves the box and repairs floating feasibility.
    u=sy.Matrix([min(hi,max(lo,t)) for t in orig])
    for a,h,_ in limits:
        assert all(t>=0 for t in a)
        room=h-(a*minimum)[0]
        assert room>=0
        if room==0:
            for i in range(n):
                if a[i]>0:u[i]=lo
    alpha=sy.Integer(1)
    for a,h,_ in limits:
        inc=(a*(u-minimum))[0]
        if inc>0:alpha=min(alpha,(h-(a*minimum)[0])/inc)
    u=minimum+alpha*(u-minimum)
    assert all(lo<=v<=hi for v in u) and all((a*u)[0]<=h for a,h,_ in limits)
    multipliers=[max(sy.Integer(0),v) for v in rational_vec(ans.z[:len(limits)])]
    masks=[h.inv() for h in H]
    upper=sy.Integer(0);lower=sy.Integer(0);slope=sy.zeros(1,n)
    witnesses=[]
    for j in range(n):
        k=n+j*(1+5*extra)
        d=d0[j]+D[j]*u
        pieces=[d]
        if not only_first:
            first=rational_vec(ans.x[k+2:k+6])
            pieces=[first,d-first]
        upper+=sy.trace(A)
        for i,z in enumerate(pieces):
            upper+=(centers[i].T*z)[0]+upper_sqrt((z.T*H[i]*z)[0])
        off=num_linear+5*(1+extra)*j
        y=centers[0]-rational_vec(factors[0].T@np.asarray(ans.z[off+1:off+5]))
        center=mu/2
        tested=False
        for eps in [F(0)]+[F(1,10**k) for k in range(14,-1,-1)]:
            candidate=(1-eps)*y+eps*center
            if all(((candidate-centers[i]).T*masks[i]*(candidate-centers[i]))[0]<=1 for i in range(2)):
                y=candidate;tested=True;break
        assert tested
        lower+=sy.trace(A)+(y.T*d0[j])[0]
        slope+=y.T*D[j]
        witnesses.append(dict(y=list(map(str,y)),split=list(map(str,pieces[0])) if not only_first else None))
    for (a,h,_),lm in zip(limits,multipliers):
        lower-=lm*h
        slope+=lm*a
    lower+=sum(min(v*lo,v*hi) for v in slope)
    assert upper>=lower
    return dict(implementation="Independent outer SOCP and exact rational feasibility/lower-upper checks",
                source_form="All n stages of the reconstructed (63), (65)–(78) SDP; b=q/2+C x, H=I4",
                paper_case=case["instance_id"],stages=n,solver_status=str(ans.status),
                lower=str(lower),upper=str(upper),gap=str(upper-lower),gap_decimal=float(upper-lower),
                lower_decimal=float(lower),upper_decimal=float(upper),single_ellipsoid=bool(only_first),
                controls=list(map(str,u)),stage_certificates=witnesses,driving_multipliers=list(map(str,multipliers)),
                scope="Rigorous enclosure for the reconstructed SDP. A positive enclosure width is not an exact optimum certificate.")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
