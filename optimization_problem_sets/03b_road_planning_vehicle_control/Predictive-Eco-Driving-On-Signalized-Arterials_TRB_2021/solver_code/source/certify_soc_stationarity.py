"""Isolate an exact joint KKT point and certify original SDP primal/dual attainment."""
import argparse
import hashlib
import json
import time
from pathlib import Path

import mpmath as mp
import numpy as np
import sympy as sy

from solve_source_soc import describe, sha


def scalar(ctx,value):
    v=sy.Rational(value)
    return ctx.mpf(str(v.p))/ctx.mpf(str(v.q))


def matrix(ctx,v):
    return ctx.matrix([[scalar(ctx,v[i,j]) for j in range(v.cols)] for i in range(v.rows)])


def maximum_abs(v):
    return max(abs(v.a),abs(v.b))


def affine(ctx,stage,z):
    cent,D=stage
    return cent+D*z if z.rows else cent


def setup(ctx,sdata,mu,hmat):
    return [(matrix(ctx,a),matrix(ctx,g) if g.cols else ctx.matrix(4,0)) for a,g in sdata],matrix(ctx,mu),matrix(ctx,hmat)


def gradient(ctx,rows,mu,H,z,hessian):
    k=z.rows
    g=ctx.zeros(k,1);h=ctx.zeros(k,k)
    for row in rows:
        d=affine(ctx,row,z);D=row[1]
        w=H*d
        s=ctx.sqrt((d.T*w)[0])
        if k:
            y=mu/2+w/s
            g+=D.T*y
            if hessian:
                v=D.T*w
                h+=(D.T*H*D)/s-(v*v.T)/(s**3)
    return g,h


def digest_controls(v):
    return [str(x) for x in v]


def certify(path,out):
    mp.mp.dps=65
    mp.iv.dps=52
    source=json.loads(path.read_bytes())
    trace=json.loads(out.read_bytes())
    n,mu,A,H,one,lo,hi,Ds,origins,limits=describe(source)
    assert trace["input_sha256"]==sha(path)
    base=sy.zeros(n,1)
    approximate=list(map(sy.Rational,trace["controls"]))
    free=[];low=[];high=[]
    for i,v in enumerate(approximate[:-1]):
        if abs(float(v-lo))<1e-5:
            base[i]=lo;low.append(i)
        elif abs(float(v-hi))<1e-5:
            base[i]=hi;high.append(i)
        else:free.append(i)
    assert lo<=0<=hi and all(m[:, -1]==sy.zeros(4,1) for m in Ds)
    # Terminal successor participates in the kinematic equality; the last control
    # is objective-neutral and is explicitly chosen inside the original box.
    base[-1]=0
    stage=[(o+d*base,d[:,free] if free else sy.zeros(4,0)) for d,o in zip(Ds,origins)]
    real=mp.mp;iv=mp.iv
    num,rm,rh=setup(real,stage,mu,H[0])
    rows,im,ih=setup(iv,stage,mu,H[0])
    l=len(free)
    z=real.matrix([scalar(real,approximate[i]) for i in free]) if free else real.zeros(0,1)
    if l:
        for _ in range(12):
            g,h=gradient(real,num,rm,rh,z,True)
            correction=real.lu_solve(h,g)
            z-=correction
            if real.norm(correction,real.inf)<real.mpf("1e-51"):break
        assert real.norm(gradient(real,num,rm,rh,z,False)[0],real.inf)<real.mpf("1e-42")
    string_center=[real.nstr(t,56) for t in z]
    center=iv.matrix([iv.mpf(s) for s in string_center]) if l else iv.zeros(0,1)
    radius=iv.mpf("1e-22")
    cube=iv.matrix([iv.mpf(s)+iv.mpf([-1,1])*radius for s in string_center]) if l else iv.zeros(0,1)
    contraction=iv.mpf(0);eta=iv.mpf(0)
    if l:
        # Use fixed decimal entries as exact rationals for the preconditioner.
        inverse=gradient(real,num,rm,rh,z,True)[1]**(-1)
        R=iv.matrix([[iv.mpf(real.nstr(inverse[i,j],36)) for j in range(l)] for i in range(l)])
        midg,_=gradient(iv,rows,im,ih,center,False)
        _,hbox=gradient(iv,rows,im,ih,cube,True)
        K=iv.eye(l)-R*hbox
        eta=max(maximum_abs(v) for v in R*midg)
        contraction=max(sum(maximum_abs(K[i,j]) for j in range(l)) for i in range(l))
        assert eta+radius*contraction < radius,("Krawczyk",str(eta),str(contraction))
    all_u=matrix(iv,base)
    for i,t in zip(free,cube):
        assert t>scalar(iv,lo) and t<scalar(iv,hi)
        all_u[i]=t
    slacks=[]
    for row,bound,name in limits:
        s=scalar(iv,bound)-(matrix(iv,row)*all_u)[0]
        assert s>=0,(name,str(s))
        slacks.append((name,s))
    invH2=matrix(iv,H[1].inv())
    obj=iv.mpf(0)
    globgrad=iv.zeros(n,1)
    minimum_d=None
    for j,(row,full) in enumerate(zip(rows,Ds)):
        d=affine(iv,row,cube)
        w=ih*d
        s=iv.sqrt((d.T*w)[0])
        assert s>0
        y=im/2+w/s
        v=y-2*im
        margin=1-(v.T*invH2*v)[0]
        assert margin>=0,(j,"second ellipsoid",str(margin))
        minimum_d=margin if minimum_d is None or margin.a<minimum_d.a else minimum_d
        globgrad+=matrix(iv,full).T*y
        obj+=scalar(iv,sy.trace(A))+(im.T*d)[0]/2+s
    for i in low:assert globgrad[i]>=0,(i,"lower KKT",str(globgrad[i]))
    for i in high:assert globgrad[i]<=0,(i,"upper KKT",str(globgrad[i]))
    assert globgrad[-1]==0
    for i in free:assert 0 in globgrad[i]
    return dict(input_sha256=sha(path),case=source["instance_id"],stages=n,
                model="Reconstructed all-stage (63),(65)–(78), b=q/2+Cx, initial x set by observation",
                global_optimum_proved=True,free_control_indices_zero_based=free,
                lower_bound_control_indices_zero_based=low,upper_bound_control_indices_zero_based=high,
                terminal_control=0,root_center_decimal_rationals=string_center,root_box_radius="1e-22" if l else "0",
                rigorous_local_contraction_bound=str(contraction),rigorous_center_newton_bound=str(eta),
                minimum_secondary_ellipsoid_margin=str(minimum_d),objective_interval=str(obj),
                exact_definition="At the reported terminal control and fixed active bound controls, the remaining controls are the unique root in the indicated box of sum_j D_j^T*(mu/2+H1*d_j/sqrt(d_j^T H1 d_j))=0 (columns restricted to free controls). For zero free coordinates the selected control is rational. The objective is sum_j tr(A)+mu^T d_j/2+sqrt(d_j^T H1 d_j).",
                attained_primal="Every stage: y=mu/2+H1*d/s, s=sqrt(d^T H1 d), Q=I+d*d^T/(2s), q=-Q*mu, r=(y^T d)^2/(2s), P=p=s_d=X=U=0; propagate original driving states including terminal successor. The PSD block is [d;-y^T d][d;-y^T d]^T/(2s).",
                lower_proof="The stage y lies in both ellipsoids and pairs to zero with the explicit PSD block. The sum of supporting lower planes is stationary on free controls, nondecreasing at lower bounds and nonincreasing at upper bounds. Driving inequalities hold; taking their multipliers zero proves globality even with all of them present.",
                root_validation="Interval arithmetic with outward rounding at 52 decimal digits. The fixed nonsingular preconditioner has ||I−R Hessian(X)||∞<1 and ||R g(center)||∞+radius*contraction<radius; the contraction theorem certifies an existing unique gradient zero. All inequalities and bound normal signs are rechecked over the entire root interval.")
