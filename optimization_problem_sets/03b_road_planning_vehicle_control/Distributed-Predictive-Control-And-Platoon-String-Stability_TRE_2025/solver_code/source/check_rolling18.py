"""Replay physical and nominal trajectories, all source rows and a certified gap at every step."""
from fractions import Fraction as F
import json
import math
from pathlib import Path
import time

import clarabel
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
def q(x):return F(str(x))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def upperroot(a):
    k=10**14;n=math.isqrt(a.numerator*k*k//a.denominator)
    return F(n if n*n*a.denominator==a.numerator*k*k else n+1,k)
def near(a,b,tol=3e-6):
    x,y=float(q(a)),float(q(b))
    if abs(x-y)>tol*(1+abs(y)):raise ValueError('Replay differs')
def vector_match(a,b):
    assert len(a)==len(b)
    for x,y in zip(a,b):
        if isinstance(x,list):vector_match(x,y)
        else:near(x,y)

def verify_window(d,record,leaders,remaining,polish_if_needed=False):
    H=d['H'];dt,h,k,l=map(q,(d['dt'],d['h'],d['ki'],d['l']))
    const=lambda x:np.array([q(x)]+[F(0)]*H,dtype=object)
    U=[const(0) for j in range(H)]
    for j in range(H):U[j][1+j]=F(1)
    low=[q(a[0]) for a in d['actual_state_bounds']]
    high=[q(a[1]) for a in d['actual_state_bounds']]
    generators=d['tube']['generators'];widths=list(map(q,d['tube']['half_widths']))
    def support(row):
        return sum(w*abs(dot(row,g)) for w,g in zip(widths,generators))
    for j,r in enumerate(([1,0],[0,1])):low[j]+=support(r);high[j]-=support(r)
    ulo=q(d['actual_input'][0])+support(d['K']);uhi=q(d['actual_input'][1])-support(d['K'])
    C=[];xb=[const(x) for x in record['nominal_state']];history=list(map(q,record['prior_spacing_history']))
    total=const(sum(history));obj=[]
    weights=[[q(y) for y in x] for x in d['norm_factor']]
    assert all(sum(weights[a][b]*weights[a][c] for a in (0,1))==q(d['F'][b][c]) for b in (0,1) for c in (0,1))
    for j in range(H+1):
        C.extend([sign*(xb[i]-const(bound)) for i in range(2) for sign,bound in ((1,high[i]),(-1,low[i]))])
        e=xb[0]-const(leaders[j][0])+h*xb[1]+const(l);total=total+e
        sliding=e+k*dt*total
        if j==H:break
        deviation=[a-const(v) for a,v in zip(xb,record['own_message'][j])]
        obj.extend([[upperroot(q(d['Q']))*sliding],[upperroot(q(d['R']))*U[j]],
                    [w[0]*deviation[0]+w[1]*deviation[1] for w in weights]])
        xb=[xb[0]+dt*xb[1],xb[1]+dt*U[j]]
    terminal=sliding;sol=record['local_solution'];assert sol['native_status'] in (2,13) and sol['incumbents']>=1
    def val(a,u):return a[0]+dot(a[1:],u)
    def repair(u):
        u=list(map(q,u));u[-1]-=val(terminal,u)/terminal[-1];return u
    u=repair(sol['u'])
    rows=C+[p-const(uhi) for p in U]+[const(ulo)-p for p in U]
    if max(val(a,u) for a in rows)>0:
        lp=linprog(np.r_[np.zeros(H),-1.0],A_ub=np.array([list(a[1:])+[1.] for a in rows],float),
            b_ub=np.array([-a[0] for a in rows],float),A_eq=np.array([list(terminal[1:])+[0]],float),
            b_eq=[float(-terminal[0])],bounds=[(None,None)]*(H+1),method='highs')
        assert lp.success
        center=repair(lp.x[:H])
        assert max(val(a,center) for a in rows)<0
        mix=max(val(a,u)/(val(a,u)-val(a,center)) for a in rows if val(a,u)>0)
        u=[(1-mix)*a+mix*b for a,b in zip(u,center)]
    assert val(terminal,u)==0 and all(val(a,u)<=0 for a in rows)
    upper=sum(upperroot(sum(val(a,u)**2 for a in group)) for group in obj)
    size=H+len(obj);ar=[];br=[];cones=[]
    def append(row,epi=None,epicoef=0):
        v=np.zeros(size);v[:H]=list(row[1:]);br.append(float(-row[0]))
        if epi is not None:v[H+epi]=epicoef
        ar.append(v)
    append(terminal);cones.append(clarabel.ZeroConeT(1))
    for row in rows:append(row)
    cones.append(clarabel.NonnegativeConeT(len(rows)))
    offsets=[]
    for j,group in enumerate(obj):
        offsets.append(len(br));append(const(0),j,-1)
        for a in group:append(-a)
        cones.append(clarabel.SecondOrderConeT(len(group)+1))
    settings=clarabel.DefaultSettings();settings.verbose=False;settings.max_threads=1
    settings.tol_gap_abs=settings.tol_gap_rel=settings.tol_feas=1e-10
    settings.time_limit=remaining
    result=clarabel.DefaultSolver(sparse.csc_matrix((size,size)),np.r_[np.zeros(H),np.ones(len(obj))],
        sparse.csc_matrix(ar),np.array(br),cones,settings).solve()
    assert str(result.status) in ('Solved','AlmostSolved')
    z=result.z
    lag=q(z[0])*terminal
    for j,a in enumerate(C):lag=lag+max(F(0),q(z[1+j]))*a
    for group,offset in zip(obj,offsets):
        mult=[-q(z[offset+i+1]) for i in range(len(group))]
        norm=max(F(1),upperroot(dot(mult,mult)))
        for m,a in zip(mult,group):lag=lag+(m/norm)*a
    lower=lag[0]+sum(min(a*ulo,a*uhi) for a in lag[1:])
    if not 0<=upper-lower<=F(1,100000)*(1+abs(upper)):
        if polish_if_needed:
            return [float(x) for x in repair(result.x[:H])]
        raise ValueError(f"Step {record['step']} status {sol['native_status']}, primal {float(upper):.12g}, dual {float(lower):.12g}, gap {float((upper-lower)/(1+abs(upper))):.10g}")
    if polish_if_needed:return None
    near(sol['objective_value'],upper,1e-5)
    return {'feasible_upper':str(upper),'universal_lower':str(lower),'relative_gap':float((upper-lower)/(1+abs(upper)))}

def verify_case(d,s,seconds):
    t0=time.monotonic();assert s['instance_id']==d['metadata']['instance_id']
    H=d['H'];drive=d['finite_test_drive'];leaders=[[q(v) for v in x] for x in drive['leader_assumed_state']]
    history=[];nom=list(map(q,d['nominal_state']));actual=list(map(q,d['actual_state']));own=d['own_assumed_state']
    dt,h,l,k=map(q,(d['dt'],d['h'],d['l'],d['ki']))
    w=list(map(q,d['tube']['half_widths']))
    # Enumerate all extreme current errors and both extreme nominal accelerations.
    # The held linear plant and linear feedback then give an invariant box by convexity.
    assert d['tube']['generators']==[[1,-1],[1,-2]] and d['K']==[-2,-3]
    Ksupport=w[0]+4*w[1];umin=q(d['actual_input'][0])+Ksupport;umax=q(d['actual_input'][1])-Ksupport
    def tube_error(a,b):
        dp,dv=[q(x)-q(y) for x,y in zip(a,b)]
        assert abs(2*dp+dv)<=w[0]+F(1,10**7) and abs(dp+dv)<=w[1]+F(1,10**7)
    for aa in (-w[0],w[0]):
        for bb in (-w[1],w[1]):
            ep,ev=aa+bb,-aa-2*bb
            feedback=-2*ep-3*ev
            for u in (umin,umax):
                dp=ep+dt*ev+dt*dt*(u+feedback)/2;dv=ev+dt*feedback
                assert abs(2*dp+dv)<=w[0] and abs(dp+dv)<=w[1]
    assert s['steps']==H==len(s['results']) and len(leaders)==2*H+1
    proofs=[]
    for t,row in enumerate(s['results']):
        assert row['step']==t; vector_match(history,row['prior_spacing_history']);vector_match(own,row['own_message'])
        vector_match(nom,row['nominal_state']);vector_match(actual,row['actual_state'])
        tube_error(actual,nom)
        rem=seconds-time.monotonic()+t0
        if rem<=0:raise RuntimeError('Independent budget exhausted')
        proofs.append(verify_window(d,row,leaders[t:t+H+1],rem))
        # Restart from recorded states after independently matching them. This keeps
        # binary64 roundoff from compounding into a different rational plant.
        nom=list(map(q,row['nominal_state']));actual=list(map(q,row['actual_state']))
        sol=row['local_solution'];u=list(map(q,sol['u']));lead=leaders[t+H]
        last=list(map(q,own[-1]));virt=(lead[1]-last[1]-k*(last[0]-lead[0]+l+h*last[1]))/h
        near(virt,row['terminal_virtual_input']);vector_match(u[1:]+[virt],row['shifted_inputs'])
        want=[nom];err=[];sl=[]
        for j in range(H+1):
            st=want[j];e=st[0]-leaders[t+j][0]+l+h*st[1];err.append(e);sl.append(e+dt*k*(sum(history)+sum(err)))
            if j<H:want.append([st[0]+dt*st[1],st[1]+dt*u[j]])
        vector_match(want,sol['state']);vector_match(sl,row['own_sliding']);vector_match(sl[1:]+[0],row['shifted_sliding'])
        vector_match([-v for v in sl],sol['coupled'])
        ac=u[0]+dot(d['K'],[a-b for a,b in zip(actual,nom)]);near(ac,row['actual_control'])
        assert q(d['actual_input'][0])-F(1,10**6)<=ac<=q(d['actual_input'][1])+F(1,10**6)
        for v,(lo,hi) in zip(actual,d['actual_state_bounds']):assert q(lo)-F(1,10**6)<=v<=q(hi)+F(1,10**6)
        history.append(err[0]);actual=[actual[0]+dt*actual[1]+dt*dt*ac/2,actual[1]+dt*ac];nom=want[1]
        own=want[1:]+[[last[0]+dt*last[1],last[1]+dt*virt]]
    vector_match(own,s['terminal_own_message']);vector_match(actual,s['actual_final']);vector_match(nom,s['nominal_final'])
    tube_error(actual,nom)
    for value,(lo,hi) in zip(actual,d['actual_state_bounds']):
        assert q(lo)-F(1,10**6)<=value<=q(hi)+F(1,10**6)
    return dict(instance_id=s['instance_id'],passed=True,checked_samples=H,certificates=proofs,
        maximum_certified_relative_gap=max(p['relative_gap'] for p in proofs),scope='Finite held-control drive with constant-speed leader; all local horizon objectives bounded.')
