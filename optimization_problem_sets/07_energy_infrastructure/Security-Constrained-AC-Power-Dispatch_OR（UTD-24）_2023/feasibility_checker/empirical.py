"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0104-RTE6515-UC6063') != 'P0104-RTE6515-UC6063':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (FileNotFoundError) as exc:
        return {"passed": None, "category": "missing_artifact", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "AC primal constraints with the free reactive response and contingency offsets",
            "optimality_checked": False, "value": score}


import numpy as np
def evaluate(d,z):
    b=d["buses"];g=d['units'];e=d['branches'];N=len(b);G=len(g);E=len(e);K=len(d['outages']);S=K+1
    field=lambda data,n:np.array([t[n] for t in data])
    def sh(*args):return np.maximum.reduce(args)
    bus=field(g,'bus');o=field(e,'i');j=field(e,'j');r=field(e,'r');x=field(e,'x');charge=field(e,'bc')/2;tr=field(e,'trans');tau=field(e,'tap');phi=field(e,'phase')
    gg=r/(r*r+x*x);bb=-x/(r*r+x*x);vp=np.array(z['volt']);base_a=np.array(z['angle']);pg=np.array(z['pg0']);qg=np.array(z['qg0'])
    pl=field(b,'p');ql=field(b,'q');lo=field(g,'qmin');hi=field(g,'qmax');p_lo=field(g,'pmin');p_hi=field(g,'pmax');alpha=field(g,'alpha')
    group={k:np.flatnonzero(bus==k) for k in set(bus)}
    sum_at=lambda ind,values:np.bincount(ind,weights=values,minlength=N)
    qlo=sum_at(bus,lo);qhi=sum_at(bus,hi);static_p=sum_at(bus,pg)-pl;static_q=sum_at(bus,qg)-ql
    assert np.all(np.isfinite(vp)) and all(np.all(np.isfinite(v)) for v in [base_a,pg,qg,alpha]);assert np.all(vp>=field(b,'vmin')-1e-10) and np.all(vp<=field(b,'vmax')+1e-10) and abs(base_a[d['ref']])<=1e-12
    assert np.all(pg>=p_lo-1e-9) and np.all(pg<=p_hi+1e-9) and np.all(qg>=lo-1e-9) and np.all(qg<=hi+1e-9)
    assert abs(alpha.sum()-1)<1e-12 and np.max(abs(pg-np.clip(pg+alpha*d['delta_MW'],p_lo,p_hi)))<1e-9
    assert len(set(d['outages']))==K and len(z['post_angle_end_offsets'])==K
    mx={'independent_flow_mw_mvar':0.,'quadratic_MVA2':0.,'bus_balance_MW_Mvar':0.,'q_allocation_Mvar':0.}
    A=vp[o];B=vp[j];vprod=A*B/tau;av=A**2/tau**2;bv=B**2;no=np.where(tr,1,A);nd=np.where(tr,1,B)
    yy=1/(r+1j*x);tap=tau*np.exp(1j*phi);Yoo=(yy+1j*charge)/tau**2;Yod=-yy/np.conjugate(tap);Ydo=-yy/tap;Ydd=yy+1j*charge
    total=0.;num_br=0;sumsl=0.;posq=0;max_frac=0.
    for k in range(S):
       ang=base_a.copy();f=None
       if k:
           f=d['outages'][k-1];u,w=z['post_angle_end_offsets'][k-1];ang[o[f]]+=u;ang[j[f]]+=w
       assert np.max(np.abs(ang))<=math.pi+1e-10 and abs(ang[d['ref']])<1e-12
       dv=ang[o]-ang[j]-phi;c=np.cos(dv);si=np.sin(dv)
       po=100*(gg*av-vprod*(gg*c+bb*si));pd=100*(gg*bv-vprod*(gg*c-bb*si))
       qo=100*(-(bb+charge)*av+vprod*(bb*c-gg*si));qd=100*(-(bb+charge)*bv+vprod*(bb*c+gg*si))
       phasor=vp*np.exp(1j*ang);aa=100*phasor[o]*np.conjugate(Yoo*phasor[o]+Yod*phasor[j]);ab=100*phasor[j]*np.conjugate(Ydo*phasor[o]+Ydd*phasor[j])
       mx['independent_flow_mw_mvar']=max(mx['independent_flow_mw_mvar'],*(np.max(np.abs(h)) for h in [aa.real-po,aa.imag-qo,ab.real-pd,ab.imag-qd]))
       if k:po[f]=qo[f]=pd[f]=qd[f]=0.
       active=E-int(k>0);num_br+=active
       eqp=static_p-sum_at(o,po)-sum_at(j,pd);need=ql+sum_at(o,qo)+sum_at(j,qd)
       # The merit-order saturation can be vectorized independently using the cumulative capacity BEFORE each generator at its source bus.
       if k==0:
           b4=np.zeros(G)
           for ids in group.values():b4[ids]=np.r_[0,np.cumsum(hi[ids]-lo[ids])[:-1]]
       qk=qg if not k else lo+np.clip(need[bus]-qlo[bus]-b4,0,hi-lo)
       eqq=sum_at(bus,qk)-need
       if k:
           assert np.all(qk>=lo-1e-8) and np.all(qk<=hi+1e-8)
           err=np.maximum(qlo-need,0)+np.maximum(need-qhi,0)
           mx['q_allocation_Mvar']=max(mx['q_allocation_Mvar'],np.max(np.abs(np.abs(eqq)-err)))
           # Each in-service machine chooses the FREE branch: equal magnitudes and Q in range satisfy all nine Big-M rows of (2.1o).
       pm=np.maximum(-eqp,0);pp=np.maximum(eqp,0);qm=np.maximum(-eqq,0);qp=np.maximum(eqq,0)
       mx['bus_balance_MW_Mvar']=max(mx['bus_balance_MW_Mvar'],np.max(np.abs(eqp-pp+pm)),np.max(np.abs(eqq-qp+qm)))
       rates=field(e,'emergency' if k else 'normal') if k<=1 else rates
       srad=np.maximum(0,np.maximum(np.hypot(po,qo)-rates*no,np.hypot(pd,qd)-rates*nd))
       if k:srad[f]=0
       mx['quadratic_MVA2']=max(mx['quadratic_MVA2'],np.max(po**2+qo**2-(rates*no+srad)**2),np.max(pd**2+qd**2-(rates*nd+srad)**2))
       slack=sum((np.sum(v) for v in (srad,pm,pp,qm,qp)))
       if k:sumsl+=slack
       else:base_sl=slack
    assert mx['independent_flow_mw_mvar']<5e-6 and mx['quadratic_MVA2']<1e-5 and mx['bus_balance_MW_Mvar']<1e-7 and mx['q_allocation_Mvar']<5e-6
    obj=float(field(g,'cost')@pg+sum(u['intercept'] for u in g)+d['penalty_per_MW_Mvar_or_MVA']*(base_sl+sumsl/K))
    return obj
