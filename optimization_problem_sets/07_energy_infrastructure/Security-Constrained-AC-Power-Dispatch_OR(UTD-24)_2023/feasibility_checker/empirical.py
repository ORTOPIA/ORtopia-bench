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
    return {"passed": True, "category": "verified", "scope": "AC primal constraints, active projection and reactive disjunction in all states",
            "optimality_checked": False, "value": score}


import numpy as np
def evaluate(d,z):
    if z.get("encoding")=="network_response_v1":return _network104(d,z)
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

import math
import numpy as np
def _network104(data,z,build=False,strict=False):
    """Compact candidate decoder for (2.1). The differential is ONLY an
    encoding of a family of offsets. Every score uses exact nonlinear AC flows.
    The original explicit endpoint-pair decoder remains available."""
    import scipy.sparse as sp
    from scipy.sparse.linalg import splu
    fields=lambda rows,name:np.array([r[name]for r in rows])
    E,G,B=data['branches'],data['units'],data['buses']
    n,m,p=len(B),len(E),len(G);ref=data['ref'];K=data['outages']
    assert data['baseMVA']==100 and len(set(K))==len(K)and min(K)>=0 and max(K)<m
    assert z['encoding']=='network_response_v1'
    o,j=fields(E,'i'),fields(E,'j')
    def incidence(u):
        return sp.csr_matrix((np.ones(len(u)),(np.arange(len(u)),u)),shape=(len(u),n))
    O=incidence(o);D=incidence(j);bus=fields(G,'bus')
    sums=lambda ix,u:np.bincount(ix,weights=u,minlength=n)
    gsum=lambda u:sums(bus,u)
    tau=fields(E,'tap');phi=fields(E,'phase');tap=tau*np.exp(1j*phi)
    y=100/(fields(E,'r')+1j*fields(E,'x'));bc=50j*fields(E,'bc')
    Yoo=(y+bc)/tau**2;Yod=-y/np.conjugate(tap);Ydo=-y/tap;Ydd=y+bc
    Y0=sp.diags(Yoo)@O+sp.diags(Yod)@D;Y1=sp.diags(Ydo)@O+sp.diags(Ydd)@D
    Y=O.T@Y0+D.T@Y1
    a0,v0,P,Q=[np.array(z[k],dtype=float)for k in ('angle','volt','pg0','qg0')]
    assert a0.shape==v0.shape==(n,) and P.shape==Q.shape==(p,)
    lo,hi,ql,qh,alpha,price=[fields(G,k)for k in ('pmin','pmax','qmin','qmax','alpha','cost')]
    lower,upper,pl,qd=[fields(B,k)for k in ('vmin','vmax','p','q')]
    assert all(np.isfinite(u).all()for u in [a0,v0,P,Q,alpha]) and abs(sum(alpha)-1)<1e-12
    assert np.all((v0>=lower-1e-10)&(v0<=upper+1e-10)) and abs(a0[ref])<=1e-12
    assert np.all((P>=lo-1e-9)&(P<=hi+1e-9)&(Q>=ql-1e-9)&(Q<=qh+1e-9))
    vl=gsum(ql);vh=gsum(qh);PV=np.unique(bus);PQ=np.setdiff1d(np.arange(n),PV)
    notref=np.delete(np.arange(n),ref)
    origin=np.zeros(p)
    for k in PV:
        ids=np.flatnonzero(bus==k);origin[ids]=np.r_[0,np.cumsum(qh[ids]-ql[ids])[:-1]]
    V=v0*np.exp(1j*a0);s0=V[o]*np.conj(Y0@V);s1=V[j]*np.conj(Y1@V)
    diag=sp.diags(V*np.conj(Y@V));C=sp.diags(V)@(Y@sp.diags(V)).conj()
    jac_a=1j*(diag-C);jac_v=(diag+C)@sp.diags(1/v0)
    qderiv=jac_v.imag.diagonal()[PV]
    slope=gsum(alpha*np.where((P-lo>1e-5)&(hi-P>1e-5),1.,.5))
    jac=sp.bmat([[jac_a.real[:,notref],jac_v.real[:,PQ],sp.csc_matrix(-slope[:,None])],
                  [jac_a.imag[PQ,:][:,notref],jac_v.imag[PQ,:][:,PQ],sp.csc_matrix((len(PQ),1))]],format='csc')
    fac=splu(jac);index=np.full(n,-1);index[PQ]=n+np.arange(len(PQ))
    line=~fields(E,'trans').astype(bool)
    reg,emg=fields(E,'normal'),fields(E,'emergency')
    def flow(a,v,f,check):
        dv=a[o]-a[j]-phi
        U=v[o]/tau;W=v[j];T=U*W*(np.cos(dv)+1j*np.sin(dv))
        s=U**2*np.conjugate(y+bc)-T*np.conjugate(y);r=W**2*np.conjugate(y+bc)-np.conjugate(T*y)
        if check:
            V=v*np.exp(1j*a)
            so=V[o]*np.conj(Yoo*V[o]+Yod*V[j]);sd=V[j]*np.conj(Ydo*V[o]+Ydd*V[j])
            assert max(np.max(abs(s-so)),np.max(abs(r-sd)))<5e-6
        if f>=0:s[f]=r[f]=0
        need=qd+sums(o,s.imag)+sums(j,r.imag)
        return s,r,need
    def evaluate(f,a,v,s,t,need,delta,check):
        assert np.isfinite(delta) and abs(a[ref])<=1e-12 and np.max(abs(a))<=math.pi+1e-10
        assert np.all((v>=lower-1e-10)&(v<=upper+1e-10))
        if f<0:post=P;q=Q
        else:
            post=np.clip(P+alpha*delta,lo,hi)
            q=ql+np.clip(need[bus]-vl[bus]-origin,0,qh-ql)
            changed=v[bus]-v0[bus]
            q[changed<0]=qh[changed<0];q[changed>0]=ql[changed>0]
            if check:
                assert np.all(post>=lo-1e-9)and np.all(post<=hi+1e-9)
                assert np.all((q>=ql-1e-8)&(q<=qh+1e-8))
                # Use exclusive masks for the three (2.1o) branches.
                free=changed==0;high=changed<0;low=changed>0
                assert np.all(free.astype(int)+high+low==1)
                assert np.all(q[high]==qh[high])and np.all(q[low]==ql[low])
                assert np.max(abs(post-np.maximum(lo,np.minimum(hi,P+alpha*delta))))<=1e-9
        eqp=gsum(post)-pl-sums(o,s.real)-sums(j,t.real)
        eqq=gsum(q)-need
        radius=emg if f>=0 else reg
        l=radius*np.where(line,v[o],1.);r=radius*np.where(line,v[j],1.)
        slack=np.maximum(0,np.maximum(abs(s)-l,abs(t)-r))
        if check:
            for u in (eqp,eqq):
                assert np.max(np.abs(u-np.maximum(0,u)+np.maximum(0,-u)))<1e-7
            assert max(np.max(s.real**2+s.imag**2-(slack+l)**2),np.max(t.real**2+t.imag**2-(slack+r)**2))<1e-5
        return np.array([sumval.sum()for sumval in (abs(eqp),abs(eqq),slack)]+[np.sum(abs(post-P)),np.sum((post==hi)|(post==lo)),np.sum(v[bus]<v0[bus]),np.sum(v[bus]>v0[bus]),abs(eqp.sum())])
    empty=flow(a0,v0,-1,True)
    base=evaluate(-1,a0,v0,*empty,0,True);post=[];coef=[]
    def correction(v,need):
        v=v.copy()
        step=np.divide(np.clip(need[PV],vl[PV],vh[PV])-need[PV],qderiv,out=np.zeros(len(PV)),where=qderiv>1e-8)
        v[PV]=np.clip(v[PV]+step,lower[PV],upper[PV])
        return v
    def move(f):
        # Solve a full-grid sensitivity to lost branch injections. Estimate
        # a scalar outage amplification from removed endpoint derivatives.
        rhs=np.zeros(n+len(PQ));i,h=o[f],j[f];r=s0[f];s=s1[f]
        rhs[i]+=r.real;rhs[h]+=s.real
        if index[i]>=0:rhs[index[i]]+=r.imag
        if index[h]>=0:rhs[index[h]]+=s.imag
        sol=fac.solve(rhs);da=np.zeros(n);dv=np.zeros(n)
        da[notref]=sol[:n-1];dv[PQ]=sol[n-1:-1]
        ea=dv[i]/v0[i]+1j*da[i];eb=dv[h]/v0[h]+1j*da[h]
        di=r*ea+V[i]*np.conj(Yoo[f]*V[i]*ea+Yod[f]*V[h]*eb)
        dh=s*eb+V[h]*np.conj(Ydo[f]*V[i]*ea+Ydd[f]*V[h]*eb)
        den=r.real**2+s.real**2;dot=r.real*di.real+s.real*dh.real
        if index[i]>=0:den+=r.imag**2;dot+=r.imag*di.imag
        if index[h]>=0:den+=s.imag**2;dot+=s.imag*dh.imag
        return da,dv,float(sol[-1]),float(min(50.,1./max(.02,1-dot/den)))if den>1e-12 else 1.
    if not build:assert len(z['actions'])==len(K)
    for row,f in enumerate(K):
        if not build and z['actions'][row][0]==0:
            da=dv=0.
        else:da,dv,cmd,amp=move(f)
        if build:
            a=np.clip(a0+amp*da,-math.pi,math.pi);v=np.clip(v0+amp*dv,lower,upper);delta=cmd*amp
            q=flow(a,v,f,False)
            # Per-contingency candidates: loss-aware distributed command, 
            # projection-free reference, or a Q-limit voltage correction.
            v2=correction(v,q[-1]);q2=flow(a,v2,f,False)
            options=[([amp,delta,0],evaluate(f,a,v,*q,delta,False)),([amp,delta,1],evaluate(f,a,v2,*q2,delta,False))]
            hold=flow(a0,v0,f,False)
            options.append(([0.,0.,0],evaluate(f,a0,v0,*hold,0.,False)))
            h,w=min(options,key=lambda opt:opt[1][:3].sum())
            coef.append(h);post.append(w)
        else:
            amp,delta,mode=z['actions'][row]
            assert math.isfinite(amp) and math.isfinite(delta) and mode in (0,1)
            a=np.clip(a0+amp*da,-math.pi,math.pi);v=np.clip(v0+amp*dv,lower,upper)
            q=flow(a,v,f,not mode)
            if mode:
                v=correction(v,q[-1]);q=flow(a,v,f,True)
            post.append(evaluate(f,a,v,*q,delta,True))
    post=np.asarray(post)
    generation=float(price@P+sum(u['intercept']for u in G))
    objective=generation+float(data['penalty_per_MW_Mvar_or_MVA'])*(float(sum(base[:3]))+float(post[:,:3].sum())/len(K))
    if build or strict:
        return objective,coef,dict(base=base.tolist(),mean=post.mean(0).tolist(),generation=generation,max=post.max(0).tolist(),on_q_high=int(np.sum(post[:,5]>0)),on_q_low=int(np.sum(post[:,6]>0)),with_active_redispatch=int(np.sum(post[:,3]>1.e-8)))
    return objective
