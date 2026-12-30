"""Original-domain verifier. This file is self-contained for the registered instance."""
from pathlib import Path
import json,math,hashlib
from decimal import Decimal
from fractions import Fraction as F
def require(c, reason):
    if not c:raise ValueError(reason)
def real(v):
    require(type(v) in (int,float,Decimal,str,F),'expected a finite decimal or rational')
    return F(str(v))
def binary(v):
    require(type(v) is int and v in (0,1),'binary domain')
    return v
def check(pid,instance,solution,scratch):
    if not __debug__:return {'passed':None,'category':'check_error','reason':'Python assertions disabled'}
    try:
        instance=Path(instance);solution=Path(solution)
        require(pid=='P0104','wrong model')
        data=instance.read_bytes()
        require(hashlib.sha256(data).hexdigest()=='52e4ea5de6bf8201a218f8974748da0e1920621356d1899b9df5568f3dac9714','registered instance digest')
        obj=json.loads(data,parse_float=Decimal)
        pkt=json.loads(solution.read_bytes(),parse_float=Decimal)
        require(pkt.get('problem_id',pid)==pid and pkt.get('instance_id','P0104-RTE6515-UC6063')=='P0104-RTE6515-UC6063','instance binding')
        if 'instance_sha256' in pkt:require(pkt['instance_sha256']=='52e4ea5de6bf8201a218f8974748da0e1920621356d1899b9df5568f3dac9714','wrong candidate input')
        value,detail=evaluate(obj,pkt['decisions'],instance.parent,solution.parent)
        cost=float(value)
        require(math.isfinite(cost),'objective not finite')
        return dict(passed=True,category='verified',value=cost,score_text=str(value),details=detail,optimality_checked=False)
    except FileNotFoundError as e:return dict(passed=None,category='missing_artifact',reason=str(e)[:240])
    except (AssertionError,ValueError,TypeError,KeyError,IndexError,ArithmeticError,AttributeError,OverflowError,StopIteration) as e:
        return dict(passed=False,category='invalid_candidate',reason=str(e)[:300] or 'constraint violation')

import numpy as np
def scalar(v):
    require(type(v)in (int,Decimal,F,str,float),'number required')
    f=float(real(v));require(math.isfinite(f),'finite real required')
    return f
def vector(x,n):
    require(type(x)is list and len(x)==n,'dense vector length')
    return np.asarray([scalar(v) for v in x])
def patch(base,changes):
    if changes is None:return base
    if type(changes)is list:return vector(changes,len(base))
    require(isinstance(changes,dict),'dense or sparse vector')
    y=base.copy()
    for k,v in changes.items():
        i=int(k)
        require(str(i)==k and 0<=i<len(y),'coordinate')
        y[i]=scalar(v)
    return y
def evaluate(x,d,images,folder):
    if d.get('encoding')=='network_response_v1':
        require(set(d)<={'encoding','angle','volt','pg0','qg0','actions','operations_report'},'ambiguous encoding')
        a,b=json.loads(json.dumps([x,d],default=float))
        return _network104(a,b),dict(encoding='legacy compact',states=1+len(x['outages']))
    require(d.get('encoding')=='states_v2' and set(d)<={'encoding','angle','volt','pg0','qg0','post','base_extra'},'expected independent states_v2')
    E=x['branches'];B=x['buses'];G=x['units'];n=len(B);m=len(E);p=len(G);K=x['outages'];ref=x['ref']
    require(len(d['post'])==len(K) and len(set(K))==len(K),'all contingencies in source order')
    fields=lambda t,k:np.array([row[k] for row in t],dtype=float)
    at=lambda t,k:np.array([row[k] for row in t],dtype=int)
    o=at(E,'i');j=at(E,'j');bus=at(G,'bus')
    sums=lambda ix,v:np.bincount(ix,weights=v,minlength=n)
    A=vector(d['angle'],n);V=vector(d['volt'],n);P=vector(d['pg0'],p);Q=vector(d['qg0'],p)
    lo,hi,lq,hq,alpha,cost=[fields(G,k) for k in ('pmin','pmax','qmin','qmax','alpha','cost')]
    minv,maxv,pl,ql=[fields(B,k)for k in ('vmin','vmax','p','q')]
    t,ph,r,xl,bc,reg,emg=[fields(E,k)for k in ('tap','phase','r','x','bc','normal','emergency')]
    line=~at(E,'trans').astype(bool)
    require(np.all((P>=lo-1e-9)&(P<=hi+1e-9)&(Q>=lq-1e-9)&(Q<=hq+1e-9)),'base generator limits')
    require(np.all((t[ line ]==1)&(ph[line]==0)),'ordinary line parameters')
    # Per unit network coefficients, powers in MW and Mvar.
    y=x['baseMVA']/(r+1j*xl);bch=0.5j*x['baseMVA']*bc;tap=t*np.exp(1j*ph)
    Yoo=(y+bch)/t**2;Yod=-y/np.conj(tap);Ydo=-y/tap;Ydd=y+bch
    gen=float(cost@P+fields(G,'intercept').sum())
    zero=np.zeros(n);flowzero=np.zeros(m)
    costs=[];err=0.;high_count=0;low_count=0;vchanged=0;achanged=0
    for h,f in enumerate([-1]+K):
        if not h:
            a=A;v=V;pg=P;q=Q;extra=d.get('base_extra',{})
        else:
            row=d['post'][h-1]
            require(type(row)is dict and set(row)<={'angle','volt','qg','delta','extra','outage'},'unknown contingency data')
            require(row.get('outage',f)==f,'outage identity or order')
            a=patch(A,row.get('angle'));v=patch(V,row.get('volt'))
            delta=scalar(row['delta']);extra=row.get('extra',{})
            pg=np.clip(P+alpha*delta,lo,hi)
            diff=v[bus]-V[bus]
            # 2.1o: at equal voltage any bounded q is allowed. A change
            # forces exactly one saturated value for every affected unit.
            up=diff<0;down=diff>0
            default=np.where(up,hq,np.where(down,lq,Q))
            q=patch(default,row.get('qg'))
            require(np.all((q>=lq-1e-9)&(q<=hq+1e-9)) and np.all(q[up]==hq[up]) and np.all(q[down]==lq[down]),'reactive voltage disjunction')
            high_count+=int(up.sum());low_count+=int(down.sum())
            vchanged+=int(np.count_nonzero(v!=V));achanged+=int(np.count_nonzero(a!=A))
        require(a[ref]==0 and np.all((v>=minv-1e-10)&(v<=maxv+1e-10)),'angle reference or voltage limit')
        require(type(extra)is dict and set(extra)<={'P','Q','S'},'unknown slack')
        # yi*conj(Ii) at each end agrees with the polar form of (2.1c-f).
        phasor=v*np.exp(1j*a)
        so=phasor[o]*np.conj(Yoo*phasor[o]+Yod*phasor[j])
        sd=phasor[j]*np.conj(Ydo*phasor[o]+Ydd*phasor[j])
        u=v[o]/t;w=v[j];z=u*w*np.exp(1j*(a[o]-a[j]-ph))
        dif=max(float(np.max(abs(so-(u*u*np.conj(y+bch)-z*np.conj(y))))),float(np.max(abs(sd-(w*w*np.conj(y+bch)-np.conj(z*y))))))
        require(math.isfinite(dif) and dif<5e-6,'cross-check AC equations')
        err=max(err,dif)
        if h:so[f]=sd[f]=0
        rp=sums(bus,pg)-pl-sums(o,so.real)-sums(j,sd.real)
        rq=sums(bus,q)-ql-sums(o,so.imag)-sums(j,sd.imag)
        # All feasible nonnegative decompositions of u are
        # sigma_plus=u_+ + e and sigma_minus=u_- + e, e>=0.
        ep=patch(zero,extra.get('P'));eq=patch(zero,extra.get('Q'));es=patch(flowzero,extra.get('S'))
        require(min(ep.min(),eq.min(),es.min())>=0 and (not h or es[f]==0),'slack domain or outaged branch')
        rate=emg if h else reg
        L=rate*np.where(line,v[o],1);R=rate*np.where(line,v[j],1)
        rad=np.maximum(0,np.maximum(abs(so)-L,abs(sd)-R))+es
        require(np.all(abs(so)<=L+rad+1e-8) and np.all(abs(sd)<=R+rad+1e-8),'shared thermal slack')
        penalty=(abs(rp).sum()+abs(rq).sum()+2*(ep.sum()+eq.sum())+rad.sum())
        require(np.isfinite(penalty),'finite network penalty')
        costs.append(float(penalty))
    obj=gen+float(x['penalty_per_MW_Mvar_or_MVA'])*(costs[0]+math.fsum(costs[1:])/len(K))
    return obj,dict(encoding='states_v2',states=1+len(K),buses=n,generators=p,branches=m,outage_node_states=n*len(K),active_branch_states=m+(m-1)*len(K),max_AC_error=err,upper_Q=high_count,lower_Q=low_count,changed_angles=achanged,changed_voltages=vchanged)
def _network104(data,z,build=False,strict=False):
    """Compact candidate decoder for (2.1). The differential is ONLY an
    encoding of a family of offsets. Every score uses exact nonlinear AC flows.
    This is retained only to read historical compressed packets."""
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
