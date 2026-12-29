"""P0458 registered large-instance feasibility checks."""

from fractions import Fraction as F
import numpy as np

def layers(d):
    T,H,P=d['horizon'],d['hires'],d['probes'];rows=[];offs=0
    for t in range(T+1):
        h0=max(1,H-(T-t));p0=max(0,P-(T-t));h1=min(H,t);p1=min(P,t)
        nh=max(0,h1-h0+1);np_=max(0,p1-p0+1)
        rows.append((h0,h1,p0,p1,np_,offs));offs+=nh*np_
    return rows,offs

def index(level,h,p):
    hlo,hhi,plo,phi,np_,base=level
    if hhi<hlo:return np.full_like(h,-1)
    hh=np.minimum(h,hhi);pp=np.minimum(p,phi);good=hh>=1
    if np.any((hh[good]<hlo)|(pp[good]<plo)):raise ValueError('Unreachable successor referenced')
    return np.where(good,base+(hh-hlo)*np_+(pp-plo),-1)

def stage(d,a,levels,t):
    hl,hh,pl,ph,_,base=levels[t];hs=np.arange(hl,hh+1);ps=np.arange(pl,ph+1)
    h,p=np.meshgrid(hs,ps,indexing='ij');h=h.ravel();p=p.ravel()
    own=np.arange(base,base+len(h),dtype='int32');prev=levels[t-1];j=a['public_trace'][d['horizon']-t]
    q=a['sub'][j].astype('int64');r=a['rewards'][j];Q=d['subtype_denominator']
    return own,h,p,prev,q,r,Q

def bellman_rhs(h,p,prev,q,r,Q,values):
    # The last entry is the terminal value, addressed by index -1.
    reject=values[index(prev,h,p)]
    accept=values[index(prev,h-1,p)]+float(q@r)/Q
    rhs=np.maximum(reject,accept)
    use=p>0
    if np.any(use):
        keep=values[index(prev,h[use],p[use]-1)]
        hire=values[index(prev,h[use]-1,p[use]-1)]
        # The decision after probing may depend on the subtype. Even accepting
        # all or none must be checked for a nonmonotone submitted value table.
        probe=np.zeros_like(keep)
        for mass,reward in zip(q,r):
            probe+=(int(mass)/Q)*np.maximum(keep,hire+float(reward))
        rhs[use]=np.maximum(rhs[use],probe)
    return rhs

def reduced_actions(d,a):
    n,k=d['types'],d['subtypes'];Q=d['subtype_denominator'];m=k+1
    # Columns are reject, direct acceptance and each nontrivial upper suffix
    # after probing. At given hiring price, optimal subtype actions are exactly
    # of this form, so the reduced LP attains an optimum of (7).
    a0=np.zeros((n,m),dtype=int);p0=np.zeros_like(a0);ret=np.zeros_like(a0)
    a0[:,1]=Q;ret[:,1]=(a['sub']*a['rewards']).sum(1)
    for k0 in range(1,k):
        a0[:,1+k0]=a['sub'][:,k0:].sum(1);p0[:,1+k0]=Q
        ret[:,1+k0]=(a['sub'][:,k0:]*a['rewards'][:,k0:]).sum(1)
    return a0,p0,ret

def exact_market(d,a,t,h,p,primal,dual):
    Q=d['subtype_denominator'];D=d['public_denominator'];n,k=d['types'],d['subtypes'];A,B,C=reduced_actions(d,a)
    # At most two groups split at a basic optimum. After introducing one anchor
    # per group, a two-row resource basis has 0/+-1 probing coefficients and
    # hire coefficients with denominator Q. Primitive optimal denominators are
    # bounded by 2*D*Q^2. Verify every arithmetic identity after reconstruction.
    cap=2*D*Q*Q
    w=[[F(float(x)).limit_denominator(cap) for x in row] for row in primal]
    l,m=(F(float(x)).limit_denominator(cap) for x in dual)
    if min(l,m)<0 or min(min(row) for row in w)<0:raise ArithmeticError('Negative LP coefficient')
    z=[F(t*int(x),D) for x in a['public']]
    used_h=F();used_p=F();value=F();ceiling=h*l+p*m
    for j in range(n):
        if sum(w[j])!=z[j]:raise ArithmeticError('Incorrect type mass')
        for s,y in enumerate(w[j]):
            used_h+=y*int(A[j,s])/Q;used_p+=y*int(B[j,s])/Q;value+=y*int(C[j,s])/Q
        # Dual upper bound over every original (7) menu, including arbitrary
        # subtype acceptance (and both boundary thresholds).
        means=F(int(C[j,1]),Q)
        probe=sum(F(int(a['sub'][j,s]),Q)*max(F(0),int(a['rewards'][j,s])-l) for s in range(k))-m
        ceiling+=z[j]*max(F(0),means-l,probe)
    if used_h>h or used_p>p or value!=ceiling:raise ArithmeticError('Original LP primal/dual certificate did not close')
    return w,value

def choose(d,a,i,point):
    j=int(a.get('online_public',a['public_trace'])[i]);k=int(a['sub_trace'][i]);row=point[j]
    # Fixed ties agree with the archived implementation. First choose the
    # public-type action; only afterwards inspect the realized subtype.
    charges=[row[0],sum(row[2:]),row[1]];action=max(range(3),key=charges.__getitem__)
    probed=int(action==1)
    if probed:
        accept=sum(row[2:2+k]);hire=int(accept>charges[1]-accept)
    else:hire=int(action==2)
    return probed,hire,int(a['rewards'][j,k])*hire,action

def verify_bellman(d,a,levels,val):
    T=d['horizon']
    if not np.isfinite(val).all():return dict(passed=False,reason='Nonfinite Bellman value')
    if np.any(val<0):return dict(passed=False,reason='Negative Bellman value')
    # Allow accumulated binary64 rounding over the horizon and subtype sum.
    # This tolerance is local to feasibility. The final objective is compared
    # separately against the integer-recursion certificate.
    rel_tol=(T+2*d['subtypes']+4)*np.finfo(float).eps
    padded=np.append(val,0.)
    worst=0.
    for t in range(1,T+1):
        own,h,p,prev,q,r,Q=stage(d,a,levels,t)
        rhs=bellman_rhs(h,p,prev,q,r,Q,padded)
        violation=rhs-val[own]
        worst=max(worst,float(violation.max()))
        if np.any(violation>rel_tol*np.maximum(1.,rhs)):
            return dict(passed=False,bellman_violation=worst,reason='Bellman inequality failed')
    return dict(passed=True,bellman_violation=worst)

def verify(d,a,s):
    levels,dim=layers(d);T=d['horizon'];n=d['types'];m=d['subtypes']+1
    if (any(k not in s for k in ('value','online_primal','online_dual')) or s['value'].shape!=(dim,)
        or s['online_primal'].shape!=(T,n,m) or s['online_dual'].shape!=(T,2)
        or not all(np.isfinite(s[k]).all() for k in ('value','online_primal','online_dual'))):return dict(passed=False)
    val=np.asarray(s['value'],dtype=np.float64)
    result=verify_bellman(d,a,levels,val)
    if not result['passed']:return result
    worst=result['bellman_violation']
    h=d['hires'];p=d['probes'];earned=0;acts=[];markets=[]
    for i in range(T):
        row=s['online_primal'][i]
        target=(T-i)*a['public'].astype(np.float64)/d['public_denominator']
        errs=abs(row.sum(axis=1)-target)
        if np.any(errs>5e-5):
            j=int(errs.argmax())
            return dict(passed=False,feasibility_passed=False,
                        reason=f'LP type mass at step {i}, type {j}: {row[j].sum():.12g} != {target[j]:.12g}')
        point,opt=exact_market(d,a,T-i,h,p,row,s['online_dual'][i])
        probed,hire,reward,action=choose(d,a,i,point);markets.append(str(opt))
        acts.append([h,p,action,hire,reward]);h-=hire;p-=probed;earned+=reward
        if min(h,p)<0:return dict(passed=False)
    return dict(passed=True,objective=float(val[-1]),conditional_offline_bellman_upper=float(val[-1]),bellman_violation=worst,
                algorithm2_realized_reward=earned,algorithm2_exact_lp_optima=markets,algorithm2_path=acts,
                algorithm2_action_codes=['reject','probe','direct_accept'],remaining_hires=h,remaining_probes=p)
