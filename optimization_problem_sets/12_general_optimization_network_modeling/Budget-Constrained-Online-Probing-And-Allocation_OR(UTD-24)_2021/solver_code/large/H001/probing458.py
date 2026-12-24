"""P0458, probing with two scarce resources. Section 4 and Algorithm 2."""
from fractions import Fraction as F
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
from core import csc_model




def structure(d,a):
    r,q=a['rewards'],a['sub']
    return dict(scarce_hire_and_probe=0<d['probes']<d['horizon'] and 0<d['hires']<d['horizon'],
                multi_point_support=d['subtypes']>=4 and bool(np.all(np.diff(r,axis=1)>0)),
                positive_type_and_subtype_masses=bool(np.all(q>0) and np.all(a['public']>0) and np.all(q.sum(1)==d['subtype_denominator']) and a['public'].sum()==d['public_denominator']),
                heterogeneous_laws=len(np.unique(np.c_[q,r],axis=0))==d['types'],
                mixed_rewards_every_type=bool(np.all(r[:,0]<0) and np.all(r[:,-1]>0)),
                tapes_are_valid=len(a['public_trace'])==len(a['sub_trace'])==d['horizon'] and bool(np.all((a['public_trace']>=0)&(a['public_trace']<d['types'])) and np.all((a['sub_trace']>=0)&(a['sub_trace']<d['subtypes']))),
                no_initial_values_or_policy=not any(k in a for k in ('state_values','policy','basis','start','solution')))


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


def alternatives(h,p,prev,q,r,Q):
    # Optional probing followed by optimal conditional acceptance is always a
    # threshold in reward. Every interior threshold is a distinct feasible
    # contingent action. The extreme thresholds are dominated by rejecting or
    # accepting directly, since a probe cannot increase either budget.
    N=len(h);all_=np.arange(N,dtype='int32');ix=np.flatnonzero(p>0)
    yield all_,0,[(index(prev,h,p),1.)]
    yield all_,float(q@r)/Q,[(index(prev,h-1,p),1.)]
    if ix.size:
        e=index(prev,h[ix]-1,p[ix]-1);s=index(prev,h[ix],p[ix]-1)
        for k in range(1,len(q)):
            prob=int(q[k:].sum())/Q
            yield ix,int(q[k:]@r[k:])/Q,[(e,prob),(s,1-prob)]


def build(env,d,a):
    levels,dim=layers(d);matrix_blocks=[];rhss=[]
    for t in range(1,d['horizon']+1):
        ids,h,p,prev,q,r,Q=stage(d,a,levels,t)
        rr=[];cc=[];xx=[];rhs=[];off=0
        for ix,ret,terms in alternatives(h,p,prev,q,r,Q):
            rows=np.arange(off,off+len(ix),dtype='int32');off+=len(ix)
            rr.append(rows);cc.append(ids[ix]);xx.append(np.ones(len(ix)))
            for successor,weight in terms:
                keep=successor>=0;rr.append(rows[keep]);cc.append(successor[keep]);xx.append(np.full(keep.sum(),-weight))
            rhs.append(np.full(len(ix),ret))
        mat=sparse.coo_matrix((np.concatenate(xx),(np.concatenate(rr),np.concatenate(cc))),shape=(off,dim)).tocsr()
        matrix_blocks.append(mat);rhss.append(np.concatenate(rhs))
    A=sparse.vstack(matrix_blocks,format='csr');rhs=np.concatenate(rhss);del matrix_blocks,rhss
    cost=np.zeros(dim);cost[-1]=1.
    m=csc_model(env,A,cost,np.full(len(rhs),b'>',dtype='S1'),rhs,np.full(dim,b'C',dtype='S1'))
    def read(values):
        # Replay the prescribed online policy after native optimization.
        # It never supplies a starting solution to the conditional benchmark.
        return dict(value=np.asarray(values),**online(d,a))
    return m,None,read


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


def online(d,a):
    n,k=d['types'],d['subtypes'];Q=d['subtype_denominator'];D=d['public_denominator'];T=d['horizon']
    A,B,C=reduced_actions(d,a);M=A.shape[1]
    bounds=np.vstack([A.ravel(),B.ravel()])/Q;cost=-C.ravel()/Q
    eq=sparse.kron(sparse.eye(n,format='csr'),np.ones((1,M)),format='csr')
    trace=np.empty((T,n,M));duals=np.empty((T,2));h=d['hires'];p=d['probes']
    for i in range(T):
        t=T-i
        x=linprog(cost,A_ub=bounds,b_ub=[h,p],A_eq=eq,b_eq=t*a['public']/D,bounds=(0,None),method='highs-ds')
        if not x.success:raise ArithmeticError('Algorithm 2 market did not optimize')
        trace[i]=x.x.reshape(n,M);duals[i]=-x.ineqlin.marginals;point,_=exact_market(d,a,t,h,p,trace[i],duals[i])
        one=choose(d,a,i,point);h-=one[1];p-=one[0]
        if min(h,p)<0:raise ValueError('Source argmax yielded infeasible path')
    return dict(online_primal=trace,online_dual=duals)


def choose(d,a,i,point):
    j=int(a['public_trace'][i]);k=int(a['sub_trace'][i]);row=point[j]
    # Fixed ties agree with the archived implementation. First choose the
    # public-type action; only afterwards inspect the realized subtype.
    charges=[row[0],sum(row[2:]),row[1]];action=max(range(3),key=charges.__getitem__)
    probed=int(action==1)
    if probed:
        accept=sum(row[2:2+k]);hire=int(accept>charges[1]-accept)
    else:hire=int(action==2)
    return probed,hire,int(a['rewards'][j,k])*hire,action


def verify(d,a,s):
    levels,dim=layers(d);T=d['horizon'];n=d['types'];m=d['subtypes']+1
    if (any(k not in s for k in ('value','online_primal','online_dual')) or s['value'].shape!=(dim,)
        or s['online_primal'].shape!=(T,n,m) or s['online_dual'].shape!=(T,2)
        or not all(np.isfinite(s[k]).all() for k in ('value','online_primal','online_dual'))):return dict(passed=False)
    val=s['value'];worst=max(0,-float(val.min()))
    for t in range(1,T+1):
        own,h,p,prev,q,r,Q=stage(d,a,levels,t)
        for ix,reward,terms in alternatives(h,p,prev,q,r,Q):
            left=np.asarray(val[own[ix]]-reward).copy()
            for nxt,weight in terms:
                use=nxt>=0;left[use]-=val[nxt[use]]*weight
            worst=max(worst,-float(left.min()))
    if worst>5e-5:return dict(passed=False,bellman_violation=worst)
    h=d['hires'];p=d['probes'];earned=0;acts=[];markets=[]
    for i in range(T):
        point,opt=exact_market(d,a,T-i,h,p,s['online_primal'][i],s['online_dual'][i])
        probed,hire,reward,action=choose(d,a,i,point);markets.append(str(opt))
        acts.append([h,p,action,hire,reward]);h-=hire;p-=probed;earned+=reward
        if min(h,p)<0:return dict(passed=False)
    return dict(passed=True,objective=float(val[-1]),conditional_offline_bellman_upper=float(val[-1]),bellman_violation=worst,
                algorithm2_realized_reward=earned,algorithm2_exact_lp_optima=markets,algorithm2_path=acts,
                algorithm2_action_codes=['reject','probe','direct_accept'],remaining_hires=h,remaining_probes=p)


def exact_value(d,a):
    """Integer reference with the original observe-then-accept/reject decision."""
    H,P,Q=d['hires'],d['probes'],d['subtype_denominator']
    prev=np.zeros((H+1,P+1),dtype=object);scale=1
    for j in reversed(a['public_trace']):
        q=a['sub'][j].astype('int64');r=a['rewards'][j].astype('int64')
        next_=Q*prev
        next_[1:]=np.maximum(next_[1:],Q*prev[:-1]+int(q@r)*scale)
        test=np.zeros((H,P),dtype=object)
        for prob,reward in zip(q,r):
            test+=int(prob)*np.maximum(prev[1:,:-1],prev[:-1,:-1]+int(reward)*scale)
        next_[1:,1:]=np.maximum(next_[1:,1:],test)
        scale*=Q;prev=next_
    return F(int(prev[-1,-1]),scale)


def verify_optimal(d,a):
    return float(exact_value(d,a))
