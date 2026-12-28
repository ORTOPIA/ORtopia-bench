"""P0506 registered large-instance feasibility checks."""

from fractions import Fraction as F
import numpy as np
import brownian506 as model

Q=model.Q

A=model.A

DEN=Q*A

def ceil(n,d):return -np.floor_divide(-n,d)

def combine(first,second):
    al,au,p,n,v=first;bl,bu,P,N,V=second
    return al*bl//Q,ceil(au*bu,Q),p+ceil(au*P,Q),n+al*N//Q,v+(al*al//Q)*V//Q

def table(m,v,alpha,max_depth=None):
    n=len(m);ar=np.roll(alpha,1)*(Q//A);levels=[(ar,ar,np.maximum(0,m),np.maximum(0,-m),v)]
    # The H001 submission contract bounds predecessor depth by the
    # server count, which is twice the number of Brownian coordinates.
    limit = n if max_depth is None else int(max_depth)
    if not 1 <= limit <= 2*n:
        raise ValueError("Depth outside the two-server cycle")
    for j in range(1,limit.bit_length()):
        prior=levels[-1];levels.append(combine(prior,tuple(np.roll(x,2**(j-1)) for x in prior)))
    return levels

def witnesses(levels,depth):
    n=len(depth)
    # Unrolling the regulator inequality is valid after wrapping around
    # the cycle as well. A repeated coordinate is the *same* Brownian
    # input. For weights a,b >= 0 its variance term is (a+b)^2 Var(X),
    # at least (a^2+b^2) Var(X). The diagonal sum in combine() is thus a
    # lower bound, never an independence claim. root_bounds(...)[0] is
    # increasing in variance. The full drift still includes every visit.
    if depth.dtype.kind not in 'iu' or np.any((depth<1)|(depth>2*n)):
        raise ValueError('Invalid cyclic predecessor depth')
    if int(depth.max()).bit_length() > len(levels):
        raise ValueError('Predecessor table omits a required depth bit')
    idx=np.arange(n,dtype='i8');al=np.full(n,Q,'i8');au=al.copy();p=np.zeros(n,'i8');neg=p.copy();var=p.copy()
    for j,level in enumerate(levels):
        use=np.flatnonzero(depth&(1<<j))
        if not len(use):continue
        at=idx[use];z=combine((al[use],au[use],p[use],neg[use],var[use]),tuple(x[at] for x in level))
        al[use],au[use],p[use],neg[use],var[use]=z
        idx[use]=(at-(1<<j))%n
    return model.root_bounds(p-neg,var)[0]

def finite_network(a):
    """Separate conservative bounds for the original finite renewal models."""
    y,z,z1,t,c,zext,alpha,mu,flow,lam=model.physical(a)
    n=len(t);idx=np.arange(n);holding=t[:,None]*y*np.where(a['least_cost_class'][:,None]==np.arange(2),1,1+a['other_holding_premium4'][:,None]/4)
    ht=(holding*256).astype('i8')
    if not np.array_equal(ht/256,holding):raise ValueError('Holding tick mismatch')
    # One long first service on every activity which can process the class
    # precludes completion before D. Require D>=2.25, D<=16 and first short
    # arrival <=2. All checks below use exact dyadic primitive inequalities.
    maximum=1+2*a['service_variation4']/4
    slow=4*maximum>=9*mu;quick=maximum<=16*mu
    cond=np.stack([slow[:,0]&slow[:,1],slow[:,2]&slow[:,3]],axis=1)
    upper_duration=np.stack([quick[:,0]|quick[:,1],quick[:,2]|quick[:,3]],axis=1)
    external_type=np.roll(a['external_consumption_class'],1);cond[idx,external_type]&=np.roll(slow[:,4],1)
    upper_duration[idx,external_type]|=np.roll(quick[:,4],1)
    eligible=cond&upper_duration&(29*lam>=8)
    lower_weight=F(int(ht[eligible].sum()),256)
    # The dedicated A-S0 and B-S1 basic activities give feasible FIFO service.
    # If both longest arrival and service are <=32, first completion is by 64.
    assigned=mu[:,[0,2]];fifo=(29*lam>=4)&(assigned>=.125)
    credit_weight=F(int(ht[fifo].sum()),256)
    product=(holding*lam*65536).astype('i8')
    if not np.array_equal(product/65536,holding*lam):raise ValueError('Rounded finite rate')
    rate_sum=F(int(product.sum()),65536);r0=1+F(int(abs(a['rate_offset32']).max()),32)
    result={}
    for step in (0,1,10,1000):
        rate=r0+step
        # p(short)>=1/2, p(long)>=1/5, at most three capable activities.
        # D-a>=1/4, and exp(-delta D)>=2^-32 for r>=1.
        low=lower_weight/(1000*2**32*rate**3)
        power=int(-(-F(128,1)//(rate*rate)))
        high=2*rate*F(35,32)*rate_sum-credit_weight/(2**power*rate)
        if not 0<=low<=high:raise ValueError('Incorrect finite renewal bounds')
        result[str(step)]=dict(r=str(rate),lower=str(low),upper=str(high))
    return result

def evaluation(d,a,depth,prepared=None):
    mu,v,alpha=model.moments(a) if prepared is None else prepared[:3]
    if d.get('discount') != 1 or np.any((alpha <= 0) | (alpha >= A)):
        raise ValueError('Expected unit discount and strict positive reflection contraction')
    n = len(mu)
    if (d.get('servers') != 2*n or d.get('pools') != n or depth.shape != (n,)
            or depth.dtype.kind not in 'iu' or np.any((depth < 1) | (depth > d['servers']))):
        raise ValueError("Expected one depth in [1, servers] per pool")
    levels = prepared[3] if prepared is not None else None
    limit = int(depth.max())
    if levels is None or len(levels) < limit.bit_length():
        levels = table(mu,v,alpha,limit)
    individual,up=model.root_bounds(mu,v);ell=witnesses(levels,depth)
    low=max(0,int(mu.sum())*A+int(((A-alpha)*np.maximum(ell,individual)).sum()))
    high=int((mu+up).sum())*A
    if low>high:raise ValueError('Incompatible diffusion cost bounds')
    return low,high,ell

def replay(d,a,sol):
    if sol is None:return dict(passed=False)
    if not all(model.structure(d,a).values()):raise ValueError('Invalid Brownian control or network hypotheses')
    dep=sol['chain_length'];lo,hi,_=evaluation(d,a,dep)
    return dict(passed=True,objective=hi/DEN,upper_bound=hi/DEN,lower_bound=lo/DEN,lower_ticks=lo,upper_ticks=hi,denominator=DEN,
        optimal_policy_proved=True,optimal_value_interval_closed=lo==hi,policy='Minimal causal fixed point of the full cyclic oblique reflection map.',
        model_scope='All times, all admissible adapted controls of the paper Section 7 Case I diffusion. Costs of the finite renewal networks are separate.',
        upper_source='Feasible full-cycle regulator obtained by the nonnegative inverse of I-P acting on independent scalar regulators; discounted Brownian passage transforms bounded above.',
        lower_source='Cyclic predecessor sums with nonnegative covariance cross terms omitted only in the variance lower bound. Scalar passage transforms rounded down.',
        finite_renewal_intervals=finite_network(a))
