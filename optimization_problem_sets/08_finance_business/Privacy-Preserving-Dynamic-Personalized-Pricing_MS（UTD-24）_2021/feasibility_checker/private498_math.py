"""P0498 registered large-instance feasibility checks."""

from fractions import Fraction as F
from functools import lru_cache
from math import factorial, isqrt
from zipfile import ZipFile
from workload485_witness import vector, check

KEYS=('shift','switch','bias','x1','x2','x3','sensitivity')

ENDS=(88,130,160,185,212,235,256)

D=1<<32

@lru_cache(maxsize=32768)
def logistic(t,terms=14):
    z=F(t,4096);check(abs(z)<=1);a=F(1);s=F(1)
    for n in range(1,terms+1):a=a*z/n;s+=a
    # exp(|z|)<3, so Taylor's integral error is bounded by 3/(k+1)!.
    err=F(3,factorial(terms+1));l=s-err;h=s+err;lo=D*l/(1+l);hi=D*h/(1+h)
    return lo.numerator//lo.denominator,-((-hi.numerator)//hi.denominator)

def allowed(i,ends,features,ridge):
    # Every fitted theta lies in the radius-two ball, and ||Lambda^(-1/2)||<=1/sqrt(ridge).
    # f(-2)>1/9 and f is 1/4-Lipschitz. A higher-priced competitor that always
    # beats this score also wins every capped tie under the public largest-price rule.
    root=isqrt(ridge);p=ends[i];u=features[i]
    for j in range(i+1,len(ends)):
        diff=sum((a-b)**2 for a,b in zip(u,features[j]))
        if (2*root*64*(ends[j]-p))**2>81*(p*root+256)**2*diff:return False
    return True

def customers(folder,d):
    T=d['periods']
    with ZipFile(folder/'data.npz') as z:return [vector(z,k,T) for k in KEYS]

def rules(row):
    shift,k,b,x,y,z,w=row;ends=[a+shift for a in ENDS[:-1]]+[256]
    features=[(max(-49,min(49,38+b-3*j-w*max(0,j-k+1))),x+2*(j-3),y+(j*j+1)%7-3,z+(2*j+1)%5-2) for j in range(7)]
    return ends,features

@lru_cache(maxsize=131072)
def replay_sigmoid(num,scale):
    # Independent exact Taylor sum. Horner's method builds the common
    # denominator 21! scale^21. exp(2)<8 bounds the derivative remainder.
    # The grouped shift argument can reach -6. On negative arguments
    # the derivative of exp used in the Taylor remainder is at most one.
    check(-6*scale<=num<=2*scale)
    numerator=denominator=1
    for r in range(21,0,-1):
        denominator*=scale*r
        numerator=denominator+num*numerator
    radius=8*num**22
    numerator*=22*scale
    denominator*=22*scale
    low=numerator-radius;high=numerator+radius
    check(0<low<=high)
    return low*D//(low+denominator),(high*D+high+denominator-1)//(high+denominator)

def group_dominates(i,prices,features,ridge):
    """Verify a whole group with identical prices and pairwise feature differences.

    For a more expensive rival q, set x=theta.u/64, c=||u-v||/32,
    b=2||u-v||/floor(sqrt(ridge)).  A sufficient score inequality is
    q sigmoid(x-c) - p sigmoid(x) > b. Put t=exp(x), A=exp(c). Its sign
    is that of (q-p-b)t² + (q-pA-b-bA)t - bA, positive beyond its
    only positive root whenever q>p+b. So checking the left endpoint
    suffices. The individual slab replay handles the remaining cases.
    """
    p=prices[i];root=isqrt(ridge);u=features[i];W=1<<13
    U=u[0]**2+(13+abs(2*i-6))**2+(12+abs((i*i+1)%7-3))**2+(11+abs((2*i+1)%5-2))**2
    z=-1-isqrt(U*(W//32)**2-1)
    high=p*replay_sigmoid(z,W)[1]
    for j in range(i+1,7):
        q=prices[j]
        diff=sum((a-b)**2 for a,b in zip(u,features[j]))
        if ((q-p)*root)**2<=4*diff:continue
        shift=1+isqrt(diff*(W//32)**2-1) if diff else 0
        margin=q*replay_sigmoid(z-shift,W)[0]-high
        if margin>0 and (margin*root)**2>4*D**2*diff:return True
    return False

def verify_elimination(i,depth,prices,features,d):
    """Check a cover of the entire radius-two parameter ball, without NumPy."""
    check(0<=i<6 and 5<=depth<=255 and depth%2 and F(d['gamma'])==F(1,2))
    W=1<<max(10,depth+1)
    root=isqrt(d['ridge']);check(root>0)
    a=features[i];A=sum(t*t for t in a);check(A>0)
    tests=[]
    for j in reversed(range(7)):
        if j==i:continue
        b=features[j]
        dist=sum((x-y)**2 for x,y in zip(a,b))
        ab=sum(x*y for x,y in zip(a,b))
        # Lagrange's identity evaluates the Gram determinant independently.
        gram=sum((a[k]*b[l]-a[l]*b[k])**2 for k in range(4) for l in range(k))
        tests.append((j,dist,ab,gram))
    pieces=[(-2*W,2*W,depth)]
    while pieces:
        left,right,budget=pieces.pop()
        nearest=left if left>0 else (right if right<0 else 0)
        residual=A*(W//32)**2-nearest**2
        if residual<0:continue
        high=prices[i]*replay_sigmoid(right,W)[1]
        for j,dist,ab,gram in tests:
            # A lower-priced competitor can only certify strict dominance
            # when the rejected offer itself cannot hit the cap of one.
            if j<i and ((256*D-high)*root<=0 or ((256*D-high)*root)**2<=4*D**2*A):
                continue
            sq=residual*gram
            radius=isqrt(sq)+(isqrt(sq)**2!=sq)
            edge=right if ab<0 else left
            z=max(-2*W,(ab*edge-radius)//A)
            margin=prices[j]*replay_sigmoid(z,W)[0]-high
            # gamma=1/2 and Lambda >= ridge*I imply that the bonus advantage
            # in price ticks cannot exceed 2 ||a-b|| / floor(sqrt(ridge)).
            if margin>0 and (root*margin)**2>4*D**2*dist:break
        else:
            check(budget>0)
            mid=(left+right)//2
            pieces.extend([(left,mid,budget-1),(mid,right,budget-1)])

def expected(folder,d,terms,proofs=None):
    # Data are synthetic and frozen. The revenue certificate is unconditional
    # over all demand, forced uniform prices, release matrices and Gaussian MLE draws.
    T=d['periods'];T0=d['exploration_periods'];th=d['unknown_theta_ticks'];check(sum(z*z for z in th)<=4096)
    raw=customers(folder,d);el=eh=al=ah=fix=oracle=printed_l=printed_h=0;removed=0;profile={}
    base_l=base_h=cuts=group_count=0;groups={}
    if proofs is not None:
        check(len(proofs)==6 and all(len(v)==T-T0 for v in proofs))
    for n,row in enumerate(zip(*raw)):
        shift,k,b,x,y,z,w=row;ends,features=rules(row)
        lr=[];ur=[]
        for j,(v,p) in enumerate(zip(features,ends)):
            check(sum(t*t for t in v)<=4096)
            q=sum(t*u for t,u in zip(v,th));l,h=logistic(q,terms);lr.append(p*l);ur.append(p*h)
            if n<T0:
                edge=ends[j-1] if j else 0;el+=(p*p-edge*edge)*l;eh+=(p*p-edge*edge)*h
        if n>=T0:
            key=(shift,k,b,w);ok=profile.get(key)
            if ok is None:
                ok=tuple(j for j in range(7) if allowed(j,ends,features,d['ridge']));profile[key]=ok
            base_l+=min(lr[j] for j in ok);base_h+=max(ur[j] for j in ok)
            if proofs is not None:
                for i,v in enumerate(proofs):
                    if v[n-T0]:
                        check(i in ok)
                        check(5<=v[n-T0]<=255 and v[n-T0]%2 and abs(x)<=13 and abs(y)<=12 and abs(z)<=11)
                        group=(key,i)
                        if group not in groups:groups[group]=group_dominates(i,ends,features,d['ridge'])
                        if groups[group]:group_count+=1
                        else:verify_elimination(i,v[n-T0],ends,features,d)
                        ok=tuple(k for k in ok if k!=i)
                        cuts+=1
            al+=min(lr[j] for j in ok);ah+=max(ur[j] for j in ok);removed+=7-len(ok);printed_l+=lr[-1];printed_h+=ur[-1]
        fix+=lr[k];oracle+=max(ur)
    den=2*256*256*D;l=F(el+512*al,den);h=F(eh+512*ah,den);check(0<l<=h<=F(oracle,256*D)<=T)
    evidence={} if proofs is None else dict(initial_lower=str(F(el+512*base_l,den)),initial_upper=str(F(eh+512*base_h,den)),
        new_eliminations=cuts,all_projection_covers_verified=True,group_bound_checks=group_count,individual_projection_checks=cuts-group_count)
    return l,h,dict(**evidence,algorithm_expected_revenue_lower=str(l),algorithm_expected_revenue_upper=str(h),public_price_rule_all_policy_lower=str(F(fix,256*D)),
        unlimited_history_oracle_upper=str(F(oracle,256*D)),impossible_adaptive_price_offers_eliminated=removed,all_price_offers_and_noise_laws_covered=True,
        literal_largest_tie_selector_on_corrected_demand=[str(F(el+512*printed_l,den)),str(F(eh+512*printed_h,den))],
        uniform_exploration_periods=T0,algorithmic_correction_scope='Candidate-dependent score, PSD release and conditional logistic residual.',
        printed_algorithm_obstruction='With phi(x_n,p_n) fixed in the objective and f positive, one is always a maximizing argument; choosing the largest gives one on every well-defined adaptive step.',
        printed_noise_obstruction='A nonconstant bounded-support exponential family and feature-independent additive residual cannot both hold across distinct natural parameters. Its common support would equal a single residual support shifted by two distinct conditional means.',
        privacy_scope='The operating mechanism only releases privately sanitized summaries to its pricing rule. Seeded diagnostic paths, outcomes and raw noise are kept separate from any assertion about privacy of a public release.')
