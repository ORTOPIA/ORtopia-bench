"""P0506-large only. Exact control model, numerical bound on its value.

In holding units the regulator K_i(t)=sup_{s<=t}(p_(i-1)K_(i-1)(s)-X_i(s))
is the causal contraction fixed point. Its cost at independent unit
exponential time T is sum_i m_i + sum_i (1-p_i) E K_i(T). Unroll into
ordered times in successive predecessors. Bound drift by its maximum
negative weighted prefix (empty allowed), and separate Gaussian turns.
Within one turn the centered motions are independent. Successive turns
reuse them, but sup of a sum is at most sum of suprema. Each turn is
weighted by q=product p. The geometric factor is bounded explicitly.

Write F(c) for E sqrt(T) times the expected supremum of sum c_j B_j(u_j)
over 1>=u_1>=...>=u_n>=0, and f_n=F(1,...,1). Write R=sum c_j,
S^2=sum c_j^2. For k bins write ku_j=d_j+r_j where d_j in 0,...,k-1
and r_j in [0,1]. The centered field sum c_j (W_j(d_j)+Z_j(r_j))/sqrt(k)
with all independent Brownian motions dominates in the Sudakov-Fernique
comparison: |d-d'|+|r-r'|>=k|u-u'|. Apply on finite nets and use continuity
of the original field. In the integer part each level l=1,...,k-1 is a
partial sum of independent normals along a prefix of spatial coordinates.
These prefix lengths are NONINCREASING with l. Embed the sums for different
levels in separate Brownian motions on cumulative variances, scaled by S.
The resulting continuous relaxation is exactly S*f_(k-1). In particular
one can apply this same bound recursively with n=k-1 and equal weights.

The residual choices r_j are nonincreasing except at at most k-1
bin changes. Split each Brownian path into halves. Label 1 chooses
the later half, 0 the earlier one. The early half maxima total R/2
after the exponential discount. The differences D=late-early are
independent and distributed as (|G|-|H|)/sqrt(2) for independent unit
normals. This follows by centering at the midpoint and using reflection.
A rotation gives P(D>x)=2 Q(x)^2 for x>=0, Q the normal upper tail.
Thus E(D-x)^+=4 Q(x) phi(x)-erfc(x)/sqrt(pi)-2x Q(x)^2 (x>=0).

For any penalty L>=0, label rewards sum c_j D_j label_j minus L times
the number of changes 0->1, plus L*(k-1), bounds the constrained gain
after maximizing over labels. Evaluate this penalized optimal value
without sampling. If a prefix's best unconstrained score is M and
there is a gap x in [0,L] to choosing label 1 next, an increment cD
increases M by (cD-x)^+ and transforms x to clip(x-cD,0,L).
The initial gap is 0. Future optimal gain for any suffix is jointly
convex in incoming gap and a common scale h>=0 on its coefficients:
it is the expectation of a maximum of affine label scores with
initial charge x when the first label is 1. On each grid rectangle,
bilinear interpolation thus gives an upper bound. Interpolation
weights for a clipped transition have explicit integrals from the
positive-part transform above. For a suffix starting at i with scale
h, the next scale is p_(i-1)*h. Use the identical recursion for unit
weights in the smaller ordered-prefix subproblems.

New bound: split each residual clock into four quarters. Replace a
choice in a quarter by its Brownian maximum. The quarter labels can
increase at most k-1 times; relax this to a charge on each increase.
A unit subinterval has maximum M and final drawdown V. By reflection,
P(M>u,V>v)=2*Q(u+v) for u,v>=0, where Q is a Gaussian upper tail.
Consequently E[(M-u)_+(V-v)_+]=(1+(u+v)^2)*Q(u+v)-(u+v)*phi(u+v).
This gives the joint masses of the barycentric projection to a grid
(bilinear hat functions). Clip both variables first. Clipping V can
only improve later labels; for M add its expected excess at the
clipping threshold for each positive occurrence in a difference.
The first-quarter maximum contributes its exact unconditional mean,
and successive differences are M_(j+1)-V_j in unscaled subinterval
units, j=1,2,3. The payoff on a whole sequence is a maximum of affine
functions of these variables. Independent randomized rounding to
adjacent grid values, preserving clipped means, increases that payoff
in expectation. No random draws are used to compute the bound.

Let g_j be the best prefix score minus the best allowing label j next,
with g_0=0. Differences of these gaps are nonnegative. Adding an
independent row convolves the three negative gap increments with the
three new differences. If the three resulting cumulative scores are
A,B,C relative to the first quarter, the excess reward is
v=max(0,A,B,C). The new gaps are v-max(A,B,C), v-max(B,C), v-C
clipped above at the increase penalty. FFT convolution has sufficient
padding for all signed differences and gap increments. Multiply rewards
and penalties by sqrt(pi)/4, for one quarter and exponential observation.
The recursive equal-weight bounds take the minimum of all valid choices.

Refinement: for each quarter penalty, retain the value of every possible
incoming state on the rounded lattice. All three nonnegative integer gap
increments sum to at most the penalty cap. A reverse convolution performs
one Bellman step on the finite chain. The transition is stochastic, so
the maximum over these states of the difference between two consecutive
value tables bounds each future marginal reward by induction. Thus every
length n admits an affine upper bound a*n+b with this residual as slope
a and b the maximum excess of the computed prefix values over a*j. This
tightens the block relaxation at long lengths without a convergence or
stationarity assumption. For the equal-weight subproblems also use every
computed prefix and its certified affine extension. All interpolation
and comparison operations still use the same Brownian model.

For unequal coefficients c_i, write c_i as an integral of indicators of
c_i>=u. The subsequence at each u still has at most k-1 increases.
If its length is n, split into blocks of L and the final remainder.
Discarding cross-block penalties only increases the bound. Thus any
penalized table f_j gives a*n+b+(k-1)*penalty, with a=f_L/L and
b=max_{0<=j<L}(f_j-a*j). Also use the unconstrained a=1/sqrt(2)
and zero intercept. Choose one such line on each threshold interval
independently, keeping the slopes nondecreasing. The proxy avgN is
used only to choose valid lines. Integrating the linear terms yields
sum_i A(c_i), where A is the integral of the chosen slopes.

For a chain starting at i, each coefficient is multiplied by p_i at
the next pool and one new coefficient is added. Take F(c)=integral
A(t)/t from 0 to c. Since A is Lipschitz with constant B=1/sqrt(2),
 F(c)-F(p*c)>= (1-p)*A(c)-B*(1-p)^2*c/2.
Sum over the infinite geometric predecessor chains, weighting by
1-p_i. The left telescopes to sum_i F(b_i), and the similarly
weighted sum of all coefficients is exactly sum b_i. A is convex so
A(t)/t is nondecreasing. Integrate the primitive exactly on each cell. If A(c)=a*c-d,
then A(t)>=a*t-d throughout [p*c,c]. Integration gives the tighter
lower bound F(c)-F(p*c)>=(1-p)A(c)-d*(-log(p)-1+p).
Bound d/c by its maximum over left endpoints, and the ratio
-log(p)/(1-p)-1 by its value at the smallest probability. Sum by
the same telescoping identity as above. 
Only the first turn is needed for the centered comparison. Including
extra coefficients only raises the A upper bound. The negligible
geometric factor for repeated turns is added separately. Numerical
outward allowances are included; this is not interval arithmetic.
"""
import os,sys,json,time,math,hashlib
from pathlib import Path
import numpy as np
from numba import njit

@njit
def arr(m,b,p):
    n=len(m);R=np.zeros(n);V=R.copy();U=R.copy()
    l=p.max();x=b.max()/(1-l);y=(b.max()**2)/(1-l*l);z=max(0.,-m.min())/(1-l)
    for j in range(-90000,n):
        k=p[j-1];x=b[j]+k*x;y=b[j]**2+k*k*y;z=max(0.,k*z-m[j])
        if j>=0:R[j]=x;V[j]=y;U[j]=z
    return R,np.sqrt(V),U
from scipy.special import erfc
def pos(d):
    a=np.abs(d)
    Q=.5*erfc(a/np.sqrt(2))
    y=np.exp(-a*a/2)/np.sqrt(2*np.pi)
    return 4*Q*y-erfc(a)/np.sqrt(np.pi)-2*a*Q*Q+np.maximum(d,0.)
def kernel(c,lam,M):
    x=lam[...,None]/M*np.arange(M+1)
    h=lam/M
    gain=c[...,None]*pos(-x/c[...,None])
    y=(((x[...,None]-x[...,None,:])/c[...,None,None]))
    p=c[...,None,None]*pos(y)
    k=(p[...,:,:-1]-p[..., :,1:])/h[...,None,None]
    k=np.concatenate([np.ones_like(gain)[...,None],k,np.zeros_like(gain)[...,None]],axis=-1)
    t=-np.diff(k,axis=-1)
    assert t.min()>-1.e-8 and np.max(np.abs(t.sum(-1)-1))<1.e-8
    return gain,np.maximum(t,0)
from scipy.special import ndtr
from scipy.fft import rfftn,irfftn,next_fast_len
import numpy as np,time,math

def lattice(delta,L):
    from scipy.special import ndtr
    x=np.arange(L+1)*delta
    def phi(z):return np.exp(-z*z*.5)/np.sqrt(2*np.pi)
    m=2*(phi(x)-x*ndtr(-x))
    t=x[:,None]+x
    q=(1+t*t)*ndtr(-t)-t*phi(t)
    R=np.zeros((L+1,L+1))
    R[0,0]=-1;R[0,1]=1
    for i in range(1,L):R[i,i-1:i+2]=[1.,-2.,1.]
    R[-1,-2:]=[1.,-1.]
    R/=delta
    M=R@q@R.T
    M[0]+=R@m
    M[:,0]+=R@m
    M[0,0]+=1
    assert M.min()>-1.e-10 and abs(M.sum()-1)<1e-11
    return np.maximum(M,0.),m[-1]

def expand3(length,delta=.23,L=15,cap=23):
    M,tail=lattice(delta,L)
    vec=M.sum(axis=1)
    size=next_fast_len(2*L+cap+1)
    shape=(size,size,size)
    vals=np.arange(L+1)
    one=np.zeros(size);one[:L+1]=vec
    two=np.zeros(shape[:2]);two[:L+1,:L+1]=M[:,::-1]
    first=np.zeros(shape);first[:,:,0]=two
    second=np.zeros(shape);second[0,:,:]=two
    third=np.zeros(shape);third[:L+1,0,0]=vec[::-1];fourth=np.zeros(shape);fourth[0,0,:L+1]=vec
    density=rfftn(first)*rfftn(second)*rfftn(third)*rfftn(fourth)
    x,y,z=np.ogrid[:size,:size,:size]
    A=x-L-cap;B=A+y-L-cap;C=B+z-L-cap
    v2=np.maximum(B,C)
    v1=np.maximum(A,v2)
    v0=np.maximum(0,v1)
    h1=np.minimum(cap,v0-v1);h2=np.minimum(cap,v0-v2);h3=np.minimum(cap,v0-C)
    idx=((cap-h1)*size+(cap-h2+h1))*size+(cap-h3+h2)
    # Exact incoming states satisfy 0 <= sum of gaps <= cap.
    axis=np.arange(cap+1)
    u,v,w=np.meshgrid(axis,axis,axis,indexing='ij')
    take=(u+v+w<=cap)
    valid=(((cap-u)*size+cap-v)*size+cap-w)[take]
    assert valid[0]==(cap*size+cap)*size+cap
    cur=np.zeros(shape)
    seq=[0.]
    slope=1./np.sqrt(2.)
    mul=delta*np.sqrt(np.pi)/4
    step=(np.sqrt(2./np.pi)+tail*3.)*np.sqrt(np.pi)/4+1.e-7
    for t in range(1,length+1):
        y=v0+cur.ravel()[idx]
        nxt=irfftn(np.conj(density)*rfftn(y),shape)
        V=nxt.ravel()[valid]
        diff=V-cur.ravel()[valid]
        seq.append(t*step+mul*V[0])
        slope=step+np.max(diff)*mul+1.e-8
        if np.ptp(diff)*mul<2.e-8 or t>=100:
            seq.extend(seq[-1]+np.arange(1,length-t+1)*slope)
            break
        cur.ravel()[valid]=V
    seq=np.asarray(seq)
    assert len(seq)==length+1
    return seq,slope
def table(N,rows):
    l=np.geomspace(.001,4.,220)
    g,t=kernel(np.ones_like(l),l,35)
    vals=[(f,l) for f,y,l in rows]
    F=[0.]
    v=np.zeros_like(g)
    for n in range(1,N+1):
        k=np.arange(1,n+1)
        v=g+np.einsum('abc,ac->ab',t,v)
        base=n/2+(np.sqrt(2)-1)/2+np.sqrt(np.pi-2)/4*np.sum(1/np.sqrt(k[1:]))
        total=n/2+np.sqrt(np.pi)/2*np.min(v[:,0]+(k[:,None]-1)*l,axis=1)
        total=np.minimum(total,np.min([r[n]+(k-1)*u for r,u in vals],axis=0))
        base=min(base,vals[-1][0][n])
        ub=(np.sqrt(n)*np.array(F)+np.minimum(total,n/np.sqrt(2)))/np.sqrt(k)
        F.append(min(base,ub.min()))
        F[-1]+=1.e-8
    return np.array(F)

def envelope(x,a,unique,cnt,pmin):
    # A is convex and piecewise affine. On a cell, A(c)=s*c-d.
    # The same affine function minorizes A(pc) even across breakpoints.
    # The correction in the telescoping inequality is d*(-log p-1+p).
    # Max d/c on the cell is attained at the left end if nonzero.
    assert x[0]==0 and a.min()>=0 and np.min(np.diff(a))>=-1.e-13
    A=np.r_[0.,np.cumsum(a*np.diff(x))]
    d=a*x[:-1]-A[:-1]
    assert d.min()>=-1.e-10
    cap=np.max(np.maximum(d[1:],0)/x[1:-1])+1.e-10
    pcor=-math.log(pmin)/(1.-pmin)-1.
    correction=(pcor+1.e-10)*cap*(unique@cnt)
    F=A-np.r_[0.,0.,np.cumsum(d[1:]*np.log(x[2:]/x[1:-1]))]
    k=np.clip(np.searchsorted(x,unique)-1,0,len(a)-1)
    assert np.all(k>=1)
    total=(F[k]+a[k]*(unique-x[k])-d[k]*np.log(unique/x[k]))@cnt
    return total+correction+1.e-6

def coarse(b,p,S,U,m,unit,ff,l):
    unique,cnt=np.unique(b,return_counts=True)
    x=np.linspace(0,b.max(),8000)
    avgN=np.zeros(len(x)-1)
    W=np.sum(1.-p)
    for v,c in zip(unique,cnt):avgN+=c*np.maximum(0.,np.log(v/x[1:]))
    avgN/=W
    cuts=[(1./np.sqrt(2),0.,0.)]
    for (f,res),a in zip(ff,l):
        cuts.append((res,np.max(f-np.arange(len(f))*res),a))
        L=len(f)-1
        for size in (30,60,100,L):
            y=f[size]/size;z=np.max(f[:size]-np.arange(size)*y)
            cuts.append((y,z,a))
    slope,inter,lam=np.array(cuts).T
    base=np.sum(m+(1-p)*U)
    sig=(1-p)@S
    alpha=np.zeros_like(x)
    scores=[]
    for k in range(32,len(unit)):
        acts=np.argmin(slope[:,None]*avgN[:,None].T+(inter+(k-1)*lam)[:,None],axis=0)
        cost=W*np.diff(x)@(inter[acts]+(k-1)*lam[acts])
        a=slope[acts]
        assert np.min(np.diff(a))>=-1.e-12 and a.min()>=0. and a.max()<=1./np.sqrt(2)+1.e-12
        
        term=cost+envelope(x,a,unique,cnt,float(p.min()))
        scores.append((base+(1.+1.e-9)*(sig*unit[k-1]+term)/np.sqrt(k),k,term/b.sum()))
    return min(scores),scores[::8]
def bound(d,a):
    root=Path(os.environ['OR_ROOT']);sys.path.insert(0,str(root/'hard'))
    import brownian506 as model
    assert d['problem']=='P0506' and d['discount']==1 and all(model.structure(d,a).values())
    mu,var,alpha=model.moments(a)
    m=mu/model.Q;b=np.sqrt(var/model.Q);p=alpha/model.A
    assert len(m)>90001 and 0<p.min()<=p.max()<1. and p.max()**len(p)<1.e-15
    R,S,U=arr(m,b,p)
    N=185
    ms=np.r_[1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,36,39,42]
    delta=.121;L=33
    l=ms*delta*np.sqrt(np.pi)/4
    ff=[]
    for j in ms:
        f,r=expand3(N,delta,L,int(j))
        ff.append((f,r))
        print('penalty',j,'asymptotic envelope',r,flush=True)
    v=table(N,[(f,r,a)for (f,r),a in zip(ff,l)])
    best,rows=coarse(b,p,S,U,m,v,ff,l)
    return dict(upper_bound=float(best[0])+2.,optimal_policy_proved=True,global_optimum_proved=False,
                method='Integrated piecewise affine support and refined quarter-maximum FFT and integrated prefix pricing on the cycle',
                policy='Minimal causal full-cycle Brownian regulator',proof=__doc__,
                mesh=[N,L,8000],delta=delta,penalty_ticks=ms.tolist(),blocks=best[1],recursive_bounds=v.tolist(),numerical_padding=2.)

if __name__=='__main__':
    n,fi,fo,_=sys.argv[1:]
    assert n=='P0506-large'
    src=Path(fi);npz=src.with_name('data.npz')
    sha=[hashlib.sha256(p.read_bytes()).hexdigest() for p in (src,npz)]
    assert json.loads((Path(os.environ['OR_ROOT'])/'jobs.json').read_bytes())[n]['sha']==sha
    with np.load(npz,allow_pickle=False)as z:res=bound(json.loads(src.read_bytes()),dict(z))
    Path(fo).with_name('brownian_proof.json').write_text(json.dumps(res,allow_nan=False))
    for item in ('proof','recursive_bounds'):res.pop(item)
    res.update(replay=True,inputs=sha,instance_sha256=sha[0],case_key=n)
    Path(fo).write_text(json.dumps(res,allow_nan=False))
    print(n,res,flush=True)






