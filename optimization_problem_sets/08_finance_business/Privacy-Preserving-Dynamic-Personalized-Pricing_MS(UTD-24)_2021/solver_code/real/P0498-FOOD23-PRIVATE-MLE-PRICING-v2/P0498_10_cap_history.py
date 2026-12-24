"""Optimistic calendar envelope under PrivateCov and PrivateMLE signals."""
from common import *
import uuid
from collections import defaultdict,Counter
from scipy.ndimage import maximum_filter1d
import numpy as np
d=read(CASE/'public/instance.json')
par=d['algorithm'];N=d['evaluation_paths'];cs=d['contexts'];T=len(cs)
rng=np.random.Generator(np.random.PCG64(par['diagnostic_seed']))
K=math.ceil(math.log2(T));dc=par['delta1']/(2*K)
ec=par['eps1']/(2*K*math.log(1/dc))
sigma=math.sqrt(2*math.log(1.25/dc))/ec
limit=par['D_infty'];a=par['delta2']/(2*limit)
e=par['eps2']/(2*math.sqrt(2*limit*math.log(1/a)))
r=max(par['rho'],2*par['K']*par['G']/e)
nu=(par['BY']+1)*par['G']*math.sqrt(8*math.log(2/a)+4*e)/e
first=rng.random(N)*400
draws=rng.random((T,N))
cov=rng.standard_normal((T-1,N))*sigma
noise=rng.standard_normal((limit,N))*nu
mag=d['regime_magnitude']
p=np.arange(401)
b={}
def f(c,z):return 1/(1+np.exp(-b[c]-(1 if c=='late' else -1)*z))
for c,h in d['histograms'].items():
    rate=np.array([sum(n for x,n in h.items() if x!='refuse' and int(x)>=q)/sum(h.values())for q in p])
    B=np.cosh(mag)*(1-2*rate)
    with np.errstate(divide='ignore'):
        b[c]=np.log(2*rate/(np.sqrt(B*B+4*rate*(1-rate))+B))
    # Certify that min(1,...) never clips, hence the common bonus does not change argmax.
    assert np.max(p*f(c,2 if c=='late'else -2)/400)+par['gamma']/math.sqrt(par['rho'])<.999
reg=np.repeat([-mag,mag],N//2)
initial=np.sum(first/(1+np.exp(-b[cs[0]][np.ceil(first).astype(int)]-(1 if cs[0]=='late' else -1)*reg)))

from statistics import NormalDist

m=d['bins']
cuts=np.array([NormalDist().inv_cdf(i/m)*nu/r for i in range(1,m)])
edges=np.r_[-2.,cuts,2.]
# For each past position precompute the endpoint of each attainable binary response class.
# The four potential extremal residuals are 1-E(low price), 1-E(last success),
# -E(first failure), and -E(highest price). There is no need to know past controls.
truth=np.zeros((T,N),dtype=np.int16)
last=np.empty((T,N))
nxt=np.empty((T,N))
feat=np.array([-1 if c=='early'else 1 for c in cs])
for t,c in enumerate(cs):
    for si,z in enumerate((-mag,mag)):
        J=slice(si*(N//2),(si+1)*(N//2))
        truth[t,J]=np.searchsorted(-f(c,z)[1:],-draws[t,J],side='left')
    last[t]=b[c][np.maximum(1,truth[t])]
    nxt[t]=b[c][np.minimum(400,truth[t]+1)]
first_y=draws[0]<1/(1+np.exp(-b[cs[0]][np.ceil(first).astype(int)]-feat[0]*reg))
top=np.array([b[c][1]for c in cs])[:,None]
bot=np.array([b[c][-1]for c in cs])[:,None]
def extrema(I,t,loc,upper):
    # Evaluate the upper or lower score envelope at one theta per trajectory.
    sign=feat[:t,None]
    prior=sign*loc
    choose=(sign==1) if upper else (sign==-1)
    success=truth[:t,I]>0
    failure=truth[:t,I]<400
    offset=np.where(choose,np.where(success,last[:t,I],bot[:t]),np.where(failure,nxt[:t,I],top[:t]))
    outcome=np.where(choose,success,~failure)
    offset[0]=b[cs[0]][np.ceil(first[I]).astype(int)]
    outcome[0]=first_y[I]
    probability=1/(1+np.exp(-offset-prior))
    return (sign*(outcome-probability)).sum(axis=0)

# Preserve the union of possible UCB-maximizing prices over every contiguous
# range of fitted bins. A wider range is harmless, a narrower one would alter
# the outer bound. Arrays are indexed [first_bin,last_bin,cap_in_cents-1].
action_envelope={}
history_a=np.zeros((T,N),dtype=np.int16)
history_h=np.zeros_like(history_a)
stable=np.ones((T,N),dtype=bool)

def trajectory_enclosure(I,t,lo,hi,w):
    # At a refit the residual f*(y-sigmoid(b[p]+f*theta)) is decreasing
    # in theta. Clamp its two endpoints over all historical cap sequences.
    # Between refits the same bin is used and consecutive caps differ by
    # at most move_cents. At a refit we may relax that cap constraint.
    # Maximizations for different paths are independent upper relaxations.
    if t<=1:return lo,hi
    grouped=np.r_[lo,hi]
    width=len(I)
    u=np.r_[np.ones(width),-np.ones(width)]
    index=np.r_[I,I]
    start=u*feat[0]*(first_y[index]-1/(1+np.exp(-prior[0,index]-feat[0]*grouped)))
    path=start[:,None]
    for j in range(1,t):
        if j>1:
            same=stable[j,index]
            rel=maximum_filter1d(path,1+2*d['move_cents'],axis=1,mode='nearest')
            if not np.all(same):rel[~same]=np.max(path[~same],axis=1)[:,None]
            path=rel
        c=cs[j]
        low,high=action_envelope[c]
        a=history_a[j,index]
        h=history_h[j,index]
        qlow=low[a,h]
        qhigh=high[a,h]
        # On each response class y-prob(p) increases in price p.
        # Every success has nonnegative residual, every failure nonpositive.
        cut=truth[j,index,None]
        sign=u[:,None]*feat[j]
        qpos=np.where(qlow<=cut,np.minimum(qhigh,cut),qhigh)
        qneg=np.where(qhigh>cut,np.maximum(qlow,cut+1),qlow)
        price=np.where(sign>0,qpos,qneg)
        path=path+sign*((price<=cut)-1/(1+np.exp(-b[c][price]-feat[j]*grouped[:,None])))
    ceiling=path.max(axis=1)
    nlo=np.maximum(lo,np.clip((-ceiling[width:]-w-1e-7)/r,-2,2))
    nhi=np.minimum(hi,np.clip((ceiling[:width]-w+1e-7)/r,-2,2))
    assert np.all(nlo<=nhi+1e-9)
    return nlo,nhi

def ucbenvelope(c):
    lower_action=np.empty((m,400),dtype=np.int16)
    upper_action=np.empty_like(lower_action)
    # Common reward bonus cancels. Write t=exp(-phi*theta), W=exp(-b).
    # Winner p satisfies (p-q) + (p W[q] - q W[p]) t >= 0 for every q.
    coeff=np.exp(-b[c])
    R=np.zeros((2,m,400))
    pexp=np.exp((1 if c=='early' else -1)*edges)
    minimum=np.minimum(pexp[:-1],pexp[1:])
    maximum=np.maximum(pexp[:-1],pexp[1:])
    truth=np.array([p*f(c,z) for z in (-mag,mag)])
    for cap in range(1,401):
        K=np.arange(max(1,cap-d['width']),cap+1)
        K=K[np.isfinite(coeff[K])]
        v=coeff[K]
        mat=K[:,None]*v[None,:]-K[None,:]*v[:,None]
        offset=K[None,:]-K[:,None]-1e-7
        with np.errstate(divide='ignore'):
            lo=np.where(mat>0,offset/mat,np.where((mat==0)&(offset>0),np.inf,-np.inf)).max(axis=1)
            hi=np.where(mat<0,offset/mat,np.inf).min(axis=1)
        allowed=np.maximum(minimum[:,None],lo)<=np.minimum(maximum[:,None],hi)+1e-10
        assert np.all(allowed.any(axis=1))
        lower_action[:,cap-1]=np.where(allowed,K,401).min(axis=1)
        upper_action[:,cap-1]=np.where(allowed,K,0).max(axis=1)
        for k in (0,1):
            R[k,:,cap-1]=np.where(allowed,truth[k,K],0.).max(axis=1)
    minima=np.empty((m,m,400),dtype=np.int16)
    maxima=np.empty_like(minima)
    for j in range(m):
        minima[j,j:]=np.minimum.accumulate(lower_action[j:],axis=0)
        maxima[j,j:]=np.maximum.accumulate(upper_action[j:],axis=0)
    action_envelope[c]=(minima,maxima)
    return R
utilities={c:ucbenvelope(c)for c in b}
def penalized(c,lam):
    # Opposite-context adjacent opportunities with unchanged fitted parameter.
    # In each high-regime segment the signed cap difference is at most 20.
    f=1 if c=='late' else -1
    Y=np.empty((4,m,400))
    Y[0]=utilities[c][0]
    for j in range(3):Y[1+j]=utilities[c][1]+lam*j*(10-f*p[1:])
    return np.stack([maximum_filter1d(Y,1+2*q*d['bin_cents'],axis=2,mode='nearest')for q in range(41)])
def fill(groups,T,m,mode):
    W=np.zeros((m,400))
    for a,h,s,n in groups:
        j=(a+h+mode)//2
        ids=np.arange(a,h+1)
        W[j]+=np.maximum(0,T[np.minimum(40,np.abs(ids-j)),s,ids].max(axis=0))*n
    return W
# The best posted price is nondecreasing in both the cap and signed fitted index.
# Every action belongs to the interval bracketed by the two extreme caps and indices.
tree=np.zeros((K,N))
acc=np.full(N,par['rho'],float)
calls=np.zeros(N,dtype=int)
lower=np.zeros(N)
upper=np.zeros(N)
groups_by_t=[]
truth_checks=[]
X=np.array(incumbent()["decisions"]).reshape(T-1,m)
actual=np.zeros(N);prior=np.empty((T,N));yscore=np.zeros(N);charged=np.zeros(N,dtype=int)
prior[0]=b[cs[0]][np.ceil(first).astype(int)]
yscore+=feat[0]*first_y
score_init=initial
pairwise=[]
expected_active=None
for t in range(1,T):
    u=(t&-t).bit_length()-1
    tree[:u]=0
    tree[u]=cov[t-1]
    A=t+par['rho']+tree.sum(axis=0)
    idx=np.flatnonzero((A>2*acc)&(calls<limit))
    if expected_active is not None:
        observed=np.ones(N,dtype=bool)
        observed[idx]=False
        assert np.array_equal(observed,expected_active),'refit accounting'
    if idx.size:
        w=noise[calls[idx],idx]
        lo=np.clip((-w-t)/r,-2,2)
        hi=np.clip((-w+t)/r,-2,2)
        for _ in range(4):
            lo,hi=np.clip((extrema(idx,t,hi,False)-w)/r,-2,2),np.clip((extrema(idx,t,lo,True)-w)/r,-2,2)
        for block in range(0,len(idx),256):
            if remaining()<480:break
            pos=slice(block,block+256)
            lo[pos],hi[pos]=trajectory_enclosure(idx[pos],t,lo[pos],hi[pos],w[pos])
        assert np.all(lo<=hi+1e-9)
        low=np.full(len(idx),-2.)
        high=np.full(len(idx),2.)
        sign=feat[:t,None];intercepts=prior[:t,idx]
        for _ in range(46):
            mid=(low+high)/2
            score=(sign/(1+np.exp(-intercepts-sign*mid))).sum(axis=0)+r*mid+w-yscore[idx]
            low=np.where(score<0,mid,low)
            high=np.where(score>=0,mid,high)
        actual[idx]=(low+high)/2
        lower[idx]=lo;upper[idx]=hi
        calls[idx]+=1;acc[idx]=A[idx]
    a=np.searchsorted(cuts,lower-1e-8)
    h=np.searchsorted(cuts,upper+1e-8)
    a[calls==0]=m//2
    h[calls==0]=m//2
    history_a[t]=a
    history_h[t]=h
    stable[t,idx]=False
    assert np.all(actual>=lower-1e-8)and np.all(actual<=upper+1e-8)
    jactual=np.searchsorted(cuts,actual,side='right')
    assert np.all(a<=jactual)and np.all(h>=jactual)
    topx=X[t-1,jactual]
    c=cs[t]
    tbest=np.zeros(N)
    pbest=topx.copy()
    for bdx in range(57):
        z=np.maximum(1,topx-bdx)
        trial=z/(1+np.exp(-b[c][z]-feat[t]*actual))
        pbest=np.where(trial>tbest,z,pbest)
        tbest=np.maximum(tbest,trial)
    prior[t]=b[c][pbest]
    prob=1/(1+np.exp(-prior[t]-feat[t]*reg))
    yscore+=feat[t]*(draws[t]<prob)
    score_init+=np.sum(prob*pbest)
    if t>1 and cs[t-1]!=cs[t]:assert np.all(np.abs(topx[observed]-lastcap[observed])<=20)
    lastcap=topx
    degree=np.zeros(N,dtype=np.int16)
    if t>1 and cs[t-1]!=cs[t]:
        degree+=1
        degree[idx]-=1
    if t<T-1:
        j=t+1
        z=(j&-j).bit_length()-1
        nextA=t+1+par['rho']+tree[z+1:].sum(axis=0)+cov[t]
        # Require strict margin if floating point reorganizes the sum.
        expected_active=((nextA<2*acc-1.e-8)|(calls>=limit))
        if cs[t+1]!=cs[t]:degree+=expected_active
    charged+=degree*feat[t]
    g=a*(4*m)+4*h+(1+degree)*(reg>0)
    keys,freq=np.unique(g,return_counts=True)
    groups=np.column_stack((keys//(4*m),(keys//4)%m,keys%4,freq))
    groups_by_t.append(groups)
def dp(Z,step):
    V=Z[0]
    for i in range(1,len(Z)):V=maximum_filter1d(V,1+2*step,axis=1,mode='nearest')+Z[i]
    return V.max(axis=1).sum()

assert np.all(charged==0)
assert abs(score_init/N-gapinfo()['value'])<1e-6
print('independent private replay',score_init/N,gapinfo()['value'])
record('private_replay_stress',steps=N*(T-1),alternative_score=score_init/N,cap_slabs_verified=True,balanced=True)
# Split each rounded local payoff into two integer terms. Every eligible
# policy obeys both chains simultaneously. Independent calendar and bin
# optimizers give a valid upper bound for *any* split, including intermediate
# message updates. The multipliers only choose a split, never certify a gap.
def messages(Z,step):
    assert Z.dtype==np.int64 and int(np.abs(Z).max())*len(Z)<2**51
    w=1+2*step
    F=np.empty_like(Z)
    F[0]=Z[0]
    for i in range(1,len(Z)):
        F[i]=maximum_filter1d(F[i-1],w,axis=1,mode='nearest')+Z[i]
    peak=F[-1].max(axis=1)
    future=np.zeros_like(Z[0])
    for i in range(len(Z)-1,-1,-1):
        F[i]+=future
        future=maximum_filter1d(future+Z[i],w,axis=1,mode='nearest')
    F-=peak[None,:,None]
    assert F.max()==0 and np.all(F.max(axis=2)==0)
    return int(peak.sum()),F

def optimize_calendar(table,lam,rounds):
    scale=10000
    target=np.ceil((table+1e-6)*scale).astype(np.int64)
    assert np.isfinite(table).all()
    C=target//2
    best=math.inf
    candidate=None
    tag='upper sum of separate calendar and bin maximizers after integer payoff splitting; cap-consistent refit residuals'
    for it in range(rounds):
        if remaining()<40:break
        x,U=messages(C,d['move_cents'])
        y,V=messages((target-C).transpose(1,0,2),d['bin_cents'])
        est=(initial+(x+y)/scale)/N+1.e-6
        if est<best:
            best=est
            if est<gapinfo()['other']:
                candidate=(est,it,x,y,C.copy())
        # Relaxed updates of max-marginal differences. Center per node to
        # avoid transferring a constant from one subproblem to the other.
        D=V.transpose(1,0,2)-U
        D-=(D.max(axis=2)+D.min(axis=2))[:,:,None]//2
        C+=np.rint(D/(max(12.,max(C.shape[:2])*.6) if it<12 else max(C.shape[:2])*1.5)).astype(np.int64)
    if candidate is not None and remaining()>5:
        est,it,x,y,witness=candidate
        path=OUT/('price-split-'+str(uuid.uuid4())+'.npy')
        np.save(path,witness)
        bound(est,'UCB-split-calendar-DP',tag,dict(temporal_price=lam,scale=scale,
              calendar=x,spatial=y,initial=initial,round=it,split_file=path.name,
              split_sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
        print('lifted',lam,it,est,remaining(),flush=True)
    return best

trial=None
for lam in [.0182,.015,.0215,.011,.025]:
    if remaining()<100:break
    lookup={c:penalized(c,lam)for c in b}
    tab=np.empty((T-1,m,400))
    for t in range(1,T):tab[t-1]=fill(groups_by_t[t-1],lookup[cs[t]],m,1)
    del lookup
    t=dp(tab,d['move_cents'])
    s=dp(tab.transpose(1,0,2),d['bin_cents'])
    result=(initial+min(t,s))/N
    print('history envelope',lam,result,remaining(),flush=True)
    bound(result+1.e-6,'UCB-history-DP','Re-fit residual envelopes over calendar-consistent caps, followed by temporal and spatial DP upper bounds.',
        dict(temporal_price=lam,time_bound=(initial+t)/N,space_bound=(initial+s)/N))
    a=optimize_calendar(tab,lam,25)
    if trial is None or min(a,result)<trial[0]:trial=(min(a,result),lam,tab)
if trial is not None and remaining()>80:
    optimize_calendar(trial[2],trial[1],140)
