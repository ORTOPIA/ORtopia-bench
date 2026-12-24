"""P0506-real, nonpreemptive causal service, finite r=1 and empty initially.

Pool all arrivals in FIFO order at multiples of 1/grid second. If both servers
are free, route a PS head to dedicated server 1 and an NE head to shared 0.
A lone shared server takes any next head. A lone dedicated server takes PS
only and can bypass up to B NE jobs at the head of the waiting queue. If another NE
blocks the head, wait until 0 becomes free. Shared server always serves the
bypassed NE when available. No service
duration is observed until completion. Only batch counts and the next
customer type need be examined. Service durations in slots are integral.

At a decision epoch with i free let F[i,b,k,n] be expected discounted service
completion credits still to earn from n iid waiting customers after any bypassed NE; the other
server completes its current assignment in k slots. k=0 means both free.
The duration k is only an integration variable, not used by the policy
except to distinguish a busy server. Each job's completion credit is
counted immediately on assignment as exp(-discount * service duration),
relative to that assignment time. This leaves the still busy server's job
out of future credit. The unknown waiting labels remain iid because FIFO
never looks past the first unassignable label after accounting for the
bypassed NE jobs, tracked explicitly through their count b. Conditioning on the service
duration s, the next decision is min(s,k) slots later, with one server
idle, the other residual |s-k|, and independent Poisson arrivals. For s<k
convolve p(s) * discount(s) * Poisson(s,j) against F[i,b',k-s,n'+j]. For
s>=k cross-correlate p(s) against F[1-i,b',s-k,n'+j] then apply discounted
Poisson(k,j), where b',n' are counts after assignment and before arrivals. At a blocked NE, wait k slots then use the specific
both-free continuation starting with B+1 known NE jobs. Empty states wait one slot, with
a geometric sum at both free.

Only the first m assignments receive credit. Discard future credits on exit
from the queue box. Omitted credits are nonnegative; the result lower bounds
total discounted departures of this policy. Holding cost therefore does not
exceed arrival_rate/discount**2 - counted_credit/discount. Numerical FFT
with zero padding, and outward safety margin. No stochastic simulation.
"""
import os
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','NUMBA_NUM_THREADS'):os.environ[k]='1'
import sys, json, math, hashlib
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.fft import rfft,irfft,rfftn,irfftn,next_fast_len
from scipy.signal import lfilter


def bound(c,times,N=43,iters=145,tol=1.e-10,B=6,grid=2):
    for rows,obs in zip(times,c['selected_server_class_service_moments']):
        for law,stats in zip(rows,obs):
            assert [len(law),sum(law),sum(x*x for x in law)]==stats
            assert not law or (min(law)>0 and all(isinstance(x,int)for x in law))
    assert c['finite_index_r']==1 and c['holding_costs']==['1','1']
    assert c['activities_class_server']==[[0,0],[1,0],[0,1]]
    p,b=[float(F(x))for x in c['arrival_rates']];a=float(F(c['discount_per_minute']))
    r=p+b;u=p/r;w=b/r
    P,LB,S=times[0][0],times[0][1],times[1][0]
    K=max(max(P),max(LB),max(S))*grid
    t=np.arange(K+1)/(60.*grid)
    phi=np.exp(-a*t)
    lam=r*t
    law=np.ones((K+1,N+1))
    law[:,1:]=np.cumprod(lam[:,None]/np.arange(1,N+1),axis=1)
    law*=np.exp(-lam[:,None]-a*t[:,None])
    M=next_fast_len(2*N+1,real=True)
    L=next_fast_len(2*K+1,real=True)
    def mass(v):return np.bincount(np.array(v)*grid,minlength=K+1)/len(v)
    ps,ne,ds=map(mass,(P,LB,S))
    p0=u*ps+w*ne
    def ready(q):
        kernel=rfftn(q[:,None]*law,s=(L,M))
        corr=rfft(q,L)
        return q@phi,kernel,corr
    shared=ready(p0);ded=ready(ds);known=ready(ne)
    Q=rfft(law,M,axis=1)
    def assign(C,X,Y):
        credit,kernel,corr=C
        # X[0] excluded for strict s<k.
        x=X[:,::-1].copy();x[0]=0
        left=irfftn(kernel*rfftn(x,s=(L,M)),s=(L,M))[:K+1,:N+1][:,::-1]
        right=irfft(corr[:,None]*rfft(Y,L,axis=0).conj(),L,axis=0)[:K+1]
        delayed=irfft(rfft(right[:,::-1],M,axis=1)*Q,M,axis=1)[:,:N+1][:,::-1]
        return credit+left+delayed
    def empty(X,begin=True):
        base=X[:,1:]@law[1,1:]
        if begin:X[0,0]=base[0]/(1-law[1,0])
        X[1:,0]=lfilter([1.],[1.,-law[1,0]],base[:-1],zi=[law[1,0]*X[0,0]])[0]
    assert B>=1 and grid>=1 and int(grid)==grid
    x=np.zeros((B+1,K+1,N+1));y=np.zeros_like(x)
    hist=[]
    for it in range(1,iters+1):
        X=np.zeros_like(x);Y=np.zeros_like(y)
        # k>0 and shared free. Serve a pending NE first. If none has
        # been bypassed, the next type is distributed as a fresh label.
        X[0,:,1:]=assign(shared,x[0],y[0])[:,:N]
        for j in range(1,B+1):
            X[j]=assign(known,x[j-1],y[j-1])
        # b=B, a further NE is waiting at the head. Wait k, serve NE
        # on 0, then exactly B NE customers still wait at the head.
        z=ne@phi+ne@y[B,:,:N]
        block=irfft(rfft(z[::-1],M)*Q,M,axis=1)[:,:N][:,::-1]
        for j in range(B,-1,-1):
            # k>0 and dedicated free. On seeing NE: at the cap wait,
            # otherwise move that customer to the explicit NE prefix.
            H=assign(ded,y[j],x[j])
            Y[j,:,1:]=u*H[:,:N]+w*(block if j==B else Y[j+1,:,:N])
            if j>0:
                Y[j,0]=X[j,0]
                empty(Y[j],False)
            else:
                X[j,0]=Y[j,0]
                empty(X[j]);empty(Y[j])
        assert np.all(X>=x-1e-9) and np.all(Y>=y-1e-9)
        assert X.max()<N+B+r/a+2 and Y.max()<N+B+r/a+2
        x,y=X,Y
        hist.append(r/a**2-x[0,0,0]/a)
        if it%10==0:print(it,hist[-1],flush=True)
        if it>2 and hist[-2]-hist[-1]<tol:break
    return dict(upper_bound=float(hist[-1]+.0001),policy='Half-second shared FIFO, nonpreemptive, bounded NE bypass',
        method='Deterministic Poisson service-epoch recursion with conservative truncation',delayed_arrival_grid_seconds=1/grid,NE_bypass_cap=B,
        max_assignments=it,queue_cap=N,discounted_departures=float(x[0,0,0]),numerical_padding=.0001,proof=__doc__)

def run(E):
    n=E['n'];assert n=='P0506-real'
    root=Path(os.environ.get('OR_ROOT','../src'))
    f=root/'real/archive/P0506/times.json'
    r=bound(E['d'],json.loads(f.read_bytes()))
    r['service_sample_sha256']=hashlib.sha256(f.read_bytes()).hexdigest()
    return r

if __name__=='__main__':
    n,fi,fo,_=sys.argv[1:]
    src=Path(fi);sha=hashlib.sha256(src.read_bytes()).hexdigest()
    jobs=Path(os.environ.get('OR_ROOT','../src'))/'jobs.json'
    if jobs.exists():assert json.loads(jobs.read_bytes())[n]['sha']==[sha,None]
    r=run(dict(n=n,d=json.loads(src.read_bytes())))
    r.update(instance_sha256=sha,case_key=n)
    Path(fo).write_text(json.dumps(r,allow_nan=False))
    print(n,r['upper_bound'],flush=True)

