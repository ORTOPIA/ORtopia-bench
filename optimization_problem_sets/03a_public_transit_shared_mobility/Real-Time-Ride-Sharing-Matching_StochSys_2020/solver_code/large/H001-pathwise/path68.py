"""Pathwise policy replay and independent per-path maximization for P0019-large."""
import numpy as np
from numba import njit


def physical_step(q,h,ix,start,stop,theta,group,threshold):
    """Advance one type's common unit jump clock between exogenous events."""
    t=start.copy()
    while True:
        rate=theta*q;target=threshold[group,ix];fresh=h+rate*(stop-t);cross=(q>0)&(fresh>=target)
        if not np.any(cross):return q,fresh,ix
        t[cross]+=(target[cross]-h[cross])/rate[cross];h[cross]=target[cross];q[cross]-=1;ix[cross]+=1


def recommend(a,t,j,counts,params):
    # Inputs are restricted to the observed clock, class, public primitives and
    # current counts. The current latent patience and future clocks are unavailable.
    acc=np.sum((a['pickup'][j,:,None]<=a['patience'][None,None,:])*a['patience_probability'],axis=2)
    hold=np.asarray(params[:2]);terminal=max(0.,1.-(t+.5)/len(a['arrival_rate']))
    score=acc*a['weights'][j]-hold[None,:]*terminal/(1+counts)**float(params[2]);score=np.where(counts>0,score,-np.inf)
    choose=np.argmax(score,axis=1);return np.where(np.max(score,axis=1)>0,choose,-1).astype('i1')


def rollout(d,a,params,*,collect=False):
    D,K=d['depth'],d['roots'];q=a['initial_count'].copy();h=np.zeros((K,2));po=np.zeros((K,2),'i2');group=np.arange(K);previous=np.zeros(K);reward=np.zeros(K,'i2');chosen=[];accessible=0;competing=0
    for t in range(D):
        w=K<<t;off=w-K;sl=slice(off,off+w);stop=a['passenger_time'][sl];arrival=a['arrival_time'][sl];j=a['rider'][sl]
        for i in range(2):
            when=arrival[:,i];present=when>=0;mid=np.where(present,when,stop);th=a['poisson_threshold'][:,i,:];theta=a['theta'][i]
            q[:,i],h[:,i],po[:,i]=physical_step(q[:,i].copy(),h[:,i].copy(),po[:,i].copy(),previous,mid,theta,group,th)
            q[:,i]+=present
            q[:,i],h[:,i],po[:,i]=physical_step(q[:,i].copy(),h[:,i].copy(),po[:,i].copy(),mid,stop,theta,group,th)
        decision=recommend(a,t,j,q,params);accessible+=int(np.count_nonzero(q));competing+=int(np.count_nonzero((q>0).all(axis=1)))
        if collect:chosen.append(decision.copy())
        act=np.repeat(decision,2);rr=np.repeat(j,2);left=np.repeat(a['left_patience'][sl],2);left[1::2]=1-left[1::2]
        accepts=(act>=0)&(a['pickup'][rr,np.maximum(0,act)]<=a['patience'][left]);reward=np.repeat(reward,2);reward[accepts]+=a['weights'][rr[accepts],act[accepts]]
        if t+1<D:
            q=np.repeat(q,2,axis=0);q[np.flatnonzero(accepts),act[accepts]]-=1;h=np.repeat(h,2,axis=0);po=np.repeat(po,2,axis=0);previous=np.repeat(stop,2);group=np.repeat(group,2)
    return reward,np.concatenate(chosen) if collect else None,dict(eligible_recommendations=accessible,two_available_driver_types=competing)


def pack(a):
    c=a['rider']
    levels=a['left_patience'][:,None]^np.array([[0,1]])
    w=np.where(a['pickup'][c,None,:]<=a['patience'][levels][:,:,None],a['weights'][c,None,:],0)
    return a['passenger_time'],a['arrival_time'],a['theta'],a['poisson_threshold'],w

@njit
def jump(t,x,j,q,arrival,end,theta,z,margin):
    # Track jumps explicitly. Between scheduled events the hazard obeys
    # H'=theta*(total supply - services - N(H)), a nonexpansive flow.
    # Over <=34 intervals and <=18 jumps per type, H<60, times <17,
    # 0.12<=rate<=3.42 if positive. Rounding each (multiply, add) and
    # time-difference computation costs <1e-12 in exposure, including
    # jump-time inversion (post-jump rate / pre-jump rate <= 1).
    # Requiring a >1e-9 margin at every test exceeds the cumulative error.
    for part in range(2):
        if part==0 and arrival<0:continue
        stop=arrival if part==0 else end
        while q>0:
            trial=x+theta*q*(stop-t)
            margin[0]=min(margin[0],abs(trial-z[j]))
            if trial<z[j]:
                x=trial
                break
            t+=(z[j]-x)/(theta*q)
            x=z[j]
            q-=1
            j+=1
        t=stop
        if part==0:q+=1
    return x,j,q

@njit
def maximize(ids,low,high,T,A,th,Z,W):
    res=np.empty(len(ids),np.int16)
    trace=np.empty(len(ids),np.int64)
    m=np.empty((38,9),np.int64)
    hz=np.empty((38,2))
    tms=np.empty(18)
    arr=np.empty((17,2))
    gains=np.empty((17,2),np.int64)
    suff=np.empty(18,np.int64)
    suff[17]=0
    tms[0]=0.
    margin=np.ones(1)
    calls=0
    for il in range(len(ids)):
        r=ids[il]
        root=r>>17
        z0=Z[root,0];z1=Z[root,1]
        for t in range(16,-1,-1):
            node=(8<<t)-8+(r>>(17-t))
            bit=(r>>(16-t))&1
            gains[t,0]=W[node,bit,0];gains[t,1]=W[node,bit,1]
            suff[t]=suff[t+1]+max(gains[t,0],gains[t,1])
            tms[t+1]=T[node]
            arr[t,0]=A[node,0];arr[t,1]=A[node,1]
        top=1
        for c in range(9):m[0,c]=0
        m[0,2]=1;m[0,3]=1
        hz[0,0]=hz[0,1]=0.
        best=int(low[r]);code=-1
        while top>0 and best<high[r]:
            top-=1
            t=m[top,0];v=m[top,1]
            if suff[t]+v<=best:continue
            calls+=1
            x,j,q=jump(tms[t],hz[top,0],m[top,4],m[top,2],arr[t,0],tms[t+1],th[0],z0,margin)
            y,k,b=jump(tms[t],hz[top,1],m[top,5],m[top,3],arr[t,1],tms[t+1],th[1],z1,margin)
            g=gains[t,0] if q>0 else 0
            f=gains[t,1] if b>0 else 0
            prefix=m[top,6]
            if t==16:
                if v+max(g,f)>best:
                    best=v+max(g,f)
                    code=prefix|((0 if max(g,f)==0 else 1 if g>=f else 2)<<(2*t))
                continue
            for ch in range(3):
                pick=0 if ch==0 else ch if f>=g else 3-ch
                delta=0 if pick==0 else g if pick==1 else f
                if (pick and not delta) or v+delta+suff[t+1]<=best:continue
                m[top,0]=t+1;m[top,1]=v+delta
                m[top,2]=q-int(pick==1);m[top,3]=b-int(pick==2)
                m[top,4]=j;m[top,5]=k
                m[top,6]=prefix|(pick<<(2*t))
                hz[top,0]=x;hz[top,1]=y
                top+=1
        res[il]=best;trace[il]=code
    return res,trace,calls,margin


def replay_histories(a,args,code,upper):
    # Replay every independent maximizing schedule against the original
    # physical kernel. These schedules are witnesses for individual maxima
    # only. They do not define a common policy.
    T,A,th,Z,W=args
    for first in range(0,len(code),65536):
        leaves=np.arange(first,first+65536)
        root=leaves>>17
        q=a['initial_count'][root].copy()
        h=np.zeros_like(q,dtype=float)
        ix=np.zeros_like(q)
        reward=np.zeros(len(leaves),np.int16)
        previous=np.zeros(len(leaves))
        for t in range(17):
            bit=(leaves>>(16-t))&1
            node=(8<<t)-8+(leaves>>(17-t))
            end=T[node]
            choice=((code[leaves]>>(2*t))&3)-1
            assert np.all((-1<=choice)&(choice<=1))
            for i in range(2):
                mid=np.where(A[node,i]>=0,A[node,i],end)
                q[:,i],h[:,i],ix[:,i]=physical_step(q[:,i].copy(),h[:,i].copy(),ix[:,i].copy(),previous,mid,th[i],root,Z[:,i])
                q[:,i]+=A[node,i]>=0
                q[:,i],h[:,i],ix[:,i]=physical_step(q[:,i].copy(),h[:,i].copy(),ix[:,i].copy(),mid,end,th[i],root,Z[:,i])
                serve=choice==i
                assert np.all(q[serve,i]>0)
                cls=a['rider'][node]
                level=a['patience'][a['left_patience'][node]^bit]
                gain=np.where(serve & (a['pickup'][cls,i]<=level),a['weights'][cls,i],0)
                q[:,i]-=gain>0
                reward+=gain
            previous=end
        assert np.array_equal(reward,upper[leaves])


def solve(d,a):
    params=[4.,4.,1.]
    lo,act,_=rollout(d,a,params,collect=True)
    args=pack(a)
    ids=np.arange(len(lo))
    upper,code,n,margin=maximize(ids,lo,np.full(len(lo),200),*args)
    assert np.all(lo<=upper) and margin[0]>1.e-9
    assert np.array_equal(code<0,upper==lo)
    # Equal components have the independent common-policy replay above.
    for t in range(17):
        equal=ids[upper==lo]
        if t==0:code[equal]=0
        node=(8<<t)-8+(equal>>(17-t))
        code[equal]|=(act[node].astype(np.int64)+1)<<(2*t)
    replay_histories(a,args,code,upper)
    return lo,upper
