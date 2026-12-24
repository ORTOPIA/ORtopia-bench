"""Diversify route sets by destroying and rebuilding individual routes under LP request prices."""
from improve161 import *
@njit(cache=True)
def diversify(init,D,price,seed,iters):
    np.random.seed(seed)
    early=np.empty(W);late=np.empty(W);load=np.empty(W,dtype=np.int64)
    out=np.zeros((len(init)*iters,40),dtype=np.int16)
    cnt=0
    for k in range(len(init)):
        m=init[k,0];seq=np.full(W,N,dtype=np.int64)
        seq[1:m+1]=init[k,1:m+1]
        for step in range(iters):
            if step%30==0:
                m=init[k,0];seq[:]=N;seq[1:m+1]=init[k,1:m+1]
            shadow=price*(.75+.5*np.random.random())
            old=score(seq,m,envelope(seq,m,early,late,load))
            for p in range(1,m+1):
                if seq[p]<n:old-=shadow[seq[p]]
            work=seq.copy();mm=m
            count=np.random.randint(1,5)
            pivot=np.random.randint(1,m+1)
            for d in range(min(count,m//2-1)):
                pos=min(mm,pivot) if np.random.random()<.6 else np.random.randint(1,mm+1)
                x=work[pos]%n
                mm=drop(work,mm,x)
            state=np.zeros(n,dtype=np.uint8)
            for p in range(1,mm+1):
                if work[p]<n:state[work[p]]=1
            ret=polish(work,mm,early,late,load,D)
            for d in range(8):
                if mm>=36:break
                x0=-1;pick=-1;deliver=-1;highest=0.
                mu=.36 if d>=count else .3+np.random.random()*1.6
                noise=.04 if d>=count else np.random.random()*4
                for x in range(n):
                    if state[x]:continue
                    t,p1,p2=insert(work,mm,early,late,load,x,D)
                    if p1<0:continue
                    v=profit[x]-shadow[x]-mu*(t-ret)+noise*np.random.random()
                    if v>highest:x0=x;pick=p1;deliver=p2;highest=v
                if x0<0:
                    if d<count:continue
                    break
                add(work,mm,x0,pick,deliver);mm+=2;state[x0]=1
                ret=envelope(work,mm,early,late,load)
            ret=polish(work,mm,early,late,load,D)
            value=score(work,mm,ret)
            for p in range(1,mm+1):
                if work[p]<n:value-=shadow[work[p]]
            if value>=old-5:
                out[cnt,0]=mm;out[cnt,1:mm+1]=work[1:mm+1];cnt+=1
            if value>old or np.random.random()<np.exp((value-old)/2.5):
                seq=work;m=mm
    return out[:cnt]

