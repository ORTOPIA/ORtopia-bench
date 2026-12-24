import numpy as np
from numba import njit

@njit(cache=True)
def chains(f,s,a,lag,sites):
    n=len(f)
    mate=np.full(n,-1,np.int32)
    nxt=np.full(n,-1,np.int32)
    head=np.arange(n,dtype=np.int32)
    sibling=np.full(n,-1,np.int32)
    first=np.full(sites+1,-1,np.int32)
    last=first.copy()
    batch=0
    t=0
    for i in range(n):
        if not f[i]&32:
            batch=i
        if f[i]&9==1:
            orig=i-np.int64(lag[t])
            t+=1
            assert 0<=orig<batch and f[orig]&17==0 and mate[orig]<0
            mate[i]=orig
            mate[orig]=i
        if not f[i]&4:
            continue
        u=s[i]
        assert u>0
        h=last[u]
        if h<batch:
            if h>=0: nxt[h]=i
            else: first[u]=i
            last[u]=i
        else:
            assert a[h]==a[i]
            head[i]=h
            sibling[i]=sibling[h]
            sibling[h]=i
    assert len(lag)==t
    for i in range(n):
        if f[i]&17==0: assert mate[i]>=0
    return mate,nxt,head,sibling,first

@njit(cache=True,inline='always')
def push(heap,queued,nh,item,token):
    if queued[item]==token: return nh
    queued[item]=token
    i=nh
    while i:
        j=(i-1)//2
        if heap[j]<=item: break
        heap[i]=heap[j]
        i=j
    heap[i]=item
    return nh+1

@njit(cache=True,inline='always')
def pop(heap,nh):
    item=heap[0]
    i=0
    nh-=1
    last=heap[nh]
    while 2*i+1<nh:
        j=2*i+1
        if j+1<nh and heap[j+1]<heap[j]: j+=1
        if last<=heap[j]: break
        heap[i]=heap[j]
        i=j
    heap[i]=last
    return item,nh
