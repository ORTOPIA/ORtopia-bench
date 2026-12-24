"""Resource-feasible tail repair for proposed P0094 trip sets.

Keep a work-conserving prefix at the release-time frontier. After every trip
is available, interleave two lists ordered by last departure, one per unloading
duration. The search keeps only one feasible suffix for each pair of list
positions. This restriction is heuristic, never a proof of infeasibility.
"""
from core import *
from optimize import reverse
from block_mip import schedule_all

@njit(cache=False)
def tail_interleave(mat,back,mode):
    m=len(mat)
    slots=np.full(m,-1,dtype=np.int64)
    flip=np.zeros(m,dtype=np.int64)
    avail=np.empty(m,dtype=np.int64)
    last=np.empty(m,dtype=np.int64)
    h=np.empty(m,dtype=np.int64)
    key=np.empty(m,dtype=np.int64)
    maxavail=0;maxh=0
    for i in range(m):
        u=mat[i];v=back[i]
        if u[3]<2 or u[3]>3:return False,slots,flip
        if u[0]>506 and v[0]>506:return False,slots,flip
        avail[i]=min(u[0],v[0])
        use_back=u[0]>506 or (v[0]<=506 and (u[1]<v[1] or (u[1]==v[1] and v[0]<u[0])))
        if use_back:
            flip[i]=1;best=v
        else:best=u
        h[i]=best[2];last[i]=best[1]
        key[i]=last[i]+mode*(3-u[3])
        maxavail=max(maxavail,best[0]);maxh=max(maxh,h[i])
    order=np.argsort(key)
    # Earliest-deadline prefix. A trip selected on its earlier orientation can
    # be flipped back when the later release would still fit.
    t=0;remaining=m
    while t<maxavail and remaining>0:
        select=-1;nextrelease=1000
        for i in order:
            if slots[i]>=0:continue
            if avail[i]<=t:
                select=i;break
            nextrelease=min(nextrelease,avail[i])
        if select<0:
            if nextrelease>506:return False,slots,flip
            t=nextrelease
            continue
        i=select
        if (back[i,0] if flip[i] else mat[i,0])>t:
            flip[i]=1-flip[i]
        slots[i]=t;t+=mat[i,3];remaining-=1
    if t>506:return False,slots,flip
    # Within each list this order is by nondecreasing D, including ties.
    lo=np.empty(m,dtype=np.int64);hi=np.empty(m,dtype=np.int64)
    p=0;q=0
    for i in order:
        if slots[i]>=0:continue
        if mat[i,3]==2:lo[p]=i;p+=1
        else:hi[q]=i;q+=1
    end=t+2*p+3*q
    if end>506:return False,slots,flip
    # d2[T] and d3[T] count jobs whose latest departure is strictly before
    # time 6*T. Such a job not yet unloaded contributes to concurrent vehicles.
    d2=np.zeros(end+1,dtype=np.int64);d3=np.zeros(end+1,dtype=np.int64)
    l=0;r=0
    for T in range(t,end+1):
        while l<p and last[lo[l]]<6*T:l+=1
        while r<q and last[hi[r]]<6*T:r+=1
        d2[T]=l;d3[T]=r
    nxt=np.zeros((p+1,q+1),dtype=np.int64)
    nxt[p,q]=1
    # Evaluate from the end back to the first available tail start.
    for a in range(p,-1,-1):
        for b in range(q,-1,-1):
            if a==p and b==q:continue
            start=t+2*a+3*b
            prefer2=b==q or (a<p and key[lo[a]]<=key[hi[b]])
            for k in range(2):
                use2=prefer2 if k==0 else not prefer2
                if use2:
                    if a==p:continue
                    i=a+1;j=b;step=2
                else:
                    if b==q:continue
                    i=a;j=b+1;step=3
                if not nxt[i,j]:continue
                T=start+step
                open_jobs=1+max(d2[T]-i,0)+max(d3[T]-j,0)
                if open_jobs>5:continue
                # Later jobs may have to leave early because of actual drive
                # and service times, independently of their latest departure.
                u=T
                while (i<p or j<q) and (u-T)*6<maxh:
                    w=nxt[i,j]
                    if w==2:
                        idx=lo[i];i+=1
                    else:
                        idx=hi[j];j+=1
                    if last[idx]>=6*T and 6*u-h[idx]<6*T:open_jobs+=1
                    u+=w
                if open_jobs<=5:
                    nxt[a,b]=step;break
        if a<p and not nxt[a,:].any():return False,slots,flip
    if nxt[0,0]==0:return False,slots,flip
    i=0;j=0
    while i<p or j<q:
        step=nxt[i,j]
        if step==2:
            slots[lo[i]]=t;i+=1
        else:
            slots[hi[j]]=t;j+=1
        t+=step
    events=np.zeros(507,dtype=np.int64)
    for i in range(m):
        row=back[i] if flip[i] else mat[i]
        t=slots[i];dep=min(6*t-row[2],row[1])
        if row[0]>t or dep<0 or t+row[3]>506:return False,slots,flip
        events[dep//6]+=1;events[t+row[3]]-=1
    busy=0
    for u in range(507):
        busy+=events[u]
        if busy>5:return False,slots,flip
    return True,slots,flip

def repair(routes):
    straight,_=attrs(routes);rev=reverse(routes);back,_=attrs(rev)
    for k in (0,18,-8):
        ok,slots,flip=tail_interleave(straight,back,k)
        if ok:
            result=routes.copy();result[flip==1]=rev[flip==1]
            return result,slots
    return None

def rebook(routes):
    out=schedule_all(routes)
    if out is not None:return out
    return repair(routes)
