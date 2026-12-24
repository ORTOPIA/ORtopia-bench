"""Variable-depth repair of a temporarily more expensive empirical policy."""
import time
import math,heapq
from collections import Counter
import numpy as np
from numba import njit
@njit(cache=False)
def norm(a,b):
    return math.sqrt(a*a+b*b)
@njit(cache=False)
def replay(coords,bases,ticks,zones,prior,starts,rep,initial,bits,sim,log):
    N=len(coords);count=len(starts)-1
    result=0.;hits=0

    # positions refer to the active scene, base slot or current journey.
    for one in range(1):
        trial=sim//rep
        s=trial%8;avail=(trial//8)%6;focus=trial//48
        st=np.empty(7,dtype=np.int64);end=np.empty(7);pos=np.zeros(7,dtype=np.int64)
        origin=np.zeros(7);when=np.zeros(7);urg=np.zeros(7,dtype=np.int64)
        for i in range(7):
            if i==0:st[i]=5;end[i]=0.
            elif i==1:
                st[i]=3;pos[i]=focus;end[i]=(s+.5)*3.75
            elif i<2+avail:
                st[i]=0;end[i]=1e20;pos[i]=initial[focus,i-2]
            else:
                st[i]=4;pos[i]=(focus+i*53+trial)%N
                vx,vy=coords[pos[i]]
                end[i]=norm(vx,vy)*.1*(i-1)
        lo=starts[sim];hi=starts[sim+1];cur=lo;prev=0.;first=True;busy=0
        pending=np.empty(8,dtype=np.int64);size=0
        while prev<=180.:
            car=0
            for i in range(1,7):
                if end[i]<end[car]:car=i
            now=end[car]
            if cur<hi and ticks[cur]*1e-6<now:
                now=ticks[cur]*1e-6

                if busy+size<8:
                    pending[size]=cur;size+=1

                else:pass
                cur+=1
            elif now>1e10:break
            else:
                step=st[car]
                if step==1:st[car]=0;end[car]=1e20
                elif step==2:
                    busy-=1
                    if urg[car]<=2 and now-when[car]>8:
                        result+=.999**prev
                    st[car]=3;end[car]=now+30
                elif step==3:
                    vx,vy=coords[pos[car]]
                    st[car]=4;end[car]=now+norm(vx,vy)/.5
                elif step==4:
                    st[car]=5;end[car]=now+10.
                elif step==5:
                    k=0;partner=-1
                    for i in range(7):
                        if st[i]<=1:k+=1
                        if st[i]==3 and partner<0:partner=i
                    if partner<0:idx=N*48+k
                    else:
                        bin0=max(0,min(7,int((end[partner]-now)/3.75)))
                        idx=(pos[partner]*6+k)*8+bin0
                    if idx>=17760:idx=17760+(idx-17760)*8
                    if first and idx!=trial:raise ValueError('warm state')

                    assert hits<len(log)
                    if not size and (cur<hi or busy):log[hits]=idx;hits+=1
                    dest=bits[idx]
                    first=False
                    pos[car]=dest;origin[car]=now
                    st[car]=1;end[car]=now+norm(bases[dest,0],bases[dest,1])/.5
                else:raise ValueError('event calendar')
            if now>180.:break
            while size:
                q=0
                for j in range(1,size):
                    if prior[pending[j]]<prior[pending[q]] or (prior[pending[j]]==prior[pending[q]] and pending[j]<pending[q]):q=j
                cand=pending[q];x,y=coords[zones[cand]]
                best=1.e30;which=-1
                for i in range(7):
                    if st[i]>1:continue
                    a,b=bases[pos[i]]
                    frac=1. if st[i]==0 else (now-origin[i])/(end[i]-origin[i])
                    dist=norm(x-frac*a,y-frac*b)
                    if dist<best:which=i;best=dist
                if which<0:break

                for j in range(q+1,size):pending[j-1]=pending[j]
                size-=1;busy+=1;st[which]=2;end[which]=now+best/.5
                pos[which]=zones[cand];when[which]=ticks[cand]*1e-6;urg[which]=prior[cand]
            prev=now
    return result,hits



def setup(d):
    import numpy as np
    rows=d['zones'];rep=d['rep'];N=len(rows);rng=np.random.Generator(np.random.PCG64(d['seed']))
    pos=np.array([r[1:3]for r in rows],float);w=np.array([r[3]for r in rows]).flatten()
    C=rng.poisson(sum(w)*180/525600,N*48*rep)
    off=np.r_[0,np.cumsum(C)].astype(np.int64)
    ticks=rng.integers(1,180000001,size=off[-1],dtype=np.int64)
    ids=np.searchsorted(np.cumsum(w),rng.integers(0,sum(w),size=off[-1],dtype=np.int64),side='right')
    order=np.argsort(np.repeat(np.arange(len(C),dtype=np.int64),C)*200000000+ticks,kind='stable')
    args=(pos,np.array(d['bases']),ticks[order],ids[order]//7,ids[order]%7,off)
    return args+(rep,np.asarray(d["initial"],dtype=np.int64))

@njit
def batch(env,x,ids,log):
    z=np.empty(len(ids),np.float64)
    for i,s in enumerate(ids):
        score,n=replay(*env,x,s,log[i,1:])
        z[i]=score;log[i,0]=n
    return z


N=17816;M=53280;L=11
def legal(x):
    if len(x)!=N or x.min()<0 or x.max()>=11:return False
    v=x[:N].reshape(-1,8)
    return bool(np.all((v[:,:-2]==v[:,1:-1])|(v[:,1:-1]==v[:,2:])))
@njit
def invert(logs):
    # Emit each first visit (path, key) once, in chronological order.
    loc=np.zeros(M+1,np.int64);counts=np.zeros(N,np.int64)
    keys=np.empty(M*80,np.int32);n=0
    for p in range(M):
        for r in range(1,logs[p,0]+1):
            i=logs[p,r]
            add=True
            for q in range(loc[p],n):
                if keys[q]==i:
                    add=False;break
            if add:
                assert n<len(keys) and 0<=i<N
                keys[n]=i;n+=1;counts[i]+=1
        loc[p+1]=n
    return loc,keys[:n].copy(),counts
@njit
def solo(env,x,values,loc,keys,counts,limit,scores,impact,start,stop):
    trace=np.empty(128,np.int32);runs=0
    for p in range(start,stop):
        for q in range(loc[p],loc[p+1]):
            k=keys[q]
            if counts[k]>limit:continue
            init=x[k]
            for b in range(L):
                if b==init:continue
                x[k]=b
                v,_=replay(*env,x,p,trace)
                d=v-values[p]
                scores[k,b]+=d;impact[q,b]=d;runs+=1
            x[k]=init
    return runs
@njit
def words(scores,x,counts,limit):
    # Best stable 8-letter word at each block when its j-th entry is forced
    # to b. A two-state automaton records whether the last transition changed.
    W=np.empty((N,L,8),np.int8);P=np.full((N,L),1.e8)
    prev=np.empty((8,22),np.int32)
    v=np.empty(22);w=np.empty(22);buffer=np.empty(8,np.int8)
    for g in range(N//8):
        off=g*8
        for k in range(off,off+8):
            if counts[k]>limit:continue
            for b in range(L):
                if x[k]==b:continue
                for j in range(22):v[j]=1.e9
                for j in range(L):
                    if k==off and j!=b:continue
                    v[j]=scores[off,j]+(0. if x[off]==j else 1.e-9)
                for t in range(1,8):
                    i=off+t
                    # Cheapest previous state without a switch, excluding one symbol.
                    j1=-1;j2=-1;low=1.e10;nxt=1.e10
                    for j in range(L):
                        if v[j]<low:
                            nxt=low;j2=j1;low=v[j];j1=j
                        elif v[j]<nxt:
                            nxt=v[j];j2=j
                    for j in range(L):
                        cost=scores[i,j]+(0. if x[i]==j else 1.e-9)
                        if k==i and j!=b:cost=1.e9
                        sel=j if v[j]<=v[j+L] else j+L
                        w[j]=cost+v[sel];prev[t,j]=sel
                        sel=j1 if j!=j1 else j2
                        w[j+L]=cost+v[sel];prev[t,j+L]=sel
                    v,w=w,v
                sel=np.argmin(v)
                if v[sel]>1.e6:continue
                P[k,b]=v[sel]
                for t in range(7,-1,-1):
                    W[k,b,t]=sel%L
                    if t:sel=prev[t,sel]
                assert W[k,b,k-off]==b
    return P,W
def pack(policy):
    x=np.asarray(policy,np.int64)
    assert x.shape==(17767,)
    return np.r_[x[:17760],np.repeat(x[17760:],8)]
def unpack(x):
    assert legal(x)
    return np.r_[x[:17760],x[17760::8]].tolist()

def index_moves(x,groups,edits):
    assert edits.shape==(len(groups),8)
    assert np.all((edits[:,2:]==edits[:,1:-1])|(edits[:,1:-1]==edits[:,:-2]))
    pos=groups[:,None]*8+np.arange(8)
    mask=edits!=x[pos]
    assert mask.any(axis=1).all()
    keys=pos[mask]
    fan=np.bincount(keys,minlength=len(x))
    off=np.r_[0,np.cumsum(fan)]
    who=np.repeat(np.arange(len(groups),dtype=np.int64),mask.sum(axis=1))[np.argsort(keys,kind='stable')]
    return off,who
def from_singletons(scores,x,visits,noise,seed):
    # Optimize a complete stable block with one symbol fixed. The costs
    # here order the catalogue only. scan() recomputes full block responses.
    inactive=np.arange(17760,N)
    inactive=inactive[inactive%8!=0]
    scores[inactive]=1.e7;scores[np.arange(N),x]=0.
    select=scores
    if noise:
        perturb=np.random.default_rng(seed).normal(0,noise,size=scores.shape)
        perturb[np.arange(N),x]=0.
        select=scores+perturb
    P,W=words(select,x,visits,M)
    P[inactive]=1.e8
    ii,jj=np.nonzero(P<1.e6)
    complete=W[ii,jj]
    rows=ii[:,None]//8*8+np.arange(8)
    diff=complete!=x[rows]
    assert diff.any(axis=1).all()
    # Larger moves are also considered if their affected trajectory count
    # is modest. Keep at least one alternative for every high-visit block.
    cost=np.sum(scores[rows,complete],axis=1)
    count=np.sum(visits[rows]*diff,axis=1)
    groups=(ii//8).astype(np.int64)
    packed=(complete.astype(np.int64)*(11**np.arange(8))).sum(axis=1)+groups*(11**8)
    _,take=np.unique(packed,return_index=True)
    groups,complete,cost,count=groups[take],complete[take],cost[take],count[take]
    maxfreq=(visits[groups[:,None]*8+np.arange(8)]*diff[take]).max(axis=1)
    rank=np.argsort(cost+.002*count,kind='stable')
    high=rank[maxfreq[rank]>160]
    _,sel=np.unique(groups[high],return_index=True)
    hubs=high[sel]
    rest=rank[~np.isin(rank,hubs)]
    ordered=np.r_[hubs,rest]
    return groups[ordered],np.ascontiguousarray(complete[ordered]),cost[ordered],int(len(hubs))

def trim_catalogue(x,groups,edits,loc,keys,hubs,budget):
    # Computation is bounded by a count of original-path comparisons.
    # It is an estimate because updates can add new lookups or suppress old ones.
    pos=groups[:,None]*8+np.arange(8)
    diff=edits!=x[pos]
    def work(n):
        fan=np.bincount(pos[:n][diff[:n]],minlength=N)
        c=np.r_[0,np.cumsum(fan[keys])]
        path_totals=np.diff(c[loc])
        return int(np.dot(path_totals,path_totals+1)//2)
    lo=hubs;hi=min(len(groups),100000)
    while lo<hi:
        mid=(lo+hi+1)//2
        if work(mid)<=budget:lo=mid
        else:hi=mid-1
    return groups[:lo],edits[:lo],work(lo)

@njit
def patch_responses(env,x,values,loc,keys,changed,prevloc,prevkeys,prevs,scores,current,start,stop):
    # Reuse single-action estimates on unaltered paths only for catalogue
    # generation. The catalogue's final pair evaluation is always fresh.
    trace=np.empty(128,np.int32);runs=0
    for p in range(start,stop):
        keep=not changed[p] and prevloc[p+1]-prevloc[p]==loc[p+1]-loc[p]
        for q in range(loc[p],loc[p+1]):
            old=prevloc[p]+q-loc[p];i=keys[q];a0=x[i]
            if keep and prevkeys[old]==i:
                for a in range(L):current[q,a]=prevs[old,a];scores[i,a]+=current[q,a]
                continue
            for a in range(L):
                if a==a0:continue
                x[i]=a
                value,_=replay(*env,x,p,trace);runs+=1
                current[q,a]=value-values[p];scores[i,a]+=current[q,a]
            x[i]=a0
    return runs

@njit
def singleton_table(env,x,v,logs,G,W,off,who,capacity,new_capacity):
    # One arc per baseline (path, full block edit) and one exposure per
    # counterfactual key newly touched by that arc's path.
    n=len(v);K=len(G)
    p0=np.zeros(n+1,np.int64);qpath=np.empty(capacity,np.int32)
    move=np.empty(capacity,np.int32);value=np.empty(capacity)
    expkey=np.empty(new_capacity,np.int32);expid=np.empty(new_capacity,np.int32)
    direct=np.zeros(K);seen=np.full(K,-1,np.int64)
    log=np.empty(128,np.int32);cur=x.copy()
    orig=np.full(len(x),-1,np.int64);fresh=np.full(len(x),-1,np.int64)
    q=0;t=0
    for p in range(n):
        for k in range(1,logs[p,0]+1):
            orig[logs[p,k]]=p
        for k in range(1,logs[p,0]+1):
            j=logs[p,k]
            for h in range(off[j],off[j+1]):
                a=who[h]
                if seen[a]==p:continue
                seen[a]=p
                start=8*G[a]
                for b in range(8):cur[start+b]=W[a,b]
                z,m=replay(*env,cur,p,log)
                for b in range(8):cur[start+b]=x[start+b]
                assert q<capacity
                qpath[q]=p;move[q]=a;value[q]=z;direct[a]+=z-v[p]
                for u in range(m):
                    i=log[u]
                    if orig[i]==p or fresh[i]==q:continue
                    fresh[i]=q
                    if t>=new_capacity:
                        tmp=np.empty(new_capacity*2,np.int32)
                        tmp[:t]=expid;expid=tmp
                        tmp=np.empty(new_capacity*2,np.int32)
                        tmp[:t]=expkey;expkey=tmp
                        new_capacity*=2
                    expid[t]=q;expkey[t]=i;t+=1
                q+=1
        p0[p+1]=q
    return p0,qpath[:q],move[:q],value[:q],direct,expkey[:t],expid[:t]
def group_index(labels,size):
    return np.r_[0,np.cumsum(np.bincount(labels,minlength=size))],np.argsort(labels,kind='stable').astype(np.int32)
def assemble(x,v,logs,G,W,off,who,rows):
    p0,qpath,move,value,direct,expkey,expid=rows
    arc,order=group_index(move,len(G));base_paths=qpath[order]
    exp0,r=group_index(expkey,len(x));exposures=expid[r]
    cache=(x,v,G,W,off,who,p0,qpath,move,value,direct,arc,base_paths,exp0,exposures)
    # Sequential integer stamps avoid clearing large arrays at every probe.
    work=(x.copy(),np.zeros(len(x)//8,np.int64),
          np.zeros(len(v),np.int64),np.zeros(len(qpath),np.int64),
          np.zeros(len(G),np.int64),np.empty(len(G)),np.empty(len(G),np.int32),
          np.zeros(len(G),np.int64),np.empty(128,np.int32),np.empty(128,np.int32))
    return cache,work
def build(env,x,v,logs,G,W,visits):
    off,who=index_moves(x,G,W)
    capacity=int(np.dot(visits,np.diff(off)))
    data=singleton_table(env,x,v,logs,G,W,off,who,capacity,max(1,capacity*3))
    return assemble(x,v,logs,G,W,off,who,data)
@njit
def conditional(env,items,stamp,cache,work):
    """Return exact net delta of items and conditional increments of all touched moves.

    Keys absent from the returned set have unchanged singleton increments,
    unless their block is locked by the current intervention.
    """
    x,v,G,W,off,who,p0,qpath,move,value,direct,arc,base_paths,exp0,exposures=cache
    cur,locked,affected,credited,seen,delta,changed,once,trace,trace2=work
    k=0;current=0.;footprint=0;calls=0;appears=0;external=0
    for a in items:
        g=G[a];start=8*g
        assert locked[g]!=stamp
        locked[g]=stamp
        for j in range(8):cur[start+j]=W[a,j]
    for a in items:
        for z in range(arc[a],arc[a+1]):
            p=base_paths[z]
            if affected[p]==stamp:continue
            affected[p]=stamp
            local=stamp*(len(v)+1)+p
            cost,count=replay(*env,cur,p,trace)
            current+=cost-v[p];footprint+=1
            # Remove all former singleton effects on the modified trajectories.
            for q in range(p0[p],p0[p+1]):
                b=move[q]
                if locked[G[b]]==stamp:continue
                if seen[b]!=stamp:
                    seen[b]=stamp;changed[k]=b;k+=1;delta[b]=direct[b]
                delta[b]-=value[q]-v[p]
            # Charge the actual response on the new traces, including introduced keys.
            for j in range(count):
                idx=trace[j]
                for h in range(off[idx],off[idx+1]):
                    b=who[h];g=G[b]
                    if locked[g]==stamp or once[b]==local:continue
                    once[b]=local
                    if seen[b]!=stamp:
                        seen[b]=stamp;changed[k]=b;k+=1;delta[b]=direct[b];appears+=1
                    start=8*g
                    for r in range(8):cur[start+r]=W[b,r]
                    new,_=replay(*env,cur,p,trace2)
                    for r in range(8):cur[start+r]=x[start+r]
                    delta[b]+=new-cost;calls+=1
    # Outside the footprint, B by itself can be the first change. Only if
    # it produces a previously absent modified key can the prefix affect it.
    for a in items:
        t=8*G[a]
        for j in range(8):
            idx=t+j
            if W[a,j]==x[idx]:continue
            for r in range(exp0[idx],exp0[idx+1]):
                q=exposures[r];p=qpath[q];b=move[q];g=G[b]
                if affected[p]==stamp or credited[q]==stamp or locked[g]==stamp:continue
                credited[q]=stamp
                if seen[b]!=stamp:
                    seen[b]=stamp;changed[k]=b;k+=1;delta[b]=direct[b]
                start=8*g
                for s in range(8):cur[start+s]=W[b,s]
                new,_=replay(*env,cur,p,trace2)
                for s in range(8):cur[start+s]=x[start+s]
                delta[b]+=new-value[q];external+=1
    for a in items:
        start=8*G[a]
        for j in range(8):cur[start+j]=x[start+j]
    return current,k,footprint,calls,appears,external

@njit
def choices(work,cache,count,net,temperature,limit,budget,width,noise):
    # Filter duplicates at the block level, keeping a small stochastic
    # frontier and the strongest repair independently of the perturbation.
    G=cache[2];direct=cache[10];arc=cache[11]
    delta=work[5];touched=work[6]
    best=-1;bestval=1.e15
    ids=np.full(width,-1,np.int32);scores=np.full(width,1.e15)
    for h in range(count):
        b=touched[h];inc=delta[b];response=direct[b]-inc
        if net+inc>budget or arc[b+1]-arc[b]>limit:continue
        if response<1.e-7:
            if inc>.14*temperature or response<-.10:continue
        if inc<bestval and response>1.e-7:best=b;bestval=inc
        if inc>temperature*1.45 and inc>0.:continue
        # Randomization softens the deterministic choices for later passes.
        score=inc+.00025*(arc[b+1]-arc[b])-.08*min(2.,response)
        score+=temperature*noise[h%len(noise)]*.30
        if response<1e-7:score+=.35
        if score>=scores[-1]:continue
        at=width-1
        for f in range(width):
            if ids[f]>=0 and G[ids[f]]==G[b]:
                at=f;break
        if score>=scores[at]:continue
        while at>0 and score<scores[at-1]:
            ids[at]=ids[at-1];scores[at]=scores[at-1];at-=1
        ids[at]=b;scores[at]=score
    return best,ids

def keys(logs,p):return set(logs[p,1:1+logs[p,0]].tolist())
def direct_changes(x,g,w):return [g*8+j for j in range(8) if w[j]!=x[8*g+j]]
def conditional_guide(x,ids,values):
    # Rank candidates only. The relaxed cost is not used to accept a move.
    p,a,_,dest=ids[:,:4].T
    first=p//3
    active=(x[first]==a)&(first!=dest)
    pos=dest[active]
    pos=np.where(pos>=17760,17760+(pos-17760)*8,pos)
    z=values[active]
    proxy=np.zeros((len(x),11))
    np.add.at(proxy,pos,z-z[np.arange(len(z)),x[pos],None])
    assert np.all(proxy[np.arange(len(x)),x]==0.)
    return proxy,int(active.sum())

class Run:
    def __init__(self,seconds,instance,policy,guide):
        self.stop=time.monotonic()+seconds
        self.guide=guide
        self.env=setup(instance)
        self.all=np.arange(M,dtype=np.int64)
        self.x=pack(policy)
        self.logs=np.empty((M,129),np.int32);self.tmp=np.empty_like(self.logs)
        self.v=batch(self.env,self.x,self.all,self.logs)
        self.mean=math.fsum(self.v)/M
        self.index=[set() for _ in range(N)]
        for p in range(M):
            for k in keys(self.logs,p):self.index[k].add(p)
        self.previous=None;self.changed=np.ones(M,bool)
        self.iteration=0;self.rng=np.random.default_rng(16152617)
        self.serial=1
    def singles(self,fresh):
        loc,key,visits=invert(self.logs)
        scores=np.zeros((N,L));imp=np.zeros((len(key),L))
        runs=0
        if fresh or self.previous is None:
            runs=solo(self.env,self.x,self.v,loc,key,visits,M,scores,imp,0,M)
        else:
            self.changed|=self.rng.random(M)<.058
            oldloc,oldkey,oldimp=self.previous
            runs=patch_responses(self.env,self.x,self.v,loc,key,self.changed,oldloc,oldkey,oldimp,
                                 scores,imp,0,M)
        self.previous=(loc,key,imp)
        self.changed[:]=False
        return scores,loc,key,visits
    def catalogue(self,limit,noise,fresh,mode,weight):
        scores,loc,key,visits=self.singles(fresh)
        if weight:
            bonus,count=conditional_guide(self.x,self.guide['ids'],self.guide['z'])
            scores=scores+weight*np.clip(bonus,-3.,3.)
        seed=161001+self.serial
        G,W,surrogate,hubs=from_singletons(scores,self.x,visits,noise,seed)
        # Avoid the seven extreme-cost tail variables in these searches.
        # Other high-traffic access points get a separate broad repair round.
        pos=8*G[:,None]+np.arange(8)
        change=W!=self.x[pos]
        freq=(visits[pos]*change).max(axis=1)
        if mode=='hub':
            anchor=np.arange(len(G))<hubs
            keep=(G<2220)&(freq<=460)&(anchor|(surrogate<4.8))
        elif mode=='deep':
            keep=(G<2220)&(freq<=220)
        else:keep=(G<2220)&(freq<=156)
        G,W=G[keep],W[keep]
        nhead=int(keep[:hubs].sum())
        G,W,fan=trim_catalogue(self.x,G,W,loc,key,nhead,limit)
        cache,work=build(self.env,self.x,self.v,self.logs,G,W,visits)
        direct,arc=cache[10],cache[11]
        return cache,work,visits
    def search(self,cache,work,visits,duration,mode,temperature,width,max_depth):
        G,W=cache[2],cache[3]
        direct,arc=cache[10],cache[11]
        sizes=np.diff(arc)
        freq=(visits[8*G[:,None]+np.arange(8)]*(W!=self.x[8*G[:,None]+np.arange(8)])).max(axis=1)
        proposals={(int(b),):(float(direct[b]),(float(direct[b]),)) for b in np.flatnonzero(direct< -1.e-8)}
        children=[];seen=set()
        seq=0;ratio=3 if mode=='deep' else 2
        if mode=='hub':
            use=(sizes>0)&(freq>=100)&(direct<55.)
            rank=direct-.018*sizes+self.rng.uniform(0,1.5,len(G))
        else:
            cap=3.65 if mode=='deep' else 2.6
            use=(sizes>0)&(direct<cap)&(sizes<=225)
            rank=direct+.001*sizes+self.rng.uniform(0,temperature*2.5,len(G))
        seeds=np.flatnonzero(use)
        seeds=seeds[np.argsort(rank[seeds],kind='stable')]
        end=min(self.stop-1.2,time.monotonic()+duration)
        attempts=Counter();counters=Counter()
        noise=self.rng.standard_normal(100000)
        def schedule(items,history,f):
            nonlocal seq
            idx=tuple(sorted(items))
            if idx in seen:return
            seen.add(idx);seq+=1
            heapq.heappush(children,(f,seq,items,history))
        q=0;probes=0;biggest=0.;largest_error=0.
        while time.monotonic()<end and (q<len(seeds) or children):
            if q<len(seeds) and (not children or probes%ratio==0):
                a=int(seeds[q]);q+=1
                items=(a,);history=(float(direct[a]),)
            else:
                _,_,items,history=heapq.heappop(children)
            probes+=1
            depth=len(items);attempts[depth]+=1
            active=np.array(items,np.int64)
            net,k,foot,calls,appears,external=conditional(self.env,active,probes,cache,work)
            err=abs(net-history[-1]);assert err<2.e-8,(items,net,history)
            largest_error=max(largest_error,err)
            counters['temporary_paths']+=foot;counters['conditional_replays']+=calls
            counters['introduced_moves']+=appears;counters['external_replays']+=external
            counters['conditional_neighbors']+=k;counters['ascending_states']+=int(net>1e-8)
            biggest=max(biggest,net)
            # Only temporary states can be uphill. A promoted policy must improve.
            limit=(max(0.,net)+.01 if mode=='hub' else max(.46,temperature*1.95))
            rand=probes*353%90000
            best,cand=choices(work,cache,k,net,temperature,280,limit,width,noise[rand:rand+8000])
            tried=set()
            for ordinal,bb in enumerate([best,*cand.tolist()]):
                b=int(bb)
                if b<0 or b in tried:continue
                tried.add(b)
                inc=float(work[5][b]);benefit=float(direct[b]-inc)
                value=net+inc
                nxt=items+(b,);hist=history+(value,)
                if value< -1.e-8 and inc< -1.e-8 and benefit>1.e-8:
                    proposals[nxt]=(value,hist)
                if depth+1>=max_depth:continue
                if mode=='hub':
                    # Allow a deep chain of repairs around one expensive anchor.
                    if inc>=-1.e-7 or benefit<1.e-7 or ordinal>0:continue
                    criterion=value-.04*depth
                else:
                    # A small temporary rise can expose a new route and a
                    # beneficial later lookup that had no earlier pair effect.
                    if value>limit or (net< -1.e-8 and inc>=-1.e-7):continue
                    if inc>0 and depth>2 and value>temperature*.73:continue
                    if benefit<1.e-7:
                        if mode!='deep' or depth>2 or inc>.075 or self.rng.random()>.25:continue
                    criterion=value+.033*depth-.14*min(2.,benefit)+self.rng.uniform(0,.125*temperature)
                    if inc<-.01:criterion-=.25
                    if mode=='deep' and depth>=2:criterion-=.12
                schedule(nxt,hist,criterion)
        return proposals
    def submit(self,cache,proposals):
        G,W=cache[2],cache[3]
        tally=Counter();done=set();max_error=0.;uphill=0
        for item,(prediction,path) in sorted(proposals.items(),key=lambda pair:pair[1][0]):
            idx=tuple(sorted(item))
            if idx in done:continue
            done.add(idx)
            groups=[int(G[a]) for a in item]
            assert len(set(groups))==len(groups)
            touched=set();old=[];largest=0
            for a,g in zip(item,groups):
                keys_changed=direct_changes(self.x,g,W[a])
                for key in keys_changed:
                    touched.update(self.index[key]);largest=max(largest,len(self.index[key]))
                old.append(self.x[8*g:8*g+8].copy())
                self.x[8*g:8*g+8]=W[a]
            ids=np.fromiter(sorted(touched),np.int64)
            costs=batch(self.env,self.x,ids,self.tmp)
            delta=math.fsum(costs)-math.fsum(self.v[ids])
            if not tally:assert abs(delta-prediction)<2.e-8
            if delta<-1.e-8:
                self.v[ids]=costs;self.changed[ids]=True
                for r,p in enumerate(ids.tolist()):
                    before=keys(self.logs,p);after=keys(self.tmp,r)
                    for k in before-after:self.index[k].remove(p)
                    for k in after-before:self.index[k].add(p)
                self.logs[ids]=self.tmp[:len(ids)]
                tall=len(item);tally[tall]+=1
                uphill+=int(any(v>1.e-8 for v in path[:-1]))
            else:
                for g,w in zip(groups,old):self.x[8*g:8*g+8]=w
        assert legal(self.x)
        complete=batch(self.env,self.x,self.all,self.tmp)
        assert np.allclose(complete,self.v,atol=1.e-10,rtol=0.)
        assert np.array_equal(self.tmp[:,0],self.logs[:,0])
        mean=math.fsum(complete)/M
        assert mean<=self.mean+1e-12
        self.v=complete;self.mean=mean
    def cycle(self,plan):
        mode,seconds,budget,noise,temp,width,max_depth,fresh,weight=plan
        cache,work,visits=self.catalogue(budget,noise,fresh,mode,weight)
        proposals=self.search(cache,work,visits,seconds,mode,temp,width,max_depth)
        self.submit(cache,proposals)
        self.serial+=1

def run(instance,policy,guide,seconds):
    """Use the original policy and the conditional row arrays ids and z."""
    assert 50<=seconds<=4100
    plans=[
        ('local',42,3_100_000,.0,.65,3,5,False,0.),
        ('deep',48,6_500_000,.24,.88,4,8,False,.32),
        ('hub',42,50_000_000,.10,.58,3,34,False,.16),
        ('deep',54,11_500_000,.60,.95,5,9,False,0.),
        ('local',42,4_100_000,.32,.40,3,6,False,.6),
        ('deep',56,14_000_000,.17,.72,4,10,True,0.)]
    session=Run(seconds,instance,policy,guide)
    for plan in plans:
        if session.stop-time.monotonic()< (40 if plan[-2] or session.previous is None else 22 if plan[0]=='hub' else 14):break
        session.cycle(plan)
    return unpack(session.x),session.mean
