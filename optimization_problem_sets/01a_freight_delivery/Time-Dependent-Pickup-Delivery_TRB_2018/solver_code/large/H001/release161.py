"""Stage 3 route generation with donor replacement costs and deliberate rare-job coverage.
This is a heuristic column generator, not a bound. It preserves the original FIFO clock.
"""
from improve161 import *
@njit(cache=True)
def scan_ownership(rows,owner):
    # Owner 36 is the pool of currently unserved requests.
    counts=np.zeros((len(rows),37),dtype=np.int16)
    mask=np.zeros(len(rows),dtype=np.int64)
    for i in range(len(rows)):
        for j in range(1,rows[i,0]+1):
            x=rows[i,j]
            if x<n:
                o=owner[x];counts[i,o]+=1
                if o<36:mask[i]|=1<<o
    return counts,mask
@njit(cache=True)
def change_costs(rows,values,init,base,owner,anchor,external):
    cost=np.zeros(n)
    for x in range(n):
        if owner[x]<36:cost[x]=profit[x]
    mark=np.full(n,-1,dtype=np.int64)
    for j in range(len(rows)):
        if external[j]:continue
        k=anchor[j]
        for i in range(1,rows[j,0]+1):
            x=rows[j,i]
            if x<n:mark[x]=j
        for i in range(1,init[k,0]+1):
            x=init[k,i]
            if x<n and mark[x]!=j:
                cost[x]=min(cost[x],max(0.,base[k]-values[j]))
    return cost
@njit(cache=True)
def release(init,D,owner,price,rarity,seed,triples,options):
    """Release a singleton, a pair, or a consecutive/random triple.
    Insert an unserved request or a transfer priced by its donor's repair.
    Refill the route only after propagation of all windows and loads.
    """
    np.random.seed(seed)
    earliest=np.empty(W);latest=np.empty(W);load=np.empty(W,dtype=np.int64)
    out=np.zeros((115000,40),dtype=np.int16)
    cnt=0
    for k in range(len(init)):
        original=np.full(W,N,dtype=np.int64)
        m0=init[k,0];original[1:m0+1]=init[k,1:m0+1]
        picks=np.empty(m0//2,dtype=np.int64)
        cntpick=0
        for x in original[1:m0+1]:
            if x<n:picks[cntpick]=x;cntpick+=1
        trials=np.full((512,3),-1,dtype=np.int64);tot=1
        for i in range(cntpick):
            trials[tot,0]=picks[i];tot+=1
            for j in range(i+1,cntpick):
                trials[tot,0]=picks[i];trials[tot,1]=picks[j];tot+=1
        for z in range(triples):
            take=np.random.randint(0,cntpick-2)
            trials[tot,0]=picks[take]
            trials[tot,1]=picks[take+1] if z<cntpick or np.random.random()<.6 else picks[np.random.randint(cntpick)]
            trials[tot,2]=picks[take+2] if z<cntpick else picks[np.random.randint(cntpick)]
            if trials[tot,0]!=trials[tot,1] and trials[tot,0]!=trials[tot,2] and trials[tot,1]!=trials[tot,2]:tot+=1
        for t in range(tot):
            if cnt+options+4>=len(out):return out[:cnt]
            temp=original.copy();m=m0
            for h in range(3):
                if trials[t,h]>=0:m=drop(temp,m,trials[t,h])
            t0=polish(temp,m,earliest,latest,load,D)
            if trials[t,1]<0 and t>0:
                out[cnt,0]=m;out[cnt,1:m+1]=temp[1:m+1];cnt+=1
            # Type 0 is free, type 1 is rare, type 2 is a current job on another route.
            # Type 3 favors cheap transfers with good time and load fit.
            ranks=np.full((4,n),-1e9)
            pi=np.zeros(n,dtype=np.int64);di=np.zeros(n,dtype=np.int64)
            factor=.45+np.random.random()*.85
            for x in range(n):
                if owner[x]==k:continue
                tx,p1,p2=insert(temp,m,earliest,latest,load,x,D)
                if p1<0:continue
                pi[x]=p1;di[x]=p2
                gain=profit[x]-factor*(tx-t0)
                if owner[x]==36:
                    ranks[0,x]=gain+np.random.random()*.5
                    ranks[1,x]=gain+rarity[x]*(6+np.random.random()*11)+np.random.random()*2
                else:
                    ranks[2,x]=gain-price[x]*.8+np.random.random()*2
                    ranks[3,x]=profit[x]-.36*(tx-t0)-price[x]*(.25+np.random.random()*.58)+np.random.random()*3
            for j in range(options):
                kind=j%4
                x=np.argmax(ranks[kind])
                if ranks[kind,x]<-1e8:continue
                ranks[:,x]=-1e9
                seq=temp.copy();add(seq,m,x,pi[x],di[x]);length=m+2
                ret=envelope(seq,length,earliest,latest,load)
                used=np.zeros(n,dtype=np.uint8)
                for h in range(1,length+1):
                    if seq[h]<n:used[seq[h]]=1
                maxext=2 if kind==3 and np.random.random()<.7 else 1
                ext=int(owner[x]!=36)
                # For a free incoming first job we usually finish with other free jobs.
                if not ext and (kind==1 or np.random.random()<.6):maxext=0
                for r in range(4):
                    if length>=36:break
                    best=-1.e9;bestx=-1;bp=-1;bd=-1
                    beta=.36 if r>=1 else .36+np.random.random()*.9
                    for y in range(n):
                        if used[y]:continue
                        transfer=(owner[y]<36 and owner[y]!=k)
                        if transfer and ext>=maxext:continue
                        if owner[y]==k and j<4:continue
                        ty,p1,p2=insert(seq,length,earliest,latest,load,y,D)
                        if p1<0:continue
                        v=profit[y]-beta*(ty-ret)
                        if transfer:v-=price[y]
                        if j>=4:v+=np.random.random()*2
                        if v>best:best=v;bestx=y;bp=p1;bd=p2
                    if bestx<0:break
                    if best<0 and beta>.4:continue
                    if best<0:break
                    add(seq,length,bestx,bp,bd);length+=2
                    ret=envelope(seq,length,earliest,latest,load);used[bestx]=1
                    if owner[bestx]<36 and owner[bestx]!=k:ext+=1
                polish(seq,length,earliest,latest,load,D)
                out[cnt,0]=length;out[cnt,1:length+1]=seq[1:length+1];cnt+=1
    return out[:cnt]

