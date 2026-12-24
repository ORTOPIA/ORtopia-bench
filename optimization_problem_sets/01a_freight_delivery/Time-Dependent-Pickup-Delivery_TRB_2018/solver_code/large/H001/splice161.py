"""Exchange complete consecutive pickup-delivery fragments, preserving all through-loads.
Fresh columns have entire original routes, with exact earliest departures in meter space.
"""
from improve161 import *
@njit(cache=True)
def collect(rows):
    out=np.zeros((200000,13),dtype=np.int16)
    count=0
    for x in range(n):
        out[count,0]=2;out[count,1]=x;out[count,2]=x+n;count+=1
    owner=np.full(n,-1,dtype=np.int64)
    mark=0
    for row in rows:
        m=row[0]
        for i in range(1,m,1):
            if row[i]>=n:continue
            mark+=1;on=0
            for j in range(i,min(m+1,i+12)):
                x=row[j]
                if x<n:owner[x]=mark;on+=1
                else:
                    if owner[x-n]!=mark:break
                    on-=1
                if on==0 and j-i>=3:
                    out[count,0]=j-i+1;out[count,1:j-i+2]=row[i:j+1];count+=1
                    if count>=len(out):return out[:count]
    return out[:count]
@njit(cache=True)
def fragment_rows(init,inv,owner,price,rarity,D,seed):
    np.random.seed(seed)
    nf=len(inv)
    peak=np.zeros(nf,dtype=np.int32)
    money=np.zeros(nf);charge=np.zeros(nf);priority=np.zeros(nf)
    for r in range(nf):
        amount=0
        for j in range(1,inv[r,0]+1):
            x=inv[r,j];amount+=q[x];peak[r]=max(peak[r],amount)
            if x<n:
                money[r]+=profit[x];charge[r]+=price[x]
                if owner[x]==36:priority[r]+=rarity[x]+.12
        assert amount==0
    out=np.zeros((45000,40),dtype=np.int16);cnt=0
    early=np.empty(W);late=np.empty(W);load=np.empty(W,dtype=np.int64)
    for k in range(len(init)):
        seq=np.full(W,N,dtype=np.int64);m=init[k,0]
        seq[1:m+1]=init[k,1:m+1]
        ret0=envelope(seq,m,early,late,load)
        # pos[x] is the location of the pickup in this vehicle, 0 means absent.
        pos=np.zeros(n,dtype=np.int32)
        for j in range(1,m+1):
            if seq[j]<n:pos[seq[j]]=j
        for i in range(m+1):
            if load[i]>5:continue
            open_count=0;loss=0.;rebate=0.
            for j in range(i,min(m+1,i+15)):
                if j>i:
                    v=seq[j]
                    if v<n:
                        open_count+=1;loss+=profit[v];rebate+=price[v]
                    else:
                        if pos[v-n]<=i:break
                        open_count-=1
                if open_count:continue
                # (i,j] is pickup-delivery closed. A through-load may still exist.
                best=np.full(12,-1.e6);keep=np.full(12,-1,dtype=np.int64)
                for r in range(nf):
                    size=inv[r,0]
                    if size+m+i-j>38 or peak[r]+load[i]>7:continue
                    if money[r]-loss<-35.:continue
                    h=early[i];u=seq[i];ok=True;external=0
                    for a in range(1,size+1):
                        x=inv[r,a]
                        if x<n:
                            if pos[x]!=0 and (pos[x]<=i or pos[x]>j):ok=False;break
                            if owner[x]!=36 and owner[x]!=k:external+=1
                        h+=D[u,x]
                        if h>hi[x]:ok=False;break
                        h=serve(x,h);u=x
                    if not ok:continue
                    h+=D[u,seq[j+1]]
                    if h>late[j+1]:continue
                    for a in range(j+1,m+1):
                        h=serve(seq[a],h)+D[seq[a],seq[a+1]]
                    gain=money[r]-loss-.36*(timeof(h)-ret0)
                    if gain< -26:continue
                    # Keep separate slots for unaffected donors and rare jobs.
                    key=0 if external==0 else (1 if external==1 else 2)
                    if priority[r]>.44 and np.random.random()<.7:key=3
                    priority_score=gain+.69*(rebate-charge[r])+np.random.random()*.4
                    if key==3:priority_score+=priority[r]*4
                    offset=key*3
                    worst=offset
                    for a in range(offset+1,offset+3):
                        if best[a]<best[worst]:worst=a
                    if priority_score>best[worst]:
                        best[worst]=priority_score;keep[worst]=r
                for r in keep:
                    if r<0:continue
                    size=inv[r,0]
                    length=i+size+(m-j)
                    cand=np.full(W,N,dtype=np.int64)
                    cand[1:i+1]=seq[1:i+1]
                    cand[i+1:i+1+size]=inv[r,1:1+size]
                    cand[i+1+size:length+1]=seq[j+1:m+1]
                    polish(cand,length,early,late,load,D)
                    out[cnt,0]=length;out[cnt,1:length+1]=cand[1:length+1]
                    cnt+=1
                    if cnt>=len(out):return out[:cnt]
                # Restore the original labels after polishing candidate routes.
                envelope(seq,m,early,late,load)
    return out[:cnt]
def splice(init,rows,owner,price,rare,D,seed):
    rand=np.random.default_rng(seed)
    some=rows[rand.choice(len(rows),min(16000,len(rows)),replace=False)]
    raw=collect(np.vstack((init,some)))
    inv=np.unique(raw,axis=0)
    if len(inv)>16000:
        single=inv[inv[:,0]==2];multi=inv[inv[:,0]>2]
        inv=np.vstack((single,multi[rand.choice(len(multi),15000,replace=False)]))
    print('fragment inventory',len(inv),flush=True)
    return fragment_rows(init,inv,owner,price,rare,D,seed)

