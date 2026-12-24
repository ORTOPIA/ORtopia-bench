"""Build replacement columns from aligned or consecutive seed packets.
The beam measures utility only while searching; complete columns use original profits.
"""
from improve161 import *
def packets(owner,residual,mates,rng,init,hot,count):
    missing=np.flatnonzero(owner==36)
    ranked=missing[np.argsort(-residual[missing])]
    initial=[[589,551,629],[589,551,163],[629,589],[551,589],[531,342],[69,576]]
    for x in ranked[:36]:
        initial.append([int(x)])
        for r in [mates[x,:8],mates[x,8:14]]:
            fit=r[r>=0]
            if len(fit):initial.append([int(x),int(fit[0])])
    # Use route identifiers only as preferences. Incoming customers can be reassigned.
    source=list(rng.choice(36,len(initial),p=(hot+.2)/(hot+.2).sum()))
    for _ in range(count):
        k=rng.choice(36,p=(hot+.5)/(hot+.5).sum())
        jobs=init[k,1:init[k,0]+1];jobs=jobs[jobs<n]
        x=int(rng.choice(jobs))
        y=int(rng.choice(ranked[:40]))
        p=[x,y] if rng.random()<.5 else [y,x]
        initial.append(p);source.append(k)
    data=np.full((len(initial),4),-1,dtype=np.int64)
    data[:,0]=source
    for i,c in enumerate(initial):data[i,1:1+len(c)]=c
    return data
@njit(cache=True)
def expand(seeds,owner,price,priority,D,seed,width):
    np.random.seed(seed)
    result=np.zeros((len(seeds)*width*16,40),dtype=np.int16);count=0
    early=np.empty(W);late=np.empty(W);load=np.empty(W,dtype=np.int64)
    chosen=np.empty(n,dtype=np.uint8)
    # Equality of these signatures is used only as a diversity filter.
    sig=np.empty(n,dtype=np.int64)
    for j in range(n):sig[j]=np.random.randint(0,2**30)*10000+np.random.randint(10000)
    for row in seeds:
        home=row[0];ss=np.full((width,W),N,dtype=np.int64);m=0
        depth=1;ok=True
        for j in range(1,4):
            x=row[j]
            if x<0:break
            envelope(ss[0],m,early,late,load)
            t,i1,i2=insert(ss[0],m,early,late,load,x,D)
            if i1<0:ok=False;break
            add(ss[0],m,x,i1,i2);m+=2
        if not ok:continue
        pricefactor=.57+.56*np.random.random()
        bias=.15+np.random.random()*.55
        bonus=.38*np.random.random()
        pace=.72+1.15*np.random.random()
        for step in range(14):
            if m>=36:break
            selected=np.full(width,-1.e9);keys=np.full(width,-1,dtype=np.int64)
            parent=np.zeros(width,dtype=np.int64);pick=parent.copy();dropoff=parent.copy();job=parent.copy()
            for j in range(depth):
                seq=ss[j]
                envelope(seq,m,early,late,load)
                chosen.fill(0)
                taken=0.;code=0
                for z in range(1,m+1):
                    x=seq[z]
                    if x<n:
                        chosen[x]=1;code+=sig[x]
                        penalty=price[x]*pricefactor
                        if owner[x]==home:penalty*=1.-bias
                        taken+=profit[x]-penalty+priority[x]*bonus
                for x in range(n):
                    if chosen[x]:continue
                    tr,p1,p2=insert(seq,m,early,late,load,x,D)
                    if p1<0:continue
                    penalty=price[x]*pricefactor
                    if owner[x]==home:penalty*=1.-bias
                    value=taken+profit[x]-penalty+priority[x]*bonus-pace*tr+np.random.random()*2
                    identity=code+sig[x];slot=0
                    for k in range(width):
                        if keys[k]==identity:slot=k;break
                        if selected[k]<selected[slot]:slot=k
                    if selected[slot]>=value:continue
                    selected[slot]=value;keys[slot]=identity
                    parent[slot]=j;pick[slot]=p1;dropoff[slot]=p2;job[slot]=x
            nextss=np.full_like(ss,N);depth=0
            for k in range(width):
                if selected[k]<-1.e8:continue
                seq=ss[parent[k]].copy()
                add(seq,m,job[k],pick[k],dropoff[k])
                if step%3==0:polish(seq,m+2,early,late,load,D)
                nextss[depth]=seq;depth+=1
                if m+2>=14:
                    result[count,0]=m+2;result[count,1:m+3]=seq[1:m+3];count+=1
            if depth==0:break
            ss=nextss;m+=2
    return result[:count]

