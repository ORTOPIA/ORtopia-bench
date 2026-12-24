"""Bidirectional event beam. Reverse labels use the exact reversed piecewise-speed
clock and mirrored service windows. Only original forward replays can improve the bound.
"""
from improve161 import *
from portfolio161 import evaluate
# For each count of open requests, take the minimum feasible delivery-only
# completion over 0!, 1!, 2! or 3! possible endpoint permutations.
perm=np.array([[0,1,2],[1,0,2],[0,2,1],[1,2,0],[2,0,1],[2,1,0]],dtype=np.int64)
@njit(inline='always')
def move(x,t,Z,V,S,L,H):
    if t>H[x]+1e-9:return 1e5
    t=max(t,L[x])
    if t<Z[3]:j=0 if t<Z[1] else (1 if t<Z[2] else 2)
    elif t<Z[5]:j=3 if t<Z[4] else 4
    else:j=5 if t<Z[6] else 6
    h=t+S[x]*V[j]
    if j<6 and h>Z[j+1]:h=Z[j+1]+(h-Z[j+1])*V[j+1]/V[j]
    return h
@njit(cache=True)
def completion(last,t,cargo,amount,D,Z,V,S,L,H):
    best=1e5;order=-1;back=0.
    for p in range(6 if amount==3 else (2 if amount==2 else 1)):
        u=last;h=t
        for k in range(amount):
            j=cargo[perm[p,k]]+n
            h=move(j,h+D[u,j],Z,V,S,L,H)
            u=j
            if h>Z[-1]:break
        if h+D[u,N]<=Z[-1]+1e-8:
            cost=h+.28*D[u,N]
            if cost<best:best=cost;order=p;back=h+D[u,N]
    return best,order,back
@njit(cache=True)
def eventbeam(start,begin,options,adjusted,D,Z,V,S,L,H,seed,width,tax,closeweight,scale):
    np.random.seed(seed)
    beams=np.full((width,40),N,dtype=np.int64)
    beams[0,:len(start)]=start
    num=1
    # At most 12 promising extensions per parent. The labels are rebuilt
    # at the next depth instead of relying on approximate cumulative scores.
    keep=12;M=width*keep
    nexts=np.empty((M,40),dtype=np.int64)
    marks=np.empty((M,3),dtype=np.int64)
    choice=np.empty(M,dtype=np.int64)
    rank=np.empty(M)
    service=np.empty(M,dtype=np.int64)
    count=0
    out=np.zeros((width*40,40),dtype=np.int16)
    stamp=np.full(n,-1,dtype=np.int64)
    tags=np.random.randint(1,1<<30,n).astype(np.int64)
    sig=np.zeros(M,dtype=np.int64)
    on=np.empty(3,dtype=np.int64);rest=on.copy()
    for level in range(len(start),34):
        countnext=0
        for b in range(num):
            j0=level*width+b
            row=beams[b]
            amount=0;load0=0;cash=0.;t=begin;u=N;identity=0
            for j in range(level):
                x=row[j]
                t=move(x,t+D[u,x],Z,V,S,L,H);u=x
                load0+=q[x]
                if x<n:
                    cash+=adjusted[x];stamp[x]=j0;on[amount]=x;amount+=1;identity+=tags[x]
                else:
                    for kk in range(amount):
                        if on[kk]==x-n:on[kk]=on[amount-1];amount-=1;break
            if t>Z[-1]:continue
            count0=countnext
            floor=-1.e7
            # Deliveries or any allowed new pickup can be the next event.
            for j in range(amount+len(options)):
                if j<amount:x=on[j]+n
                else:
                    x=options[j-amount]
                    if load0+q[x]>7 or stamp[x]==j0:continue
                h=move(x,t+D[u,x],Z,V,S,L,H)
                if h>Z[-1]:continue
                money=cash+(adjusted[x] if x<n else 0.)
                if money-tax*h+scale<floor:continue
                m=0
                for y in range(amount):
                    if on[y]+n!=x:rest[m]=on[y];m+=1
                if x<n:rest[m]=x;m+=1
                metric,code,returned=completion(x,h,rest,m,D,Z,V,S,L,H)
                if code<0 or level+1+m>38:continue
                value=money-tax*((1-closeweight)*h+closeweight*metric)+scale*np.random.random()
                if value<=floor:continue
                if countnext<count0+keep:
                    pos=countnext;countnext+=1
                else:
                    pos=count0
                    for kk in range(count0+1,countnext):
                        if rank[kk]<rank[pos]:pos=kk
                choice[pos]=code;rank[pos]=value
                sig[pos]=identity+(tags[x] if x<n else 0)
                nexts[pos,:level]=row[:level];nexts[pos,level]=x
                service[pos]=m
                for y in range(m):marks[pos,y]=rest[y]
                if countnext==count0+keep:
                    floor=rank[count0]
                    for kk in range(count0+1,countnext):floor=min(floor,rank[kk])
        if not countnext:break
        order=np.argsort(-rank[:countnext])
        num=0
        pernode=np.zeros(N,dtype=np.int32)
        hist=np.zeros(width,dtype=np.int64)
        for p in order:
            x=nexts[p,level]
            if pernode[x]>=max(4,width//9):continue
            same=False
            for z in range(num):
                if hist[z]==sig[p] and beams[z,level]==x:same=True;break
            if same:continue
            hist[num]=sig[p];pernode[x]+=1
            beams[num,:level+1]=nexts[p,:level+1]
            m=service[p];k=level+1+m
            if k>=14 and (m==0 or num<max(4,width//3)):
                out[count,0]=k
                out[count,1:level+2]=beams[num,:level+1]
                for y in range(m):out[count,level+2+y]=marks[p,perm[choice[p],y]]+n
                count+=1
            num+=1
            if num>=width:break
    return out[:count]
def mirror():
    # Virtual pickup i is physical delivery i+n and vice versa.
    order=np.r_[np.arange(n,N),np.arange(n),N]
    X=order[:N]
    Z=meter[-1]-meter[::-1]
    V=speed[::-1].copy()
    S=s[X]
    L=meter[-1]-np.interp(a['upper'][X]+S,br,meter)
    H=meter[-1]-np.interp(a['lower'][X]+S,br,meter)
    return order,D[order[:,None],order],Z,V,S,L,H
def convert(rows,order):
    src=rows.copy()
    for h in np.unique(src[:,0]):
        sel=src[:,0]==h
        src[sel,1:h+1]=order[rows[sel,1:h+1][:,::-1]]
    return src
def build_events(init,price,owner,hot,priority,rng,seed,reps=100,width=70):
    order,dist,Z,V,S,L,H=mirror()
    originals=convert(init,order)
    unclaimed=np.flatnonzero(owner==36)
    v=evaluate(init,D)
    pack=[]
    for turn in range(reps):
        k=int(rng.choice(len(init),p=(.18+hot)/(.18+hot).sum()))
        selected=rng.choice(len(init),size=int(rng.integers(3,12)),replace=False)
        allowed=np.zeros(37,bool);allowed[selected]=True;allowed[k]=True
        rank=priority[unclaimed]*.63+profit[unclaimed]*.35+rng.gumbel(0,3.,len(unclaimed))
        mask=allowed[owner]
        mask[unclaimed[np.argsort(-rank)[:90]]]=True
        opts=np.flatnonzero(mask)
        reward=profit-rng.uniform(.65,1.05)*price+rng.uniform(0,.25)*priority
        reward[owner==k]+=rng.uniform(.2,3.)
        reward[owner==36]+=rng.uniform(.1,1.5)
        if turn%2:
            pars=(dist,Z,V,S,L,H)
            source=originals[k]
            income=sum(profit[x] for x in init[k,1:init[k,0]+1] if x<n)
            ret=(income-2.3-v[k])/.36
            begin=meter[-1]-np.interp(min(100.,ret+rng.uniform(0.,5.)),br,meter)
        else:
            pars=(D,meter,speed,s,lo,hi)
            source=init[k];begin=0.
        ll=int(rng.integers(2,max(3,int(source[0])-5))) if rng.random()<.87 else 0
        parts=eventbeam(source[1:1+ll].astype(np.int64),begin,opts,reward,*pars,
                        seed+turn,width,rng.uniform(.91,1.46),rng.uniform(.67,.99),rng.uniform(1.,4.2))
        if not len(parts):continue
        if turn%2:parts=convert(parts,order)
        pack.append(parts)
    out=np.vstack(pack) if pack else np.empty((0,40),dtype=np.int16)
    if len(out)>28000:
        vals=evaluate(out,D)
        picks=(np.arange(40)[None,:]>0)&(np.arange(40)[None,:]<=out[:,0,None])&(out<n)
        net=vals-np.sum(np.where(picks,price[out%n],0),axis=1)
        out=out[np.argpartition(-net,27999)[:28000]]
    return out


