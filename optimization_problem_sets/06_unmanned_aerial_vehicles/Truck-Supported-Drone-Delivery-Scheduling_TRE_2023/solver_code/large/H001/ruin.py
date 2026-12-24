"""Interval-based destroy and repair, no fixed synchronization boundaries.
One column of o is a seat on the current road edge. Adjacent edges need not
use the same column for a continuing customer. Recolor at the end only."""
from batch import *
@njit(cache=True)
def energy(r,o,n,T,F,due):
    z=0.;t=0.;p=-1;q=-1;ap=0.;aq=0.
    for i in range(n):
        u=r[i];v=r[i+1]
        x=o[i,0];y=o[i,1]
        a=0.;b=0.
        if x>=0:
            if x==p:a=ap
            elif x==q:a=aq
            else:
                a=t+F[u,x]
                z+=.83*F[u,x]+1.95*max(0.,a-due[x])
        if y>=0:
            if y==p:b=ap
            elif y==q:b=aq
            else:
                b=t+F[u,y]
                z+=.83*F[u,y]+1.95*max(0.,b-due[y])
        z+=1.18*T[u,v];t+=T[u,v]
        if x>=0 and (i+1==n or (x!=o[i+1,0] and x!=o[i+1,1])):
            t=max(t,a+F[v,x]);z+=.83*F[v,x]
        if y>=0 and (i+1==n or (y!=o[i+1,0] and y!=o[i+1,1])):
            t=max(t,b+F[v,y]);z+=.83*F[v,y]
        p=x;q=y;ap=a;aq=b
    return z
def color(o,n):
    o=o.copy()
    for i in range(1,n):
        if (o[i,0]>=0 and o[i-1,1]==o[i,0]) or (o[i,1]>=0 and o[i-1,0]==o[i,1]):
            o[i,0],o[i,1]=o[i,1],o[i,0]
    return o
@njit(cache=True,inline='always')
def contains(o,i,c):
    return c>=0 and (o[i,0]==c or o[i,1]==c)
@njit(cache=True)
def compact(r,o,n):
    # Remove all stops that no longer host a launch or a landing.
    p=0
    for j in range(1,n):
        a,b=o[j,0],o[j,1]
        if (a==o[p,0] and b==o[p,1]) or (a==o[p,1] and b==o[p,0]):continue
        p+=1
        r[p]=r[j];o[p,0]=a;o[p,1]=b
    r[p+1]=r[n]
    return p+1
@njit(cache=True)
def trim(r,o,n,T,F,due,visits,nearest,passes):
    best=energy(r,o,n,T,F,due)
    for p in range(passes):
        progress=False
        for j in range(1,n):
            if not visits[r[j]] and p==0:continue
            old=r[j];win=old
            for a in range(1,10):
                v=nearest[old,a]
                if v==0 or v==len(T)-1:continue
                if v in r[:n]:continue
                r[j]=v
                val=energy(r,o,n,T,F,due)
                if val<best-1e-9:best=val;win=v;progress=True
            r[j]=win
            for d in range(2):
                x=j-d;y=j-(1-d)
                for h in range(2):
                    u=o[x,h]
                    other=x+(x-y)
                    if u>=0 and (not contains(o,y,u) or (0<=other<n and contains(o,other,u))):continue
                    sel=u
                    for k in range(-1,2):
                        target=-1 if k<0 else o[y,k]
                        if target>=0 and (target==u or target==o[x,1-h]):continue
                        o[x,h]=target
                        val=energy(r,o,n,T,F,due)
                        if val<best-1e-9:best=val;sel=target;progress=True
                    o[x,h]=sel
        n=compact(r,o,n)
        if not progress:break
    return n

def optimize_ruin(seconds,seed,rid):
    from scipy.spatial.distance import cdist
    start=time.monotonic()
    stop=start+seconds-6
    def elapsed():return round(time.monotonic()-start,2)
    best=baseline()
    folder=ROOT/'archive'/rid
    folder.mkdir(exist_ok=False,parents=True)
    (folder/'start.json').write_bytes((ROOT/'candidate.json').read_bytes())
    params=dict(seconds=seconds,seed=seed,run=rid,prior=best,start_sha256=hashlib.sha256((folder/'start.json').read_bytes()).hexdigest(),cycles=[])
    dump(folder/'plan.json',params)
    rr,oo,ll=decode(readfile(ROOT/'candidate.json'))
    near=np.argsort(T,axis=1)[:,:20].astype(np.int32)
    order=np.argsort(F.T,axis=1)[:,:20].astype(np.int32)
    dist=cdist(a['home'],a['home'])
    print('initial',best,flush=True)
    steps=24
    rng=np.random.default_rng(seed)
    for it in range(300):
        if time.monotonic()>=stop:break
        t=time.monotonic()
        R=np.array([x[:300]for x in rr],np.int32)
        O=np.array([x[:300]for x in oo],np.int32)
        L=np.array(ll,np.int64)
        temp=[.015,.045,.12,.22,.065,.025,.08][it%7]
        r,o,l,val,n,ac=cycle(R,O,L,T,F,due,a['demand'],near,order,dist,steps,seed+it,temp)
        dt=time.monotonic()-t
        log=dict(seed=seed+it,steps=steps,temp=temp,value=val,improvements=n,accepted=ac,polish=False)
        params['cycles'].append(log)
        print(elapsed(),'trial',it,steps,ac,n,val,l,flush=True)
        if it:steps=max(25,min(1400,int(min(5.,(stop-time.monotonic())*.45)*steps/max(.001,dt))))
        else:steps=200
        if val<best-1.e-8:
            r=list(r);o=[color(x,int(y)) for x,y in zip(o,l)];l=list(map(int,l))
            assert abs(cost(r,o,l)-val)<1.e-7
            rep=save(encode(r,o,l),'Cross-synchronization destroy and repair with regret-cost insertion and residual load subset DP',seed+it,rid)
            assert abs(rep-val)<1e-7
            rr,oo,ll,best=r,o,l,rep
            print(elapsed(),'strict',best,flush=True)
        if time.monotonic()<stop-3 and (n or it%6==4):
            log['polish']=True
            r=[x.copy()for x in rr];o=[x.copy()for x in oo];l=ll.copy()
            tune(r,o,l,P=57)
            simplify(r,o,l,rng,260,float('inf'))
            val=cost(r,o,l)
            log['polished']=val
            if val<best-1.e-8:
                rep=save(encode(r,o,l),'Post-ruin joint route and interval polishing',seed+it,rid)
                assert abs(rep-val)<1.e-7
                rr,oo,ll,best=r,o,l,rep
                print(elapsed(),'strict polish',best,flush=True)
        log['record']=best
        dump(folder/'plan.json',params)
    if not (folder/'result.json').exists():
        for f in ['result.json','candidate.json','strict.json']:(folder/f).write_bytes((ROOT/f).read_bytes())
    print(elapsed(),'exit',best,flush=True)


@njit(cache=True)
def rebuild(r,o,l,drop,T,F,due,dem,nearest,norder,donor,breadth,passes,noise):
    m=len(drop)
    active=np.ones(m,np.uint8)
    q=len(due)
    selected=np.zeros(q,np.uint8)
    for c in drop:selected[c]=1
    free=np.full(2,197,np.int64)
    visits=np.zeros((2,len(T)),np.uint8)
    for k in range(2):
        for i in range(l[k]):
            for h in range(2):
                c=o[k,i,h]
                if c<0:continue
                if selected[c]:
                    o[k,i,h]=-1
                    for j in range(max(i-1,0),min(i+3,l[k]+1)):visits[k,r[k,j]]=1
                elif i==0 or not contains(o[k],i-1,c):free[k]-=dem[c]
        l[k]=compact(r[k],o[k],l[k])
    deltas=np.full((2,m),1e8)
    plan=np.zeros((2,m,5),np.int32)
    changed=-1
    for left in range(m,0,-1):
        for k in range(2):
            if changed!=-1 and k!=changed:continue
            t=times(r[k],o[k],l[k],T,F,due)
            z=energy(r[k],o[k],l[k],T,F,due)
            for j in range(m):
                if not active[j]:continue
                c=drop[j]
                if dem[c]>free[k]:
                    deltas[k,j]=1.e8
                    continue
                val,a,b,f,e,g=quote(r[k],o[k],l[k],c,T,F,due,nearest,norder,donor,t,z,breadth)
                deltas[k,j]=val
                plan[k,j,0]=a;plan[k,j,1]=b;plan[k,j,2]=f;plan[k,j,3]=e;plan[k,j,4]=g
        high=-1e12;who=-1;dest=-1
        for j in range(m):
            if not active[j]:continue
            bits=1
            for u in range(m):
                if u!=j and active[u]:bits|=bits<<dem[drop[u]]
            c=drop[j]
            pair=np.full(2,1.e8)
            for k in range(2):
                if free[k]<dem[c] or deltas[k,j]>1.e7:continue
                cap=free[k]-dem[c]
                # Remaining subset assigned to team k must use all but at most
                # five units of its residual capacity (389 out of 394 total).
                if (bits>>max(cap-5,0)) & ((1<<(min(cap,5)+1))-1):
                    pair[k]=deltas[k,j]+noise*np.random.rand()
            if min(pair[0],pair[1])>1.e7:return False
            idx=0 if pair[0]<pair[1] else 1
            regret=min(pair[1-idx]-pair[idx],4.)-.15*pair[idx]+.4*np.random.rand()
            if regret>high:
                high=regret;who=j;dest=idx
        if who<0:return False
        k=dest;c=drop[who];active[who]=0
        free[k]-=dem[c]
        a,b,f,e,g=plan[k,who]
        l[k]=put(r[k],o[k],l[k],c,a,b,f,e,g)
        for i in range(max(0,b-2),min(l[k]+1,b+4)):visits[k,r[k,i]]=1
        changed=k
    for k in range(2):
        if visits[k].sum()>0:
            l[k]=trim(r[k],o[k],l[k],T,F,due,visits[k],nearest,passes)
    return True
@njit(cache=True)
def donor_info(r,o,l,F):
    q=F.shape[1];P=np.full((q,2),-1,np.int32)
    seq=np.full((2,q),-1,np.int32);num=np.zeros(2,np.int32)
    team=np.zeros(q,np.int32)
    for k in range(2):
        for i in range(l[k]):
            for h in range(2):
                c=o[k,i,h]
                if c<0:continue
                if P[c,0]<0:
                    P[c,0]=r[k,i];seq[k,num[k]]=c;num[k]+=1;team[c]=k
                P[c,1]=r[k,i+1]
    return P,seq,num,team
@njit(cache=True)
def cycle(rr,oo,ll,T,F,due,dem,nearest,norder,dist,steps,seed,temp):
    np.random.seed(seed)
    r=rr.copy();o=oo.copy();l=ll.copy()
    current=energy(r[0],o[0],l[0],T,F,due)+energy(r[1],o[1],l[1],T,F,due)
    best=current;changed=0;accepted=0
    donors,seq,num,team=donor_info(r,o,l,F)
    q=len(due)
    for it in range(steps):
        g=np.random.randint(8)
        c=np.random.randint(q)
        if g==6 or g==7:
            for trial in range(3):
                e=np.random.randint(q)
                if F[donors[e,0],e]+F[donors[e,1],e]>F[donors[c,0],c]+F[donors[c,1],c]:c=e
        k=team[c];n=np.random.randint(1,10)
        if g==2 or g==3 or g==7:
            score=np.empty(q)
            for j in range(q):
                score[j]=dist[c,j]+.07*np.random.rand()
                if g==3 and team[j]==k:score[j]+=.06
            score[c]=-1.
            drop=np.argsort(score)[:n].astype(np.int32)
        elif g==5:
            drop=np.random.permutation(q)[:n].astype(np.int32)
        else:
            i=0
            while i<num[k] and seq[k,i]!=c:i+=1
            a=max(0,min(num[k]-n,i-np.random.randint(n)))
            drop=seq[k,a:a+n].copy()
        if n>12:continue
        x=r.copy();y=o.copy();z=l.copy()
        if not rebuild(x,y,z,drop,T,F,due,dem,nearest,norder,donors,np.random.randint(3,8),1 if np.random.rand()<.8 else 2,.07+temp*.65):continue
        val=energy(x[0],y[0],z[0],T,F,due)+energy(x[1],y[1],z[1],T,F,due)
        if val<current-1.e-8 or (val>current+1.e-8 and np.random.rand()<np.exp((current-val)/(temp*(1.-it/steps)+.001))):
            r=x;o=y;l=z;current=val;accepted+=1
            donors,seq,num,team=donor_info(r,o,l,F)
            if num[0]+num[1]!=q:raise ValueError('missing customer')
            for m in range(q):
                if donors[m,0]<0:raise ValueError('missing flight')
            if current<best-1e-8:
                best=current;rr=r.copy();oo=o.copy();ll=l.copy();changed+=1
    return rr,oo,ll,best+9.8,changed,accepted


@njit(cache=True)
def times(r,o,n,T,F,due):
    tt=np.zeros(n+1)
    served=np.zeros(len(due))
    for i in range(n):
        u=r[i];v=r[i+1]
        tt[i+1]=tt[i]+T[u,v]
        for h in range(2):
            c=o[i,h]
            if c<0:continue
            if i==0 or not contains(o,i-1,c):served[c]=tt[i]+F[u,c]
            if i+1==n or not contains(o,i+1,c):tt[i+1]=max(tt[i+1],served[c]+F[v,c])
    return tt
@njit(cache=True)
def split(r,o,n,j,u,c,d,h):
    for i in range(n,j,-1):
        r[i+1]=r[i]
        o[i,0]=o[i-1,0];o[i,1]=o[i-1,1]
    r[j+1]=u
    o[j+d,h]=c

@njit(cache=True)
def quote(r,o,n,c,T,F,due,nearest,norder,donor,ts,baseval,breadth):
    # Evaluate insertion in the whole current route, including flights spanning
    # old synchronization points and early returns / delayed launches.
    win=1.e8;wtype=-1;wi=0;wj=0;wh=0;wv=0
    rating=np.empty(n)
    for i in range(n):
        a=r[i];b=r[i+1]
        lower=min(F[a,c],F[b,c])
        rating[i]=1.66*lower+1.95*max(0.,ts[i]+lower-due[c])
    order=np.argsort(rating)
    for jj in range(min(n,breadth)):
        i=order[jj]
        # Any interval with a free seat on each edge. The drone can be
        # recolored at a rendezvous, so the free column need not be constant.
        cols=np.zeros(9,np.int32)
        depth=0
        for j in range(i,min(n,i+8)):
            h=0 if o[j,0]<0 else 1
            if o[j,h]>=0:break
            cols[j-i]=h;o[j,h]=c
            depth+=1
            z=energy(r,o,n,T,F,due)-baseval
            if z<win:
                win=z;wtype=0;wi=i;wj=j
        for j in range(depth):o[i+j,cols[j]]=-1
        # Replace a nonessential end of an existing long flight.
        for h in range(2):
            p=o[i,h]
            if p<0:continue
            left=i>0 and contains(o,i-1,p)
            right=i<n-1 and contains(o,i+1,p)
            if left!=right:
                o[i,h]=c
                z=energy(r,o,n,T,F,due)-baseval
                o[i,h]=p
                if z<win:
                    win=z;wtype=1;wi=i;wh=h
        # Split one existing edge and move one neighboring endpoint when needed.
        u=r[i];v=r[i+1]
        for side in range(2):
            p=u if side==0 else v
            for h in range(2):
                f=o[i,h]
                if h==1 and f<0 and o[i,0]<0:continue
                if side==0 and i>0 and contains(o,i-1,f):continue
                if side==1 and i+1<n and contains(o,i+1,f):continue
                rr=r.copy();oo=o.copy()
                split(rr,oo,n,i,p,c,side,h)
                for k in range(13):
                    if k<7:node=nearest[p,k+1]
                    elif k<11:node=norder[c,k-7]
                    else:node=donor[c,k-11]
                    if node<=0 or node>=len(T)-1 or node in r[:n]:continue
                    rr[i+1]=node
                    z=energy(rr,oo,n+1,T,F,due)-baseval
                    if z<win:
                        win=z;wtype=2;wi=i;wj=side;wh=h;wv=node
    return win,wtype,wi,wj,wh,wv
@njit(cache=True)
def put(r,o,n,c,mode,i,j,h,v):
    if mode==0:
        for k in range(i,j+1):
            col=0 if o[k,0]<0 else 1
            o[k,col]=c
    elif mode==1:o[i,h]=c
    else:
        split(r,o,n,i,v,c,j,h)
        n+=1
    return n



if __name__=='__main__':optimize_ruin(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
