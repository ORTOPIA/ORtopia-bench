"""Fixed-state perturbations on interval occupancy with variable truck length.
Drone colors are assigned only when exporting a complete path."""
from ruin import *
@njit(cache=True)
def fuse(r,o,n,j):
    # Remove one stop. At most four distinct flights touch the stop;
    # flights confined to the two adjacent edges must all be retained.
    if j==0 or j>=n:return False
    live=np.empty(4,np.int32);obliged=np.empty(4,np.uint8);sz=0;required=0
    for t in range(2):
        for h in range(2):
            c=o[j-1+t,h]
            if c<0 or (t==1 and contains(o,j-1,c)):continue
            p=j>1 and contains(o,j-2,c)
            q=j+1<n and contains(o,j+1,c)
            mandatory=(p==q)
            live[sz]=c;obliged[sz]=mandatory;sz+=1
            required+=mandatory
    if required>2:return False
    o[j-1,0]=-1;o[j-1,1]=-1
    loc=0
    for z in range(sz):
        if obliged[z]:
            o[j-1,loc]=live[z];loc+=1
    if sz>required and loc<2:
        a=np.random.randint(sz)
        for z in range(sz):
            ix=(a+z)%sz
            if not obliged[ix] and np.random.rand()<.6:
                o[j-1,loc]=live[ix];loc+=1
                if loc==2:break
    for t in range(j,n):
        r[t]=r[t+1]
        o[t,0]=o[t+1,0];o[t,1]=o[t+1,1]
    return True
@njit(cache=True)
def slot_change(r,o,n,i,h,nearest,norder,T):
    if n>=278:return False
    # Split edge. Existing launches may start later, recoveries earlier.
    x=o[i,0];y=o[i,1]
    if x<0 and y<0:return False
    k=x if h==0 else y
    if k<0:k=max(x,y)
    side=np.random.randint(2)
    if np.random.rand()<.55:v=nearest[r[i+side],np.random.randint(1,12)]
    else:v=norder[k,np.random.randint(12)]
    if v<=0 or v>=len(T)-1 or v in r[:n]:return False
    for j in range(n,i,-1):
        r[j+1]=r[j];o[j,0]=o[j-1,0];o[j,1]=o[j-1,1]
    r[i+1]=v
    anymod=False
    for h0 in range(2):
        c=o[i,h0]
        if c<0:continue
        release0=i==0 or not contains(o,i-1,c)
        release1=i+1==n or not contains(o,i+2,c)
        if release0 and release1:
            o[i+np.random.randint(2),h0]=-1;anymod=True
        elif release0 and np.random.rand()<.85:
            o[i,h0]=-1;anymod=True
        elif release1 and np.random.rand()<.85:
            o[i+1,h0]=-1;anymod=True
    return anymod
@njit(cache=True)
def roll(o,n,i,h):
    # Replace or add the endpoint of a flight at a neighboring edge.
    x=o[i,h]
    if x>=0:
        if i>0 and contains(o,i-1,x):
            if i+1<n and contains(o,i+1,x):return False
            k=i+1
        elif i+1<n and contains(o,i+1,x):k=i-1
        else:return False
        if k<0 or k>=n or np.random.rand()<.4:
            o[i,h]=-1;return True
        p=o[k,0];q=o[k,1]
        if p<0 and q<0:
            o[i,h]=-1;return True
        o[i,h]=p if q<0 or (p>=0 and np.random.rand()<.5) else q
    else:
        k=i-1 if np.random.rand()<.5 else i+1
        if k<0 or k>=n:return False
        p=o[k,0];q=o[k,1]
        if p<0 and q<0:return False
        o[i,h]=p if q<0 or (p>=0 and np.random.rand()<.5) else q
    return o[i,h]!=o[i,1-h]
@njit(cache=True)
def relocate(o,n,i,h,dst,m,j):
    x=o[i,h]
    if x<0:return False
    if dst[j,0]>=0 and dst[j,1]>=0:return False
    stop=min(m,j+1+np.random.randint(3))
    for z in range(n):
        for b in range(2):
            if o[z,b]==x:o[z,b]=-1
    for z in range(j,stop):
        if dst[z,0]>=0 and dst[z,1]>=0:break
        dst[z,0 if dst[z,0]<0 else 1]=x
    return True
@njit(cache=True)
def spatial(r,o,n,i,h,near,customer,T):
    if i<=0 or i>=n:return False
    if np.random.rand()<.5:
        c=o[i-np.random.randint(2),h]
        if c<0:return False
        v=customer[c,np.random.randint(20)]
    else:v=near[r[i],np.random.randint(1,24)]
    if v<=0 or v>=len(T)-1 or v in r[:n]:return False
    r[i]=v
    return True

@njit(cache=True)
def anneal(rr,oo,ll,T,F,due,demand,near,customer,seed,steps,theta):
    np.random.seed(seed)
    r=rr.copy();o=oo.copy();l=ll.copy()
    load=np.zeros(2,np.int32);val=np.empty(2)
    for k in range(2):
        for i in range(l[k]):
            for h in range(2):
                x=o[k,i,h]
                if x>=0 and (i==0 or not contains(o[k],i-1,x)):load[k]+=demand[x]
        val[k]=energy(r[k],o[k],l[k],T,F,due)
    br=r.copy();bo=o.copy();bl=l.copy();best=val[0]+val[1]
    acc=0;win=0
    for it in range(steps):
        k=np.random.randint(2)
        n=l[k];i=np.random.randint(n)
        h=np.random.randint(2);x=o[k,i,h]
        u=np.random.randint(28)
        m=n;d=0;other=False
        q=k
        a=r[k].copy();b=o[k].copy()
        v=o[1-k].copy()
        if u<5:
            if not spatial(a,b,n,i,h,near,customer,T):continue
        elif u<10:
            if not roll(b,n,i,h):continue
        elif u<14:
            if not slot_change(a,b,n,i,h,near,customer,T):continue
            m=n+1
        elif u<18:
            if not fuse(a,b,n,i):continue
            m=n-1
        elif u<22:
            if x<0:continue
            q=k if u<21 else 1-k
            if q==k:
                j=min(max(0,i+np.random.randint(-7,8)),m-1)
                if not relocate(b,n,i,h,b,n,j):continue
            else:
                p=0;mincost=1e9
                for z in range(l[q]):
                    c=F[r[q,z],x]+F[r[q,z+1],x]+.65*np.random.rand()
                    if c<mincost:p=z;mincost=c
                if not relocate(b,n,i,h,v,l[q],p):continue
                d=-demand[x];other=True
        elif u<27:
            if x<0:continue
            q=k if u<25 else 1-k
            j=np.random.randint(l[q])
            if q==k:j=min(n-1,max(0,i+np.random.randint(-6,7)))
            else:
                cmin=1.e9
                for z in range(l[q]):
                    c=F[r[q,z],x]+F[r[q,z+1],x]+.65*np.random.rand()
                    if c<cmin:j=z;cmin=c
            y=o[q,j,np.random.randint(2)]
            if y<0 or y==x:continue
            for z in range(n):
                for p in range(2):
                    if b[z,p]==x:b[z,p]=y
                    elif q==k and b[z,p]==y:b[z,p]=x
            if q!=k:
                for z in range(l[q]):
                    for p in range(2):
                        if v[z,p]==y:v[z,p]=x
                d=demand[y]-demand[x];other=True
        else:
            if not i or i>=n-1:continue
            j=min(n-1,i+np.random.randint(1,4))
            a[i],a[j]=a[j],a[i]
        m=compact(a,b,m)
        z1=energy(a,b,m,T,F,due);z2=val[1-k];w=l[1-k]
        temp_r=r[1-k]
        if other:
            temp_r=r[1-k].copy()
            w=compact(temp_r,v,l[1-k])
            z2=energy(temp_r,v,w,T,F,due)
        excess=max(0,load[k]+d-197,load[1-k]-d-197)
        current=max(0,load[k]-197,load[1-k]-197)
        temp=theta*.01**(it/steps)
        penalty=.04+.55*(it/steps)**2
        change=z1+z2-val[0]-val[1]+penalty*(excess-current)
        if change>0 and np.random.rand()>np.exp(-change/temp):continue
        r[k]=a;o[k]=b;l[k]=m
        if other:
            o[1-k]=v;r[1-k]=temp_r;l[1-k]=w
        val[k]=z1;val[1-k]=z2
        load[k]+=d;load[1-k]-=d
        acc+=1
        if excess==0 and z1+z2<best-1e-8:
            best=z1+z2;br=r.copy();bo=o.copy();bl=l.copy();win+=1
    return br,bo,bl,best+9.8,acc,win

def run(seconds,seed,rid):
    start=time.monotonic()
    stop=start+seconds-6
    def elapsed():return round(time.monotonic()-start,3)
    rng=np.random.default_rng(seed)
    best=baseline()
    folder=ROOT/'archive'/rid
    folder.mkdir(exist_ok=False,parents=True)
    (folder/'start.json').write_bytes((ROOT/'candidate.json').read_bytes())
    params=dict(seconds=seconds,seed=seed,prior=best,start_sha256=hashlib.sha256((folder/'start.json').read_bytes()).hexdigest(),cycles=[])
    rr,oo,ll=decode(readfile(folder/'start.json'))
    near=np.argsort(T,axis=1)[:,:32].astype(np.int32)
    order=np.argsort(F.T,axis=1)[:,:24].astype(np.int32)
    print('initial',best,flush=True)
    steps=3000
    for it in range(150):
        if time.monotonic()>stop:break
        t=time.monotonic()
        R=np.array([x[:300]for x in rr],np.int32)
        O=np.array([x[:300]for x in oo],np.int32)
        L=np.array(ll,np.int64)
        temp=[.06,.14,.08,.11,.035,.16,.04][it%7]
        r,o,l,val,acc,win=anneal(R,O,L,T,F,due,a['demand'],near,order,seed+it,steps,temp)
        dt=time.monotonic()-t
        print(elapsed(),'trial',it,steps,acc,win,val,l,flush=True)
        info=dict(seed=seed+it,steps=steps,temp=temp,value=val,improvements=win,accepted=acc)
        params['cycles'].append(info)
        if it:steps=max(200,min(3000000,int(min(6.,max(0.,stop-time.monotonic())*.5)*steps/max(.001,dt))))
        else:steps=200000
        if val<best-1.e-8:
            r=list(r);o=[color(x,int(y))for x,y in zip(o,l)];l=list(map(int,l))
            assert abs(cost(r,o,l)-val)<1.e-7
            rep=save(encode(r,o,l),'Annealed interval fusion, endpoint shifts and payload-relaxed transfers',seed+it,rid)
            assert abs(rep-val)<1.e-7
            rr,oo,ll,best=r,o,l,rep
            print(elapsed(),'strict',best,flush=True)
        if time.monotonic()<stop-4 and (win or it%4==3):
            r=[x.copy() for x in rr];o=[x.copy()for x in oo];l=ll.copy()
            tune(r,o,l,P=64)
            simplify(r,o,l,rng,360,float('inf'))
            val=cost(r,o,l)
            info['polished']=val
            if val<best-1e-8:
                rep=save(encode(r,o,l),'Annealed interval fusion plus full route retuning',seed+it,rid)
                assert abs(rep-val)<1e-7
                rr,oo,ll,best=r,o,l,rep
                print(elapsed(),'strict polish',best,flush=True)
        info['record']=best
        dump(folder/'plan.json',params)
    if not (folder/'result.json').exists():
        for f in ['result.json','candidate.json','strict.json']:(folder/f).write_bytes((ROOT/f).read_bytes())
    print(elapsed(),'exit',best,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])


