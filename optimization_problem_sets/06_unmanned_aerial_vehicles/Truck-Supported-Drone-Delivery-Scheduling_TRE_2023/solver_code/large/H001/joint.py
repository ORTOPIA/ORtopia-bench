"""Focused perturbation and cross-team repricing."""
from wide import *
@njit(cache=True)
def fragment(r,o,n,i,near,customer,T,F,due):
    # Keep flights entering and exiting this pair of arcs. Re-optimize
    # interior assignments and choose a new middle rendezvous.
    if i==0 or i>=n:return False
    w=np.empty(4,np.int32)
    size=0
    for j in range(i-1,i+1):
        for h in range(2):
            x=o[j,h]
            if x<0 or (j==i and contains(o,i-1,x)):continue
            if i>1 and contains(o,i-2,x):continue
            if i+1<n and contains(o,i+1,x):continue
            w[size]=x;size+=1
    if size<1:return False
    for j in range(i-1,i+1):
        for h in range(2):
            if o[j,h] in w[:size]:o[j,h]=-1
    occ=np.empty(4,np.int32);num=0
    for z in range(4):
        if o[i-1+z//2,z%2]<0:occ[num]=z;num+=1
    for j in range(size):
        k=np.random.randint(j,num)
        occ[j],occ[k]=occ[k],occ[j]
        z=occ[j]
        o[i-1+z//2,z%2]=w[j]
    old=r[i];winner=old;lowest=energy(r,o,n,T,F,due)
    for q in range(7):
        if q<3:v=near[old,np.random.randint(1,15)]
        else:v=customer[w[np.random.randint(size)],np.random.randint(12)]
        if v<=0 or v>=len(T)-1 or v in r[:n]:continue
        r[i]=v
        score=energy(r,o,n,T,F,due)
        if score<lowest-1.e-9:lowest=score;winner=v
    r[i]=winner
    return True

@njit(cache=True)
def coupled(r,o,l,k,x,y,T,F,due,near,customer):
    # Remove one or two orders. Independently price all nearby synchronized
    # or overlapping deliveries on the opposite truck, including new stops.
    q=1-k
    donor=donor_info(r,o,l,F)[0]
    for idx in range(2):
        p=k if idx==0 else q
        c=x if idx==0 else y
        if c<0:continue
        for j in range(l[p]):
            for h in range(2):
                if o[p,j,h]==c:o[p,j,h]=-1
        l[p]=compact(r[p],o[p],l[p])
    for idx in range(2):
        p=q if idx==0 else k
        c=x if idx==0 else y
        if c<0:continue
        if l[p]>=275:return False
        t=times(r[p],o[p],l[p],T,F,due)
        cost0=energy(r[p],o[p],l[p],T,F,due)
        delta,mode,i,j,h,v=quote(r[p],o[p],l[p],c,T,F,due,near,customer,donor,t,cost0,6)
        if mode<0:return False
        l[p]=put(r[p],o[p],l[p],c,mode,i,j,h,v)
    return True

@njit(cache=True)
def joint_anneal(rr,oo,ll,T,F,due,demand,near,customer,seed,steps,theta,focus):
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
    crosscount=0;committed=0
    for it in range(steps):
        k=np.random.randint(2)
        n=l[k];i=np.random.randint(n)
        if np.random.rand()<focus:i=np.random.randint(min(24,n))
        h=np.random.randint(2);x=o[k,i,h]
        u=np.random.randint(30)
        m=n;d=0;other=False
        q=k
        a=r[k].copy();b=o[k].copy()
        v=o[1-k].copy()
        repriced=False
        temp_r=r[1-k]
        w=l[1-k]
        if x>=0 and np.random.rand()<.002:
            q=1-k
            y=-1;crosscount+=1
            if np.random.rand()<.63:
                value=1.e20
                for j in range(l[q]):
                    for jh in range(2):
                        yc=o[q,j,jh]
                        if yc<0:continue
                        z=F[r[q,j],x]+F[r[k,i],yc]-F[r[q,j],yc]+1.25*np.random.rand()
                        if z<value:value=z;y=yc
            rr0=r.copy();oo0=o.copy();ll0=l.copy()
            if not coupled(rr0,oo0,ll0,k,x,y,T,F,due,near,customer):continue
            d=-demand[x]
            if y>=0:d+=demand[y]
            a=rr0[k];b=oo0[k];m=ll0[k]
            temp_r=rr0[q];v=oo0[q];w=ll0[q]
            other=True;repriced=True
        elif u<5:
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
        elif u==27:
            if not i or i>=n-1:continue
            j=min(n-1,i+np.random.randint(1,4))
            a[i],a[j]=a[j],a[i]
        else:
            if not fragment(a,b,n,i,near,customer,T,F,due):continue
        m=compact(a,b,m)
        z1=energy(a,b,m,T,F,due);z2=val[1-k]
        if other:
            if not repriced:temp_r=r[1-k].copy()
            w=compact(temp_r,v,w)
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
            if repriced:committed+=1
        val[k]=z1;val[1-k]=z2
        load[k]+=d;load[1-k]-=d
        acc+=1
        if excess==0 and z1+z2<best-1e-8:
            best=z1+z2;br=r.copy();bo=o.copy();bl=l.copy();win+=1
    return br,bo,bl,best+9.8,acc,win,crosscount,committed

def save_stage(sol,method,seed,folder,prior):
    """Store a strictly checked plan without replacing previous rounds."""
    mem=io.BytesIO()
    np.savez_compressed(mem,**sol)
    stage=folder/'pending.json'
    stage.write_text(json.dumps(dict(npz_base64=base64.b64encode(mem.getvalue()).decode('ascii'))),encoding='ascii')
    detail=replay(stage)
    data=dict(id='P0189-large',case='H001',sense='min',input_hashes=HASHES,upper_bound=detail['strict']['objective'],prior=prior,solution='candidate.json',verification='python -B verify.py '+folder.name,scope='Feasible upper bound only. All 138 registered H001 customers and both trucks. Temporary overload is excluded from every submitted solution.',method=method,seed=seed,run=folder.name,**detail)
    sub=folder/('best_%.9f'%data['upper_bound'])
    sub.mkdir(exist_ok=True)
    (sub/'candidate.json').write_bytes(stage.read_bytes())
    dump(sub/'result.json',data)
    dump(sub/'strict.json',detail['strict'])
    stage.replace(folder/'candidate.json')
    dump(folder/'result.json',data)
    dump(folder/'strict.json',detail['strict'])
    return data['upper_bound']

def run(seconds,seed,rid):
    start=time.monotonic()
    stop=start+seconds-6
    def elapsed():return round(time.monotonic()-start,3)
    rng=np.random.default_rng(seed)
    best=prior=baseline()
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
        focus=[.20,.33,.6,.05,.45,.67][it%6]
        r,o,l,val,acc,win,count,committed=joint_anneal(R,O,L,T,F,due,a['demand'],near,order,seed+it,steps,temp,focus)
        dt=time.monotonic()-t
        print(elapsed(),'trial',it,steps,acc,win,val,l,'crosses',count,committed,flush=True)
        info=dict(seed=seed+it,steps=steps,temp=temp,focus=focus,value=val,improvements=win,accepted=acc,crosses=count,committed=committed)
        params['cycles'].append(info)
        if it:steps=max(200,min(3000000,int(min(6.,max(0.,stop-time.monotonic())*.5)*steps/max(.001,dt))))
        else:steps=200000
        if val<best-1.e-8:
            r=list(r);o=[color(x,int(y))for x,y in zip(o,l)];l=list(map(int,l))
            assert abs(cost(r,o,l)-val)<1.e-7
            rep=save_stage(encode(r,o,l),'Annealed interval fusion, endpoint shifts and payload-relaxed transfers',seed+it,folder,prior)
            assert abs(rep-val)<1.e-7
            rr,oo,ll,best=r,o,l,rep
            print(elapsed(),'strict',best,flush=True)
        if time.monotonic()<stop-5 and (win or it%4==3):
            r=[x.copy() for x in rr];o=[x.copy()for x in oo];l=ll.copy()
            if (it>=1 and time.monotonic()<stop-20) or (it>=4 and time.monotonic()<stop-6):
                info['wide']=rebeam(r,o,l,rng,seed+it,count=6,width=360)
                print(elapsed(),'wide',sum(s['delta']for s in info['wide']),flush=True)
            tune(r,o,l,P=64)
            simplify(r,o,l,rng,360,float('inf'))
            val=cost(r,o,l)
            info['polished']=val
            if val<best-1e-8:
                rep=save_stage(encode(r,o,l),'Annealed interval fusion plus full route retuning',seed+it,folder,prior)
                assert abs(rep-val)<1e-7
                rr,oo,ll,best=r,o,l,rep
                print(elapsed(),'strict polish',best,flush=True)
        info['record']=best
        dump(folder/'plan.json',params)
    if not (folder/'result.json').exists():
        save_stage(encode(rr,oo,ll),'No improving move. Original fully re-encoded and rechecked.',seed,folder,prior)
    print(elapsed(),'exit',best,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])



