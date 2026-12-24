"""Adaptive rendezvous along both complete truck routes.
Each drone takes an ordered list of customers. A dynamic program changes
launch and landing positions for both drones jointly, with a sparse set
of truck stops and optional deletion of intermediate visits.
"""
from joint import *
@njit(cache=True)
def table(center,seq,sizes,sites,T,F,due,weights,guard,radius,skip):
    # center[i,d] is the number of launch/landing events already executed at
    # boundary i, after landings and before new launches. Odd = aloft.
    l=sites.shape[0]-1
    width=sites.shape[1];q=len(weights);span=2*radius+1;b=span**2
    num=(l+1)*b*width*q
    pred=np.full(num,-1,np.int32)
    best=np.full(num,1.e16)
    cost=np.zeros(num)
    tick=np.zeros(num)
    arrive0=np.zeros(num)
    arrive1=np.zeros(num)
    seen=np.zeros((num,16),np.int64)
    zero=(radius*span+radius)*width*q
    pred[zero]=zero
    for i in range(1,l+1):
        for j in range(max(0,i-skip),i):
            for st in range(b):
                p=center[j,0]+st//span-radius
                r=center[j,1]+st%span-radius
                if p<0 or r<0 or p>2*sizes[0] or r>2*sizes[1]:continue
                for e in range(width):
                    u=sites[j,e]
                    if u<0:break
                    base=((j*b+st)*width+e)*q
                    for h in range(q):
                        prev=base+h
                        if pred[prev]<0:continue
                        t=tick[prev]
                        for np0 in range(p,min(2*sizes[0],p+2-p%2)+1):
                            id0=np0-center[i,0]+radius
                            if not (0<=id0<span) or (i==l and id0!=radius):continue
                            x=-1 if p%2==0 and p==np0 else seq[0,p//2]
                            first=arrive0[prev];initial=cost[prev]
                            if x>=0 and p%2==0:
                                first=t+F[u,x]
                                initial+=.83*F[u,x]+1.95*max(0.,first-due[x])
                            for np1 in range(r,min(2*sizes[1],r+2-r%2)+1):
                                id1=np1-center[i,1]+radius
                                if not 0<=id1<span or (i==l and id1!=radius):continue
                                y=-1 if r%2==0 and r==np1 else seq[1,r//2]
                                second=arrive1[prev];amount=initial
                                if y>=0 and r%2==0:
                                    second=t+F[u,y]
                                    amount+=.83*F[u,y]+1.95*max(0.,second-due[y])
                                # Destination surface. Customer chains chosen
                                # at the start of the arc cannot switch in flight.
                                dest=(i*b+id0*span+id1)*width*q
                                for index in range(width):
                                    v=sites[i,index]
                                    if v<0:break
                                    if (seen[prev,v//64]>>(v%64))&1:continue
                                    tt=t+T[u,v];val=amount+1.18*T[u,v]
                                    look=tt
                                    if x>=0:
                                        if np0%2==0:
                                            tt=max(tt,first+F[v,x]);val+=.83*F[v,x]
                                        else:look=max(look,first+F[v,x])
                                    if y>=0:
                                        if np1%2==0:
                                            tt=max(tt,second+F[v,y]);val+=.83*F[v,y]
                                        else:look=max(look,second+F[v,y])
                                    nt=tt+guard*max(0.,look-tt)
                                    for k in range(q):
                                        key=dest+index*q+k
                                        score=val+weights[k]*nt
                                        if score<best[key]-1.e-11:
                                            best[key]=score
                                            pred[key]=prev
                                            tick[key]=tt;cost[key]=val
                                            arrive0[key]=first;arrive1[key]=second
        # Retain one distinct representative for each sampled slope.
        begin=i*b*width*q
        for loc in range(begin,begin+b*width*q,q):
            v=sites[i,(loc//q)%width]
            if v<0:continue
            for k in range(q-1,-1,-1):
                pos=loc+k
                up=pred[pos]
                if up<0:continue
                if k and up==pred[pos-1]:
                    pred[pos]=-1;continue
                for x in range(16):seen[pos,x]=seen[up,x]
                seen[pos,v//64]|=np.int64(1)<<(v%64)
    out=np.full(l+1,-1,np.int32)
    occ=np.full((l,2),-1,np.int32)
    cur=l*b*width*q+zero
    if pred[cur]<0:return 1.e16,out,occ,0
    value=cost[cur]
    depth=0
    while cur!=zero:
        state=cur//q//width
        i=state//b
        out[l-depth]=sites[i,(cur//q)%width]
        previous=pred[cur]
        up=previous//q//width
        j=up//b
        p=center[j,0]+(up%b)//span-radius
        r=center[j,1]+up%span-radius
        np0=center[i,0]+(state%b)//span-radius
        np1=center[i,1]+state%span-radius
        depth+=1
        if p%2 or np0>p:occ[l-depth,0]=seq[0,p//2]
        if r%2 or np1>r:occ[l-depth,1]=seq[1,r//2]
        cur=previous
    out[l-depth]=0
    return value,out,occ,depth

def profiles(r,o,l,rng,width,mode):
    # Changes of drone identity are allowed only at meetings of both drones.
    z=o[:l].copy()
    sync=checkpoints(z,l)
    if mode:
        for i,j in zip(sync,sync[1:]):
            if rng.uniform()<.5:z[i:j]=z[i:j,::-1]
    center=np.zeros((l+1,2),np.int32)
    sizes=np.zeros(2,np.int32)
    seq=np.full((2,len(due)),-1,np.int32)
    for i in range(l):
        center[i+1]=center[i]
        for h,c in enumerate(z[i]):
            if c<0:continue
            if i==0 or c!=z[i-1,h]:
                seq[h,sizes[h]]=c
                sizes[h]+=1;center[i+1,h]+=1
            if i+1==l or c!=z[i+1,h]:center[i+1,h]+=1
    assert np.array_equal(2*sizes,center[l])
    sites=np.full((l+1,width),-1,np.int32)
    sites[0,0]=0;sites[l,0]=len(T)-1
    for j in range(1,l):
        weight=[.3,.8,.16,.55][mode%4]
        score=weight*T[r[j]]+1.18*(T[r[j-1]]+T[r[j+1]])
        for h in range(2):
            if z[j,h]==z[j-1,h]:continue
            for c in [z[j,h],z[j-1,h]]:
                if c>=0:score+=.83*F[:,c]
        if mode%3:score+=rng.random(len(T))*.12
        score[[0,len(T)-1]]=np.inf
        score[r[j]]=-1.
        sites[j]=np.argsort(score)[:width]
    return center,seq,sizes,sites

def improve(profile,old,guard,radius,skip,weights):
    val,path,flights,num=table(*profile,T,F,due,weights,guard,radius,skip)
    if num==0:return None
    r=np.zeros_like(old[0]);o=np.full_like(old[1],-1)
    r[:num+1]=path[-num-1:];o[:num]=flights[-num:]
    check=base.price.py_func(r,o,num,T,F,due)
    assert abs(check-val)<1.e-7,(check,val)
    return val,r,o,int(num)

def exchanges(rr,oo,ll,profiles):
    sol=encode(rr,oo,ll)
    supply=np.zeros((2,len(due)))
    times=sol['clocks']
    for k,h,u,c in sol['send'].T:
        supply[k,c]=u
    landing=np.zeros((2,len(due)))
    for k,h,v,c in sol['get'].T:landing[k,c]=v+1
    jobs=[[],[]]
    for k,(_,seq,sizes,_) in enumerate(profiles):
        for h in range(2):
            for j in range(sizes[h]):
                c=int(seq[h,j]);u=int(supply[k,c]);v=int(landing[k,c])
                quote=.83*(F[u]+F[v])+1.95*np.maximum(0.,times[k,u]+F[u]-due)
                jobs[k].append((h,j,c,quote-quote[c]))
    dem=a['demand']
    loads=[sum(int(dem[c])for h,j,c,_ in row) for row in jobs]
    choices=[]
    for h,i,x,m in jobs[0]:
        for g,j,y,n in jobs[1]:
            if max(loads[0]-dem[x]+dem[y],loads[1]-dem[y]+dem[x])<=197:
                choices.append((float(m[y]+n[x]),h,i,g,j,x,y))
    return sorted(choices)

def relocate_queue(profile,r,o,l,c,target):
    # This order is changing trucks. Add sites close to its home at
    # nominal launch and landing while retaining the reference visits.
    center,seq,sizes,sites=profile
    seq=seq.copy()
    seq[seq==c]=target
    sites=sites.copy()
    where=np.flatnonzero(np.any(o[:l]==c,axis=1))
    for j in [where[0],where[-1]+1]:
        if not 0<j<l:continue
        score=.65*T[r[j]]+1.18*(T[r[j-1]]+T[r[j+1]])+1.66*F[:,target]
        score[[0,len(T)-1]]=np.inf
        alt=[int(v) for v in np.argsort(score)[:10] if v not in sites[j]]
        k=min(len(alt),sites.shape[1]//3)
        if k:sites[j,-k:]=alt[:k]
    return center,seq,sizes,sites

def run4(seconds,seed,rid):
    begin=time.monotonic()
    deadline=begin+seconds-4.
    rng=np.random.default_rng(seed)
    folder=ROOT/'archive'/rid
    folder.mkdir(parents=True,exist_ok=False)
    source=Path(os.environ.get('QUEUE_START',str(ROOT/'candidate.json')))
    (folder/'start.json').write_bytes(source.read_bytes())
    rr,oo,ll=decode(readfile(folder/'start.json'))
    rr=list(rr);oo=list(oo);ll=list(map(int,ll))
    prior=best=cost(rr,oo,ll)
    weights=np.array([0.,.09,.23,.46,.75,1.15,1.7,2.8,8.,50.])
    study=dict(method='Ordered drone queues with coupled launches, recoveries, road visits and blank legs',seed=seed,seconds=seconds,initial=best,attempts=[])
    for i in range(600):
        if time.monotonic()>deadline:break
        mode=0 if i==0 else (i*7)%17+1
        width=[12,17,10,13,8][i%5]
        radius=[1,1,2,1,2][i%5]
        guard=[.1,.4,.7,.0,.25][i%5]
        skip=2 if i%3 else 3
        pp=[profiles(rr[k],oo[k],ll[k],rng,width,mode) for k in range(2)]
        move=None
        if i>=5 and i%3!=0:
            hits=exchanges(rr,oo,ll,pp)
            if hits:
                ix=(i//2)%min(len(hits),60)
                diff,h,j,g,m,x,y=hits[ix]
                move=[x,y,diff]
                for k,(u,v) in enumerate([(x,y),(y,x)]):
                    pp[k]=relocate_queue(pp[k],rr[k],oo[k],ll[k],u,v)
        current=[base.price.py_func(r,o,l,T,F,due)for r,o,l in zip(rr,oo,ll)]
        result=[]
        for k in range(2):
            test=improve(pp[k],(rr[k],oo[k]),guard,radius,skip,weights)
            if move is None and (test is None or test[0]>=current[k]-1.e-9):test=(current[k],rr[k],oo[k],ll[k])
            result.append(test)
        if any(x is None for x in result):continue
        val=sum(x[0]for x in result)+9.8
        study['attempts'].append(dict(i=i,move=move,cost=val,width=width,radius=radius,guard=guard,skip=skip))
        if val<best-1.e-8:
            rr=[x[1]for x in result];oo=[x[2]for x in result];ll=[x[3]for x in result]
            assert abs(cost(rr,oo,ll)-val)<1.e-7
            best=save_stage(encode(rr,oo,ll),study['method'],seed,folder,prior)
            print(round(time.monotonic()-begin,2),i,'strict',best,move,ll,flush=True)
            assert abs(best-val)<1.e-7
        if i%10==0:
            print(round(time.monotonic()-begin,2),i,'best',best,flush=True)
            dump(folder/'study.json',study)
    if best>=prior-1.e-8:
        best=save_stage(readfile(folder/'start.json'),study['method'],seed,folder,prior)
    study['elapsed']=time.monotonic()-begin
    dump(folder/'study.json',study)
    print('End',best,len(study['attempts']),flush=True)
if __name__=='__main__':run4(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
