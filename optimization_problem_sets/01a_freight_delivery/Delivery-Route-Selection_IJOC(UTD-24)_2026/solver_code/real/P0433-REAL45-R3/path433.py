from base433 import *
@njit
def filter433(seq,cost,size,xy,volume,service,l,r,cap):
    valid=np.ones(len(size),np.bool_)
    wrong=np.zeros(4,np.int32)
    for j in range(len(size)):
        dur=0.;load=0.;sumc=0
        x=0;y=0
        for id in range(size[j]):
            i=seq[j,id]
            dx=x-xy[i,0];dy=y-xy[i,1]
            x=xy[i,0];y=xy[i,1]
            val=round(1.4*math.sqrt(dx*dx+dy*dy))
            sumc+=val
            dur=max(dur+val/10.,l[i])+service[i]
            if dur>r[i]+1.e-6:valid[j]=False;wrong[0]+=1
            load+=volume[i]
        val=round(1.4*math.sqrt(x*x+y*y))
        if load>cap+1.e-6:valid[j]=False;wrong[1]+=1
        if cost[j]!=sumc+val:valid[j]=False;wrong[2]+=1
        if dur+val/10.>32400.+1.e-6:valid[j]=False;wrong[3]+=1
    return valid,wrong
def checks():
    xy=np.asarray(d['coordinates_xy_m'])
    z=np.array([[q[3],q[4],q[6] or 0,q[7] or 1.e20] for q in d['requests']])
    return filter433(seq,cost,size,xy,*z.T,d['capacity_cm3'])
valid,bad=checks()
assert valid[:n].all()
def recover(a,b):
    nxt=np.full(n,-1,np.int32);back=nxt.copy();i,j=np.nonzero(seq[a:b,1:]>=0)
    u=seq[a+i,j];v=seq[a+i,j+1];nxt[u]=v;back[v]=u
    conf=int((nxt[u]!=v).sum()+(back[v]!=u).sum())
    p=seq[a:b,0];seen=np.zeros(n,bool)
    order=[]
    for x in p:
        for k in range(n):
            if back[x]<0 or seen[back[x]]:break
            x=back[x]
        while x>=0 and not seen[x]:seen[x]=True;order.append(x);x=nxt[x]
    rest=np.flatnonzero(~seen);order.extend(rest)
    return np.array(order,np.int32),conf,len(rest)
def splits():
    seen=np.full(n,-1);s=n
    for i in range(n,m):
        j=seq[i,0]
        if seen[j]>=s:yield s,i;s=i
        seen[j]=i
    yield s,m

@njit
def edgeassign(order,seq,size,valid):
    n=len(order);x=np.empty(n,np.int32);x[order]=np.arange(n,dtype=np.int32)
    interval=np.full(len(seq),-1,np.int32)
    for p in range(len(seq)):
        if not valid[p]:continue
        i=n;j=-1
        for k in range(size[p]):
            h=x[seq[p,k]];i=min(i,h);j=max(j,h)
            if j-i+1>size[p]:break
        if j-i+1==size[p]:interval[p]=i
    return interval

@njit
def bestPath(order,seq,cost,size,valid):
    n=len(order)
    start=edgeassign(order,seq,size,valid)
    ptr=np.full(n,-1,np.int32);previous=np.full(len(seq),-1,np.int32)
    for j in range(len(seq)):
        h=start[j]
        if h<0:continue
        previous[j]=ptr[h];ptr[h]=j
    y=np.full(n+1,10**12,np.int64);y[0]=0;back=np.empty(n+1,np.int32)
    for t in range(n):
        j=ptr[t]
        while j>=0:
            z=y[t]+cost[j];k=t+size[j]
            if z<y[k]:y[k]=z;back[k]=j
            j=previous[j]
    x=n;sol=[]
    while x>0:
        j=back[x];sol.append(j);x-=size[j]
    return y[-1],np.asarray(sol[::-1],np.int32),start
def save(name,sol):
    assert np.all(valid[sol]) and np.unique(sol).size==len(sol)
    req=seq[sol];assert (np.bincount(req[req>=0],minlength=n)==1).all()
    v=int(cost[sol].sum())
    P(name+'.json').write_text(json.dumps(dict(problem_id='P0433',instance_id='P0433-REAL45-R3',instance_sha256=hashlib.sha256(raw).hexdigest(),decisions=dict(selected_columns=np.asarray(sol).tolist()))))
    return v
if __name__=='__main__':
    print('eligible',valid.sum(),bad)
    best=10**12
    records=[];orders=[]
    for i,(a,b) in enumerate(splits()):
        order,conf,r=recover(a,b);v,sol,start=bestPath(order,seq,cost,size,valid)
        print(i,a,b,conf,r,np.sum(start>=0),np.sum((start>=0)&(size==60)),v,len(sol),flush=True)
        if v<best:best=save('path433',sol)
        records.append(sol);orders.append(order)
    np.savez('path433.npz',orders=np.stack(orders),**{f's{i}':s for i,s in enumerate(records)})
