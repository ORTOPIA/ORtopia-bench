"""Ruin and rebuild one or two routes at a time with FIFO insertion."""
import os,time,sys,io,json,base64,math
from pathlib import Path
root=Path(__file__).resolve().parent
for var in ('OMP_NUM_THREADS','MKL_NUM_THREADS','NUMBA_NUM_THREADS','OPENBLAS_NUM_THREADS'):os.environ[var]='1'
os.environ['NUMBA_CACHE_DIR']=str(root/'cache')
start=time.monotonic()
import numpy as np
from numba import njit
from scipy.spatial.distance import cdist
task=json.loads((root.parent.parent/'tasks.json').read_text(encoding='utf-8-sig'))['P0415-large']
a=dict(np.load(Path(task['source'])/'data.npz'))
n=660;N=2*n;W=72
s=a['service'];br=a['breaks'];speed=a['speed']
meter=np.r_[0.,np.cumsum(np.diff(br)*speed)]
D=cdist(np.vstack((a['xy'],a['depot']))*16,np.vstack((a['xy'],a['depot']))*16)
lo=np.interp(a['lower'],br,meter);hi=np.interp(a['upper'],br,meter)
q=np.r_[a['demand'],-a['demand'],0]
profit=a['profit']
@njit(inline='always')
def zone(t):
    if t<meter[3]:
        return 0 if t<meter[1] else (1 if t<meter[2] else 2)
    if t<meter[5]:return 3 if t<meter[4] else 4
    return 5 if t<meter[6] else 6
@njit(inline='always')
def timeof(t):
    z=zone(t)
    return br[z]+(t-meter[z])/speed[z]
@njit(inline='always')
def serve(x,t):
    t=max(t,lo[x]);z=zone(t)
    finish=t+speed[z]*s[x]
    if finish>meter[z+1] and z<6:
        finish=meter[z+1]+(finish-meter[z+1])*speed[z+1]/speed[z]
    return finish
@njit(cache=True)
def envelope(seq,m,early,late,load):
    early[0]=0.;load[0]=0
    for k in range(1,m+1):
        u=seq[k];t=early[k-1]+D[seq[k-1],u]
        if t>hi[u]+1e-7:raise ValueError('late')
        load[k]=load[k-1]+q[u]
        if load[k]>7 or load[k]<0:raise ValueError('capacity')
        early[k]=serve(u,t)
    late[m+1]=meter[7]
    for k in range(m,0,-1):
        u=seq[k];t=late[k+1]-D[u,seq[k+1]];z=zone(t)
        b=t-s[u]*speed[z]
        if b<meter[z] and z>0:b=meter[z]+(b-meter[z])*speed[z-1]/speed[z]
        late[k]=min(hi[u],b)
    return timeof(early[m]+D[seq[m],N])
@njit(cache=True)
def insert(seq,m,early,late,load,x,D):
    best=1e6;pi=-1;di=-1
    y=x+n;cap=7-q[x]
    for i in range(m+1):
        if early[i]>hi[x]:break
        if load[i]>cap:continue
        t=early[i]+D[seq[i],x]
        if t>hi[x]:continue
        t=serve(x,t);cur=x
        for j in range(i,m+1):
            v=seq[j+1]
            if t+D[cur,v]>late[j+1] or t>hi[y]:break
            u=t+D[cur,y]
            if u<=hi[y]:
                h=serve(y,u)+D[y,v]
                if h<=late[j+1]:
                    for z in range(j+1,m+1):
                        h=serve(seq[z],h)+D[seq[z],seq[z+1]]
                    if h<best:
                        best=h;pi=i;di=j
            if j==m or load[j+1]>cap:break
            t=serve(v,t+D[cur,v]);cur=v
    return timeof(best),pi,di
@njit(cache=True)
def add(seq,m,x,pi,di):
    for j in range(m+1,di,-1):seq[j+2]=seq[j]
    seq[di+2]=x+n
    for j in range(di,pi,-1):seq[j+1]=seq[j]
    seq[pi+1]=x
@njit(cache=True)
def drop(seq,m,x):
    j=0
    for i in range(1,m+1):
        if seq[i]%n!=x:
            j+=1;seq[j]=seq[i]
    seq[j+1]=N
    return j
@njit(cache=True)
def polish(seq,m,early,late,load,D):
    new=time0=envelope(seq,m,early,late,load)
    keys=np.empty(m//2,dtype=np.int64)
    k=0
    for j in range(1,m+1):
        if seq[j]<n:
            keys[k]=seq[j];k+=1
    for z in range(2):
        old=new
        for x in keys:
            drop(seq,m,x)
            envelope(seq,m-2,early,late,load)
            new,i,j=insert(seq,m-2,early,late,load,x,D)
            if i<0:raise ValueError('lost request')
            add(seq,m-2,x,i,j)
        if old-new<1e-8:break
    return envelope(seq,m,early,late,load)
@njit(cache=True)
def score(seq,m,ret):
    val=-.36*ret-2.3
    for j in range(1,m+1):
        if seq[j]<n:val+=profit[seq[j]]
    return val
@njit(cache=True)
def search(routes,lens,D,steps,seed,temp,library):
    np.random.seed(seed)
    owned=np.zeros(n,dtype=np.int64)
    val=np.empty(36)
    early=np.empty(W);late=np.empty(W);load=np.empty(W,dtype=np.int64)
    for k in range(36):
        tr=polish(routes[k],lens[k],early,late,load,D)
        val[k]=score(routes[k],lens[k],tr)
        for x in routes[k,1:lens[k]+1]:
            if x<n:owned[x]=1
    best=current=val.sum()
    saved=routes.copy();sl=lens.copy()
    for step in range(steps):
        u=np.random.randint(36);v=(u+np.random.randint(1,36))%36
        size=1 if np.random.random()<.47 else (2 if np.random.random()<.83 else 3)
        w=np.random.randint(36)
        if w==u or w==v:size=min(2,size)
        ids=(u,v,w);cand=routes.copy();cl=lens.copy()
        pool=owned.copy()
        count=np.random.randint(1,4 if size>1 else 6)
        for k in range(size):
            h=ids[k];m=lens[h]
            pivot=np.random.randint(1,m+1)
            for j in range(min(count,m//2-1)):
                pos=min(m,max(1,pivot)) if np.random.random()<.7 else np.random.randint(1,m+1)
                x=cand[h,pos]%n
                pool[x]=0
                m=drop(cand[h],m,x)
            cl[h]=m
        cv=val.copy()
        # Previous orders occasionally held out on the first insertion.
        for k in range(size):
            h=ids[k];seq=cand[h];m=cl[h]
            ret=polish(seq,m,early,late,load,D)
            for j in range(9):
                win=0.;chosen=-1;p1=-1;p2=-1
                gamma=.35+np.random.random()*1.65 if j<count else .36
                noise=np.random.random()*5 if j<count else .01
                skip=np.random.random()<.33 and j==0
                for x in range(n):
                    if pool[x] or (skip and owned[x]):continue
                    tt,i1,i2=insert(seq,m,early,late,load,x,D)
                    if i1<0:continue
                    gain=profit[x]-gamma*(tt-ret)+noise*(np.random.random()-.5)
                    if gain>win:
                        chosen=x;win=gain;p1=i1;p2=i2
                if chosen<0:
                    if skip or gamma>.4:continue
                    break
                pool[chosen]=1
                add(seq,m,chosen,p1,p2);m+=2
                ret=envelope(seq,m,early,late,load)
                if m>W-5:break
            ret=polish(seq,m,early,late,load,D)
            cv[h]=score(seq,m,ret);cl[h]=m
        for a0 in range(size):
            k0=ids[a0];length=cl[k0]
            if cv[k0] > val[k0]-16 and length<39:
                library[step*3+a0,0]=length
                library[step*3+a0,1:length+1]=cand[k0,1:length+1]
        delta=cv.sum()-current
        if delta>=-1e-8 or np.random.random()<np.exp(delta/max(.01,temp*(1-step/steps))):
            routes=cand;lens=cl;val=cv;current=val.sum();owned=pool
            if current>best:
                saved=routes.copy();sl=lens.copy();best=current
    return saved,sl,best
def decode(p):
    z=json.loads(p.read_text(encoding='utf-8-sig'))
    b=dict(np.load(io.BytesIO(base64.b64decode(z['npz_base64']))))
    seq=np.full((36,W),N,dtype=np.int64);lens=np.zeros(36,dtype=np.int64)
    nexts=dict(zip(b['tail'],b['head']))
    for i,x in enumerate(b['starts']):
        while True:
            lens[i]+=1;seq[i,lens[i]]=x
            if x not in nexts:break
            x=nexts[x]
    return seq,lens
def encode(routes,lens,target):
    ss=[];ee=[];accepted=[];tail=[];head=[]
    clock=np.zeros(N);loads=np.zeros(N);returns=np.zeros(n)
    for k,m in enumerate(lens):
        seq=routes[k,1:m+1].tolist()
        ss.append(seq[0]);ee.append(seq[-1])
        tail.extend(seq[:-1]);head.extend(seq[1:])
        t=0.;last=N;amount=0;holds=set()
        for u in seq:
            t=max(np.interp(np.interp(t,br,meter)+D[last,u],meter,br),a['lower'][u])
            assert t<=a['upper'][u]+1e-7
            if u<n:holds.add(u);accepted.append(u)
            else:holds.remove(u-n)
            amount+=q[u]
            assert 0<=amount<=7
            clock[u]=t;loads[u]=amount;last=u
            t+=s[u]
        assert not holds and np.interp(t,br,meter)+D[last,N]<=meter[-1]+1e-7
        returns[last-n]=np.interp(np.interp(t,br,meter)+D[last,N],meter,br)
    assert len(set(accepted))==len(accepted)
    obj=sum(profit[accepted])-2.3*36-.36*sum(returns)
    assert abs(obj-target)<1e-6,(obj,target)
    b=io.BytesIO()
    np.savez_compressed(b,clock=clock,loads=loads,returns=returns,starts=ss,ends=ee,tail=tail,head=head,accepted=accepted,integer_error=[0.])
    (root/'trial.json').write_text(json.dumps({'npz_base64':base64.b64encode(b.getvalue()).decode()}))
    return len(accepted)
if __name__=='__main__':
    limit=float(sys.argv[1]);seed=int(sys.argv[2]);seq,lens=decode(root.parent/'solution.json');best=0
    steps=2
    while True:
        ts=time.monotonic()
        library=np.zeros((steps*3,40),dtype=np.int16)
        seq,lens,v=search(seq,lens,D,steps,seed,[.6,1.1,1.6,.3,2.3][seed%5],library)
        np.save(root/f'pool{seed}.npy',library[library[:,0]>0])
        if v>best:best=v;encode(seq,lens,v)
        end=time.monotonic()
        print('elapsed',round(end-start,2),'steps',steps,'seed',seed,'best',best,'accepted',sum(lens)//2,flush=True)
        if end-start>=limit or steps==0:break
        seed+=1
        steps=250 if steps==2 else min(8000,max(5,int(steps*min(4,limit-end+start)/(end-ts))))

