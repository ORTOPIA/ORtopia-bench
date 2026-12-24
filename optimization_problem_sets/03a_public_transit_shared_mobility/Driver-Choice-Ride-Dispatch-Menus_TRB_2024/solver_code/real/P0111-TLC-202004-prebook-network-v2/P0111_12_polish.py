from common import *
from fractions import Fraction as F
import numpy as np
from numba import njit
sys.path.insert(0,str(CASE))
from solve import sweep
d=read(CASE/'public/instance.json')
drivers=d['drivers'];O=d['orders'];n=len(drivers);m=len(O)
bucket=[[] for _ in range(len(d['slots'])+14)]
for j,r in enumerate(O):bucket[r[0]].append(j)
arc=[bucket[w]+bucket[w+1]+bucket[w+14]for w in range(len(d['slots']))]
off=np.zeros(n+1,np.int64)
for i,r in enumerate(drivers):off[i+1]=off[i]+len(arc[r[0]])
cols=np.empty(off[-1],np.int32);U=np.empty(off[-1])
wt=[[float(F(q)) for q in pair] for pair in d['weights']]
def initialize():
    D=incumbent()['menus'];X=np.full((n,4),-1,np.int64)
    for i,(w,l,k,t0,v,g)in enumerate(drivers):
        M=d['route_medians'][w//14]
        ids=arc[w];sl=slice(off[i],off[i+1]);cols[sl]=ids
        U[sl]=[wt[k][int(o!=z)]/(1+(0 if l==o else d['travel_seconds'][l])/600)/
             (1+abs(3600*((y-w)%14)+t-t0)/10800)/(1+abs(v-M[o*2+z])/(1800+v))*
             (1+.2*(z==g))*(1-.2*(y==w+14))for j in ids for y,t,o,z in (O[j],)]
        for b,j in enumerate(D[i]):X[i,b]=off[i]+ids.index(j)
    return X
X=initialize()
P=np.ones(m);count=np.zeros(m,np.int32)
@njit
def rebuild(X,P,cnt,col,U):
    P[:]=1.;cnt[:]=0
    for row in X:
        v=1.
        for a in row:
            if a>=0:v+=U[a]
        for a in row:
            if a>=0:
                P[col[a]]*=1-U[a]/v
                cnt[col[a]]+=1

# Wholesale and single-item exchanges. The product outside the two driver
# menus is held fixed, even for orders displayed by both.
slotof=np.array([w for w,*_ in drivers])
slot_order=np.array([w for w,*_ in O])
startslot=np.searchsorted(slot_order,np.arange(220))
@njit
def transfer(i,j,slotof,slots,first,offset):
    w=slotof[i];h=slots[j]
    if h==w or h==w+1:return offset[i]+j-first[w]
    if h==w+14:return offset[i]+first[w+2]-first[w]+j-first[h]
    return -1
@njit
def impact(pair,weights,columns,items,pk):
    out=0.;den=1.
    for r in range(2):
        z=1.
        for a in pair[r]:
            if a>=0:z+=weights[a]
        for a in pair[r]:
            if a<0:continue
            j=columns[a];p=weights[a]/z
            out+=pk[j]*p
            if r==1:
                for b in pair[0]:
                    if b>=0 and columns[b]==j:out-=pk[j]*p*weights[b]/den
        if r==0:den=z
    return out
@njit
def touch(pair,weights,columns,pk,undo):
    for row in pair:
        denom=1.
        for a in row:
            if a>=0:denom+=weights[a]
        for a in row:
            if a<0:continue
            if undo:pk[columns[a]]/=1-weights[a]/denom
            else:pk[columns[a]]*=1-weights[a]/denom
@njit
def exchange(X,P,U,col,slot,slots,first,off,order,starts):
    accepted=0
    C=np.empty((2,4),np.int64)
    best=np.empty_like(C)
    map0=np.empty(4,np.int64)
    map1=np.empty(4,np.int64)
    for i in order:
        w=slot[i]
        for day in (w,w+1,w+13,w+14):
            for h in range(starts[day],starts[day+1]):
                if h<=i:continue
                C[0,:]=X[i];C[1,:]=X[h]
                for t in range(4):
                    map0[t]=-1 if C[0,t]<0 else transfer(h,col[C[0,t]],slot,slots,first,off)
                    map1[t]=-1 if C[1,t]<0 else transfer(i,col[C[1,t]],slot,slots,first,off)
                    if C[0,t]>=0 and map0[t]<0:map0[t]=-2
                    if C[1,t]>=0 and map1[t]<0:map1[t]=-2
                touch(C,U,col,P,True)
                old=impact(C,U,col,0,P);value=old
                if map0.min()>=-1 and map1.min()>=-1:
                    C[0,:]=map1;C[1,:]=map0
                    trial=impact(C,U,col,0,P)
                    if trial>value+1e-10:
                        best[:,:]=C;value=trial
                    C[0,:]=X[i];C[1,:]=X[h]
                for a in range(4):
                    incoming=map0[a]
                    if incoming==-2 or (incoming>=0 and incoming in X[h]):continue
                    for b in range(4):
                        other=map1[b]
                        if other==-2 or (other>=0 and other in X[i])or (incoming==other==-1):continue
                        C[0,a]=other;C[1,b]=incoming
                        trial=impact(C,U,col,0,P)
                        if trial>value+1e-10:
                            best[:,:]=C;value=trial
                        C[0,a]=X[i,a];C[1,b]=X[h,b]
                if value>old+1e-10:
                    X[i,:]=best[0];X[h,:]=best[1];C[:,:]=best;accepted+=1
                touch(C,U,col,P,False)
    return accepted

from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import min_weight_full_bipartite_matching
rng=np.random.default_rng(7651)
I=np.searchsorted(slotof,np.arange(220))
rebuild(X,P,count,cols,U)
@njit
def partition(X,col,order,singles):
    used=np.zeros(12000,np.bool_)
    select=[]
    for i in order:
        if singles and np.sum(X[i]>=0)!=1:continue
        ok=True
        for a in X[i]:
            if a>=0 and used[col[a]]:ok=False
        if not ok:continue
        for a in X[i]:
            if a>=0:used[col[a]]=True
        select.append(i)
    return np.array(select)
@njit
def matrix(X,col,U,off,ids,P,count,which):
    homes=np.zeros(len(P),np.bool_)
    # Remove each selected menu's contribution before computing edge rewards.
    tmp=P.copy();cnt=count.copy()
    for h,i in enumerate(ids):
        z=1.
        for a in X[i]:
            if a>=0:z+=U[a]
        for pos,a in enumerate(X[i]):
            if a>=0:
                j=col[a]
                tmp[j]/=1-U[a]/z
                cnt[j]-=1
                if pos!=which[h]:homes[j]=True
    weights=np.zeros(len(col)+len(ids))
    indi=np.zeros(len(weights),np.int32)
    ptr=np.zeros(len(ids)+1,np.int32)
    last=0
    for h,i in enumerate(ids):
        z=1.;numer=0.
        for pos,a in enumerate(X[i]):
            if a>=0 and pos!=which[h]:
                z+=U[a];numer+=U[a]*tmp[col[a]]
        for a in range(off[i],off[i+1]):
            j=col[a]
            if cnt[j]>=5 or homes[j]:continue
            benefit=(numer+U[a]*tmp[j])/(z+U[a])-numer/z
            if benefit>0:
                weights[last]=1.001-benefit;indi[last]=j;last+=1
        weights[last]=1.001;indi[last]=len(P)+h;last+=1
        ptr[h+1]=last
    return weights[:last],indi[:last],ptr
def post(label):
    rebuild(X,P,count,cols,U)
    val=m-P.sum()
    print('value',label,val,flush=True)
    if val>gapinfo()['value']+1.e-7:
        menus=[[int(cols[a])for a in row if a>=0]for row in X]
        submit(dict(menus=menus),'不相交菜单的联合增益匹配和邻班交换')
def polish():
    for _ in range(8):
        if sweep(rng.permutation(n),off,cols,U,X,P,count,False)==0:break
def joint(ids):
    if len(ids)<2:return
    which=np.array([rng.choice(np.flatnonzero(X[i]>=0))if max(X[i])>=0 else 0 for i in ids])
    weights,indi,ptr=matrix(X,cols,U,off,ids,P,count,which)
    graph=csr_matrix((weights,indi,ptr),shape=(len(ids),m+len(ids)))
    ii,jj=min_weight_full_bipartite_matching(graph)
    old=X[ids].copy();score=P.sum()
    for h,j in zip(ii,jj):
        i=ids[h]
        X[i,which[h]]=-1 if j>=m else transfer(i,j,slotof,slot_order,startslot,off)
    rebuild(X,P,count,cols,U)
    if P.sum()>score+1e-7:raise RuntimeError('assignment loss')
    polish()
start=time.time()
for step in range(30):
    if time.time()-start>67 or remaining()<9:break
    order=rng.permutation(n)
    available=np.ones(n,bool)
    for z in range(1 if step%3==0 else 6):
        ids=partition(X,cols,order[available[order]],step%3==0)
        if not len(ids):break
        joint(ids)
        available[ids]=False
    if step%5==2:
        num=exchange(X,P,U,cols,slotof,slot_order,startslot,off,rng.permutation(n),I)
        rebuild(X,P,count,cols,U);polish()
    if step%2==0:post(step)
post('complete')
