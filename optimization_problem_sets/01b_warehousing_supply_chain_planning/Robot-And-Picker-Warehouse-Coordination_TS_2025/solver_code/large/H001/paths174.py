"""Synchronized robot/picker schedule search, fixed picks."""
from graph174 import *
@njit
def remove(q,i):
    for h in range(i,q[0]):q[h]=q[h+1]
    q[0]-=1
@njit
def insert(q,i,x):
    for h in range(q[0],i-1,-1):q[h+1]=q[h]
    q[i]=x;q[0]+=1
@njit
def move_clock(u,t0,v,ro,seq,arr,dr,fr,mode):
    # Reinsert every robot visiting the moved shelf, respecting its old
    # clock order for the unaffected shelves.
    ref=t0
    for h in range(1,seq[u,0]+1):
        r=seq[u,h];q=ro[r]
        where=0
        for i in range(1,q[0]+1):
            if q[i]==u:where=i;break
        remove(q,where)
        pos=1
        while pos<=q[0] and arr[q[pos]*R+r]<ref:pos+=1
        if mode:
            best=1.e10;pick=pos
            for j in range(max(1,pos-1),min(q[0]+1,pos+1)+1):
                down=0;up=0;delta=0
                if j==1:delta=fr[r,u];down=delta
                else:
                    a=q[j-1];delta=dr[a,u];down=arr[a*R+r]+v[a,r]+delta
                if j<=q[0]:
                    b=q[j];up=dr[u,b]+ref+v[u,r]-arr[b*R+r]
                    delta+=dr[u,b]-(dr[q[j-1],b] if j>1 else fr[r,b])
                score=max(0,down-ref)+max(0,up)+.16*delta+.35*abs(j-pos)
                if score<best:best=score;pick=j
            pos=pick
        insert(q,pos,u);ref+=v[u,r]
@njit
def search(v,ro,po,seq,env,work,seed,T0,T1,steps,near,hinges):
    np.random.seed(seed)
    dr,dp,fr,fp=env
    val,z,_,_=evaluate(v,ro,po,seq,work,env)
    st=work[5].copy()
    best=val;obj=z;br=ro.copy();bp=po.copy();bs=seq.copy()
    a=ro.copy();b=po.copy();c=seq.copy()
    loc=np.zeros((S,2),np.int32);warm=True
    accepted=0;feas=0
    for it in range(steps):
        if warm:
            for k in range(P):
                for h in range(1,po[k,0]+1):
                    loc[po[k,h],0]=k;loc[po[k,h],1]=h
            warm=False
        op=np.random.randint(100)
        changed=False
        if op<16:
            u=hinges[np.random.randint(len(hinges))]
            i=np.random.randint(1,seq[u,0])
            j=i+1
            if op<3:j=np.random.randint(i+1,seq[u,0]+1)
            c[u,i],c[u,j]=c[u,j],c[u,i]
        elif op<24:
            k=np.random.randint(R)
            i=np.random.randint(1,ro[k,0]);j=min(ro[k,0],i+np.random.randint(1,3))
            a[k,i],a[k,j]=a[k,j],a[k,i]
        else:
            k=np.random.randint(P);i=np.random.randint(1,po[k,0]+1);u=po[k,i]
            if op<28:
                move_clock(u,st[u*R+seq[u,1]],v,a,c,st,dr,fr,1)
            else:
                w=near[u,np.random.randint(8 if op<85 else min(22,near.shape[1]))]
                l=loc[w,0];j=loc[w,1]
                if i==j and k==l:continue
                changed=True
                mode=int(np.random.random()<.55)
                remap=abs(st[u*R+seq[u,1]]-st[w*R+seq[w,1]])>22 or np.random.random()<.3
                if op<70 or op>=91:
                    after=np.random.randint(2);at=j+after
                    if k==l and i<at:at-=1
                    if k==l and i==at:continue
                    remove(b[k],i);insert(b[l],at,u)
                    if remap:
                        ref=st[w*R+seq[w,1]]
                        if after:ref=st[w*R+seq[w,seq[w,0]]]+v[w,seq[w,seq[w,0]]]+dp[w,u]
                        else:ref-=dp[w,u]+v[u].sum()
                        move_clock(u,ref,v,a,c,st,dr,fr,mode)
                elif op<84 or k!=l:
                    b[k,i],b[l,j]=w,u
                    if remap:
                        move_clock(u,st[w*R+seq[w,1]],v,a,c,st,dr,fr,mode)
                        move_clock(w,st[u*R+seq[u,1]],v,a,c,st,dr,fr,mode)
                else:
                    i1=min(i,j);j1=max(i,j)
                    if j1-i1>5:continue
                    for h in range(i1,j1+1):b[k,h]=po[k,i1+j1-h]
        cost,ms,_,_=evaluate(v,a,b,c,work,env)
        if ms<100000:feas+=1
        temp=T0*(T1/T0)**(it/steps)
        if cost<val-1.e-8 or (cost<val+temp*14. and np.random.random()<math.exp(min(0.,(val-cost)/temp))):
            val=cost;z=ms;accepted+=1
            st[:]=work[5];ro[:]=a;po[:]=b;seq[:]=c
            if changed:warm=True
            if z<obj or (z==obj and val<best):
                best=val;obj=z;br[:]=a;bp[:]=b;bs[:]=c
        else:a[:]=ro;b[:]=po;c[:]=seq
    return best,obj,br,bp,bs,accepted,feas
def run(f=here/'server160.npz',out='paths160',seconds=75,seed=160174,steps=100000):
    t0=time.monotonic()
    orders,qty,v,ro,po,seq=unpack(f)
    active=np.flatnonzero(seq[:,0]);hinges=np.flatnonzero(seq[:,0]>=2)
    near=active[np.argsort(dp[:,active],axis=1)[:,1:30]]
    work=blank()
    val,z,_,_=evaluate(v,ro,po,seq,work,env)
    first=z;print('initial',val,z,flush=True)
    for it in range(100):
        t=[.015,.24,.6,.15,1.,.28,.07][it%7]
        c,w,x,y,s,acc,feas=search(v,ro.copy(),po.copy(),seq.copy(),env,work,seed+it,t,.008,steps,near,hinges)
        if w<z or (w==z and c<val):
            z=w;val=c;ro=x;po=y;seq=s
            if z<first:encode((orders,qty,v,ro,po,seq),out)
        print('trial',it,'true',w,z,'cost',round(c,2),'accepted',acc,feas,'elapsed',round(time.monotonic()-t0,1),flush=True)
        if time.monotonic()-t0>seconds:break
    if z<first:strict(out)
    return z
if __name__=='__main__':run()
