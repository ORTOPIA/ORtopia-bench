"""Joint stock reassignment and clock-local changes to operation chains."""
from paths174 import *
@njit
def locate(p,x):
    for h in range(1,p[0]+1):
        if p[h]==x:return h
    return 0
@njit
def open_rack(u,po,st,seq,v,dp,dr,fp):
    # Find an insertion position on the nearest picker tour.
    best=1.e8;pick=0;where=1;ref=0
    for p in range(P):
        q=po[p]
        for j in range(1,q[0]+2):
            if j==1:
                z=fp[p,u];tm=z
                if j<=q[0]:z+=dp[u,q[j]]-fp[p,q[j]]
            else:
                x=q[j-1];r=seq[x,seq[x,0]]
                z=dp[x,u];tm=st[x*R+r]+v[x,r]+z
                if j<=q[0]:z+=dp[u,q[j]]-dp[x,q[j]]
                else:z+=dr[u,-1]-dr[x,-1]
            z+=np.random.random()*3.
            if z<best:best=z;pick=p;where=j;ref=tm
    insert(po[pick],where,u)
    return ref
@njit
def adjust(v,ro,po,seq,u,r,add,st,env):
    dr,dp,fr,fp=env
    w=v[u,r];v[u,r]+=H*add
    if w and v[u,r]:return
    if add<0:
        pos=locate(seq[u],r)
        assert pos>0
        remove(seq[u],pos)
        pos=locate(ro[r],u)
        assert pos>0
        remove(ro[r],pos)
        if not seq[u,0]:
            for p in range(P):
                j=locate(po[p],u)
                if j:remove(po[p],j);break
    else:
        if not seq[u,0]:
            ref=open_rack(u,po,st,seq,v,dp,dr,fp)
            j=1
        else:
            j=np.random.randint(1,seq[u,0]+2)
            ref=st[u*R+seq[u,1]]
            for h in range(1,j):ref+=v[u,seq[u,h]]
        insert(seq[u],j,r)
        q=ro[r];where=1
        while where<=q[0] and st[q[where]*R+r]<ref:where+=1
        spot=where;best=1.e9
        for j in range(max(1,where-2),min(q[0]+1,where+2)+1):
            if j>1:
                s=q[j-1];late=st[s*R+r]+v[s,r]+dr[s,u]-ref;travel=dr[s,u]
            else:late=fr[r,u]-ref;travel=fr[r,u]
            after=0.
            if j<=q[0]:
                x=q[j];after=ref+v[u,r]+dr[u,x]-st[x*R+r]
                travel+=dr[u,x]-(dr[q[j-1],x] if j>1 else fr[r,x])
            score=max(0.,late)+max(0.,after)+.075*travel+np.random.random()*1.5
            if score<best:best=score;spot=j
        insert(q,spot,u)
@njit
def reshuffle(qty,v,ro,po,seq,work,env,T0,T1,steps,seed,rack,sku,ids,offset,supply):
    np.random.seed(seed)
    val,z,_,_=evaluate(v,ro,po,seq,work,env)
    best=val;obj=z
    st=work[5].copy()
    br=ro.copy();bp=po.copy();bs=seq.copy();bv=v.copy();bq=qty.copy()
    a=ro.copy();b=po.copy();c=seq.copy();g=v.copy()
    empty=supply.copy()
    for r in range(R):empty-=qty[r]
    acc=feas=0;workload=0
    for it in range(steps):
        A=np.random.randint(len(rack));r=np.random.randint(R)
        for trial in range(R):
            if qty[r,A]>0:break
            r=(r+1)%R
        if not qty[r,A]:continue
        u=sku[A]
        B=ids[np.random.randint(offset[u],offset[u+1])]
        if A==B:continue
        x=rack[A];y=rack[B];sa=qty[r,A]
        s=-1;sb=0
        if np.random.random()<.50 or empty[B]==0:
            r0=np.random.randint(R)
            for trial in range(R):
                k=(r0+trial)%R
                if k!=r and qty[k,B]:s=k;break
            if s<0:continue
            sb=qty[s,B]
            if sa>empty[B]+sb:sa=empty[B]+sb
            if sb>empty[A]+sa:sb=empty[A]+sa
        else:sa=min(sa,empty[B])
        if sa==0:continue
        av=int(qty[r,A]==sa);ay=int(qty[r,B]==0)
        sv=int(s>=0 and qty[s,B]==sb)
        sy=int(s>=0 and qty[s,A]==0)
        if av==0 and sv==0 and ay+sy>0 and np.random.random()<.86:continue
        if av+sv+ay+sy:
            if av:adjust(g,a,b,c,x,r,-1,st,env)
            if sv:adjust(g,a,b,c,y,s,-1,st,env)
            if ay:adjust(g,a,b,c,y,r,1,st,env)
            if sy:adjust(g,a,b,c,x,s,1,st,env)
            cost,ms,_,_=evaluate(g,a,b,c,work,env);workload+=1
            if ms<100000:feas+=1
        else:cost=val;ms=z
        temp=T0*(T1/T0)**(it/steps)
        if cost<val-1.e-8 or (cost<val+temp*15. and np.random.random()<math.exp(min(0.,(val-cost)/temp))):
            val=cost;z=ms;acc+=1
            if av+sv+ay+sy:
                st[:]=work[5];ro[:]=a;po[:]=b;seq[:]=c;v[:]=g
            qty[r,A]-=sa;qty[r,B]+=sa
            if s>=0:qty[s,B]-=sb;qty[s,A]+=sb
            empty[A]+=sa-sb;empty[B]+=sb-sa
            if z<obj or (z==obj and val<best):
                best=val;obj=z;br[:]=a;bp[:]=b;bs[:]=c;bv[:]=g;bq[:]=qty
        else:a[:]=ro;b[:]=po;c[:]=seq;g[:]=v
    return best,obj,bq,bv,br,bp,bs,acc,feas,workload
def run(f=here/'paths160.npz',out='stocks160',seconds=100,seed=174160,steps=150000):
    t0=time.monotonic()
    orders,qty,v,ro,po,seq=unpack(f)
    work=blank();ids=np.argsort(sku);offset=np.r_[0,np.bincount(sku).cumsum()]
    supply=stock[rack,sku].astype(np.int32)
    val,z,_,_=evaluate(v,ro,po,seq,work,env)
    first=z;print('initial',val,z,flush=True)
    for it in range(200):
        t=[.1,.25,.45,.12,.21,.7,.06,.23][it%8]
        c,w,Q,V,x,y,s,acc,feas,wl=reshuffle(qty.copy(),v.copy(),ro.copy(),po.copy(),seq.copy(),work,env,t,.009,steps,seed+it,rack,sku,ids,offset,supply)
        if w<z or (w==z and c<val):
            z=w;val=c;ro=x;po=y;seq=s;qty=Q;v=V
        if it%3==1:
            active=np.flatnonzero(seq[:,0]);hinges=np.flatnonzero(seq[:,0]>=2)
            near=active[np.argsort(dp[:,active],axis=1)[:,1:30]]
            c,w,x,y,s,_,_=search(v,ro.copy(),po.copy(),seq.copy(),env,work,seed+it+900,t,.009,65000,near,hinges)
            if w<z or (w==z and c<val):
                z=w;val=c;ro=x;po=y;seq=s
        if z<first and it%3==1:encode((orders,qty,v,ro,po,seq),out)
        print('trial',it,'true',w,z,'cost',round(c,2),'accepted',acc,feas,wl,'elapsed',round(time.monotonic()-t0,1),flush=True)
        if time.monotonic()-t0>seconds:break
    if z<first:encode((orders,qty,v,ro,po,seq),out);strict(out)
    return z
if __name__=='__main__':run()
