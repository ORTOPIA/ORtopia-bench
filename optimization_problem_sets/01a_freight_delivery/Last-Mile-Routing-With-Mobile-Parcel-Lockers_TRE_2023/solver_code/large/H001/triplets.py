"""Permute full prefix, middle and suffix chunks, retaining one from each vehicle."""
from pool import *
from schedule import pack,unpack,context,segment,prep,MAXR
@njit(cache=True)
def tensor(seq,size,ctx,s,c,left,right):
    m=len(left);vals=np.full((m,m,m),1.e20)
    for i in range(m):
        for j in range(m):
            d,t=segment(seq[j],left[j],right[j],s[i,left[i]],ctx)
            for k in range(m):
                n=left[i]+right[j]-left[j]+size[k]-right[k]
                if n<=0 or n>=MAXR:continue
                vals[i,j,k]=c[i,left[i]]+d+segment(seq[k],right[k],size[k],t,ctx)[0]
    return vals
def solve(A,rng,repeats=3):
    m=len(A);ids=np.arange(m)
    best=A[ids,ids,ids].sum()
    ax=ids.copy();bx=ids.copy();a=ax.copy();b=bx.copy()
    lam=np.zeros(m)
    for h in range(repeats):
        if h:
            v=A-lam
            a=linear_sum_assignment(v.min(axis=2))[1]
            pick=v[ids,a].argmin(axis=1)
            over=np.bincount(pick,minlength=m)-1
            dual=v[ids,a,pick].sum()+lam.sum()
            if dual>=best-1.e-6:break
            lam-=min(100.,1.2*(best-dual)/max(1,over@over))*over
            b=linear_sum_assignment(A[ids,a])[1]
        for sweep in range(5):
            prev=A[ids,a,b].sum()
            for k in rng.permutation(3):
                if k==0:a=linear_sum_assignment(A[ids[:,None],ids[None,:],b[:,None]])[1]
                if k==1:b=linear_sum_assignment(A[ids,a])[1]
                if k==2:
                    z=linear_sum_assignment(A[:,a,b])[1];a=a[z];b=b[z]
            cost=A[ids,a,b].sum()
            if cost<best-1.e-6:
                best=cost;ax=a.copy();bx=b.copy()
            if cost>=prev-1.e-6:break
    return best,ax,bx
def polish(r,seed,steps=120,reps=4):
    tr,L,seq,size=pack(r);rng=np.random.default_rng(seed)
    ctx=context(tr,L,seq,size,T,C,S,lo,hi)
    s,c=prep(seq,size,ctx)
    orig=encode(r)[1]
    best=orig-FIX
    m=len(seq);ids=np.arange(m);updates=0
    for t in range(steps):
        center=rng.uniform(0,90 if t%3==0 else 430)
        shift=[3.,12.,35.,68.][t%4]
        anchor=center+rng.normal(0,shift,m)
        x=np.where(np.arange(MAXR)[None,:]<size[:,None],abs(s-anchor[:,None]),1.e12)
        left=x.argmin(axis=1).astype(np.int32)
        count=1+(t//4)%3
        right=np.minimum(size,left+(count if t%2==0 else rng.integers(0,1+count,m))).astype(np.int32)
        A=tensor(seq,size,ctx,s,c,left,right)
        assert abs(A[ids,ids,ids].sum()-best)<1.e-6
        cost,a,b=solve(A,rng,reps)
        if cost>=best-1.e-6:continue
        rows=[np.r_[seq[i,:left[i]],seq[j,left[j]:right[j]],seq[k,right[k]:size[k]]]for i,j,k in zip(ids,a,b)]
        assert all(0<len(row)<MAXR for row in rows)
        assert sorted(np.concatenate(rows).tolist())==list(range(len(L)))
        for i,row in enumerate(rows):size[i]=len(row);seq[i,:size[i]]=row
        best=cost;updates+=1
        s,c=prep(seq,size,ctx)
    v=unpack(tr,L,seq,size)
    assert abs(encode(v)[1]-best-FIX)<1.e-6
    return v,orig-best-FIX,updates
def run(seconds,seed):
    from recombine import commit
    from eject import descent
    assert 1<seconds<3600
    start=time.monotonic()
    d,r,file=current();best=d['upper_bound']
    for j in range(500):
        if time.monotonic()-start>seconds-5:break
        v,g,n=polish(r,seed+j,120,4+j%3)
        if g>1.e-6:
            r=descent(v,seed+j,3)
            path,best=commit(r,file,dict(d,upper_bound=best),j,g,'Three-way fleet assignment of depot-separated prefix, middle and suffix by alternating Hungarian matches and relaxed suffix prices.')
            file=path/'solution.npz'
        if n or j%5==0:print(j,'time',round(time.monotonic()-start,1),'changes',n,'saving',round(g,5),'best',best,flush=True)
if __name__=='__main__':run(float(sys.argv[1]),int(sys.argv[2]))

