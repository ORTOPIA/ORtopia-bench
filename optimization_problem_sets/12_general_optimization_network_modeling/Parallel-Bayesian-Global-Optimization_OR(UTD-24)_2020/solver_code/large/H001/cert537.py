"""Evaluator-side proof only. Never feed this script, inputs or result to a black-box contestant."""
from freeze import *
import design537_provider as p
import design537 as m
import tempfile
from fractions import Fraction as F
@njit
def back(cost,lo,hi,x,y,z,price,width):
    # row[i,s] is the least tail cost given that previous u=s
    n=len(x)
    for i in range(n-1,-1,-1):
        a=cost[i+1,0];b=cost[i+1,1]+x[i]*width+price
        for s in range(2):
            c=a+(y[i]+z[i-1]*s)*width+price
            v=min(a,b,c)
            l=2*n;h=-1
            if a==v:l=lo[i+1,0];h=hi[i+1,0]
            if b==v:l=min(l,lo[i+1,1]+1);h=max(h,hi[i+1,1]+1)
            if c==v:l=min(l,lo[i+1,0]+1);h=max(h,hi[i+1,0]+1)
            cost[i,s]=v;lo[i,s]=l;hi[i,s]=h
@njit
def follow(cost,lo,hi,x,y,z,price,width,k):
    n=len(x);s=0;w=np.zeros((n,2),np.uint8)
    for i in range(n):
        v=cost[i,s]
        if v==cost[i+1,0] and lo[i+1,0]<=k<=hi[i+1,0]:
            s=0
        elif v==cost[i+1,0]+(y[i]+z[i-1]*s)*width+price and lo[i+1,0]<=k-1<=hi[i+1,0]:
            w[i,1]=16;s=0;k-=1
        elif v==cost[i+1,1]+x[i]*width+price and lo[i+1,1]<=k-1<=hi[i+1,1]:
            w[i,0]=16;s=1;k-=1
        else:
            return i,w
    return n,w
def certify(d,a,r):
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        dest=Path(tmp)/'provider'
        regen=p.freeze(dest)
        assert regen==d and m.sha(dest/'design-oracle.npz')==d['oracle_sha256']
        with np.load(dest/'design-oracle.npz') as arr:theta=arr['residual']
    n=d['pairs'];K=d['resource']
    x=a['linear'][:,0].astype('i8')+theta[0]
    y=a['linear'][:,1].astype('i8')+theta[1]
    z=a['coupling'].astype('i8')+theta[2]
    assert max(abs(x).max(),abs(y).max(),abs(z).max())<300 and n==1000003
    i=int(np.argmax(np.minimum(x+np.minimum(z,0),y+np.minimum(np.roll(z,1),0))))
    floor=-min(int(x[i])+min(int(z[i]),0),int(y[i])+min(int(z[i-1]),0))
    x,y,z=[np.roll(ar,-i) for ar in (x,y,z)]
    c=np.zeros((n+1,2),'i8');lo=np.zeros((n+1,2),'i4');hi=lo.copy()
    for width in (1,2,6,60,2520):
        a0=max(floor+1,1)*width;a1=300*width
        found=False
        while a0<=a1:
            price=(a0+a1)//2
            back(c,lo,hi,x,y,z,price,width)
            if hi[0,0]<K:a1=price-1
            elif lo[0,0]>K:a0=price+1
            else:
                found=True
                break
        if found:break
    print('found, anchor, width, price, lower_count, upper_count',found,i,width,price,lo[0,0],hi[0,0])
    assert found and price>floor*width and price>=0
    bound=F(int(c[0,0])-price*K,width)
    count,w=follow(c,lo,hi,x,y,z,price,width,K)
    print('bound',bound,'recovered',count,'of',n)
    assert count==n and not w[0].any()
    w=np.roll(w,i,axis=0)
    assert m.design_ok(d,w) and int(w.sum())==16*K
    val=F(p.value(d,a,theta,w),16**2)
    assert bound==val
    np.savez_compressed(out/'independent537.npz',design=w,scale=16)
    r.update(solution_sha256=sha((out/'independent537.npz').read_bytes()),bound=int(bound),optimum_exact=str(bound),feasible=int(val),oracle_sha256=d['oracle_sha256'],anchor=i,price=str(F(price,width)),minimum_count=int(lo[0,0]),maximum_count=int(hi[0,0]),anchor_penalty_threshold=floor,penalized_minimum=str(F(int(c[0,0]),width)),old_best_gap_percent=100*(r['old_best']-float(bound))/abs(float(bound)),proof='Offline evaluator-side certificate for the frozen continuous objective only. Not a black-box contest entry. Separate from all existing contestants.',design_sha256=sha(w.tobytes()),script_sha256=sha(Path(__file__).read_bytes()))
    print(r)
    (out/'P0537.json').write_text(json.dumps(r,indent=2))
if __name__=='__main__':certify(*read(537))

