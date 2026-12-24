"""Exact integer verification of the dual and original directed GP replay."""
from freeze import *
from fractions import Fraction as F
import mixed479_bounds as b
D=2**24
def prove(d,a,v,price):
    assert v.dtype.kind=='i' and price.dtype.kind=='i' and price.shape==(256,4095) and (price>=0).all() and price.max()<40*D
    assert v.min()>0 and v.max()<20*D and v.shape==(257,4096) and np.array_equal(v[0],a['initial']*(D//64))
    assert d['weights']==[2,12,25] and d['safe_distance']==20
    v=v.astype('i8');price=price.astype('i8')
    # All individual terms before dot products are below 2^45.
    g=-np.diff(a['position'].astype('i8'))*(D//64)-4*d['safe_distance']*D
    val=0;res=0;y=price.sum(axis=0,dtype='i8')
    n=d['horizon'];R,Q,B=d['weights']
    for k in range(1,n+1):
        g+=v[k-1,:-1]-v[k-1,1:]
        t=v[k]-v[k-1];s=v[k,1:]-v[k,:-1];l=int(v[k,0])-int(a['reference'][k-1])*(D//64)
        val+=16*R*b.dot(t,t)+B*b.dot(s,s)+Q*l*l-b.dot(price[k-1],g)
        y-=price[k-1];side=2*B*s+y
        grad=32*R*(t if k==n else t+v[k]-v[k+1])
        grad[0]+=2*Q*l;grad[1:]+=side;grad[:-1]-=side
        res+=b.dot(grad,grad)
    return F(val,D**2)-F(res*n*(n+1),128*R*D**2)
def create(d,a):
    import solve479 as s
    s.a=a;s.d=d
    with np.load(out/'trial479.npz') as z:X=z['X'];Y=z['Y']
    price=np.rint(Y*D).astype('i8')
    prices=np.zeros((len(Y)+1,Y.shape[1]),'i8')
    prices[1:-1]=price[:-1]-price[1:];prices[-1]=price[-1]
    v=np.rint(X*D).astype('i4')
    boost=.018*np.clip((41-np.arange(1,257))/13,0,1)
    speed,_=s.close(X,boost)
    c=np.rint(np.cumsum(speed*D,axis=0)).astype('i8')
    u=np.diff(c,axis=0,prepend=0).astype('i4')
    np.savez_compressed(out/'dual479.npz',v=v,lam=prices.astype('i4'))
    np.savez_compressed(out/'independent479.npz',speed=u,scale=D)
if __name__=='__main__':
    d,a,r=read(479)
    if 'create' in sys.argv:create(d,a)
    with np.load(out/'dual479.npz') as z:bound=prove(d,a,z['v'],z['lam'])
    with np.load(out/'independent479.npz') as z:val,h=b.primal(d,a,z['speed'],int(z['scale']))
    assert bound<=val and val-bound<bound/100 and bound<=r['old_best']
    r.update(bound=float(bound),bound_exact=str(bound),feasible=float(val),feasible_exact=str(val),old_best_gap_percent=100*(r['old_best']/float(bound)-1),proof='Strong convexity with spacing multipliers. All cost and residual terms evaluated as exact integers. Human following and actuator bounds dropped only for lower bound.',original_verification=h,hashes={k:sha((out/k).read_bytes())for k in ('dual479.npz','independent479.npz','cert479.py','solve479.py')})
    print(r)
    (out/'P0479.json').write_text(json.dumps(r,indent=2))
