from frozen import *
from numba import njit
pid='P0487'
start=time.monotonic()
d,a,m=data(pid)
Y=d['inventory'];T=d['horizon']
K=1024;D=1<<36
cap=F(d['price_upper']);debt=F(d['debt'])
@njit
def bounds(K,D,Y,T,L,U):
    choice=np.zeros((T+1,Y+1,Y*K+1),np.int16)
    maximum_delta=0
    for stage in range(1,T+1):
        L1=L.copy();U1=U.copy()
        for y in range(1,Y+1):
            for r in range((Y-y)*K+1):
                N=U[y,r];n=L[y,r]
                bestL=K*n;bestU=K*N;ix=K
                for j in range(K):
                    h=(K-j)*L[y-1,r+j]+j*n
                    if h>bestL:
                        bestL=h;ix=j
                    e=U[y-1,r+j];slope=U[y-1,r+j+1]-e
                    assert 0<=slope<=1<<29
                    maximum_delta=max(maximum_delta,slope)
                    beta=(K-j)*slope+N-e
                    h=(K-j)*e+j*N
                    if beta>0:
                        if beta>=2*slope:h+=beta-slope
                        else:h+=(beta*beta+4*slope-1)//(4*slope)
                    if h>bestU:bestU=h
                assert 0<=bestL<=bestU<=K*D*Y
                L1[y,r]=bestL//K
                U1[y,r]=(bestU+K-1)//K
                choice[stage,y,r]=ix
        L=L1;U=U1
    return L[Y,0],U[Y,0],choice,maximum_delta

initial=[max(F(0),D*(F(r,K)-debt/cap)) for r in range(Y*K+1)]
L=np.tile([int(v) for v in initial],(Y+1,1))
U=np.tile([math.ceil(v) for v in initial],(Y+1,1))
l,u,choice,delta=bounds(K,D,Y,T,L,U)
low=cap*l/D;high=cap*u/D
prior,sell,keep,sold,term=m.tree(d)
ticks=np.zeros(len(sold),dtype=np.int16)
def policy(k,t,r):
    j=int(choice[t,Y-int(sold[k]),r]);ticks[k]=j
    if sell[k]>=0:policy(sell[k],t-1,r+j)
    if keep[k]>=0:policy(keep[k],t-1,r)
policy(0,T,0)
revenue=dict(price=float(cap)*(ticks.astype(float)/K),root_value=np.array([float(low)]))
pay=m.verify(d,a,revenue)
assert pay['passed'] and float(low)-1e-9<=pay['objective']<=float(high)+1e-9
revenue['root_value'][0]=pay['objective']
write(pid,dict(method='Convex revenue interpolation and exact quadratic interval envelope for all continuous prices',K=K,scale=D,lower_numerator=l,upper_numerator=u,max_tick_increment=delta,lower_original=str(low),upper_original=str(high),lower=math.nextafter(float(low),-math.inf),upper=math.nextafter(float(high),math.inf),seconds=time.monotonic()-start,relative_gap_upper=float((high-low)/high)),revenue)
