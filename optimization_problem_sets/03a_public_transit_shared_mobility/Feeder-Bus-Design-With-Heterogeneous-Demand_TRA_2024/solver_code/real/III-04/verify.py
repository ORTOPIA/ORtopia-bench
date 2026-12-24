"""Two-sided continuum certificate from frozen RideACTA inputs. All operations use rational bounds."""
import hashlib,json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
P=Path(__file__).resolve().parent
def original(name):return P/name if (P/name).is_file() else P.parent/name
def sha(q):return hashlib.sha256(q.read_bytes()).hexdigest()
casepath=original('case.json');modelpath=original('mathematical_model.tex');source=original('source.json')
assert sha(casepath)=='a4a9ed8500f14eba220c73f682f1371a167c41554cdd476f9d5b9df0f55218ef'
assert sha(modelpath)=='1549b70bb9d9d81c6d4db05f06f8d764ea185e214d2a8ed6fd01c065905439d6'
assert sha(source)=='0fb5f05162ababf5f2c2549953b089dd9e628b9cb426c95e16948df6bde8fdce'
case=json.loads(casepath.read_text(),parse_float=F);d=case['parameters'];b=case['hourly_corner_weights']
witness=json.loads((P/'witness.json').read_text());nx=witness['nx'];ny=witness['ny']
assert (nx,ny)==(256,192) and len(witness['tangent_anchors'])==nx+1 and len(witness['feasible_strips'])==nx
L,W=F(d['L']),F(d['W']); dx,dy=L/nx,W/ny; walk=F(d['walk_kmh']);speed=F(d['bus_kmh'])
lo,ht,hi=(F(d[k]) for k in ['min_headway_hours','trunk_headway_hours','max_headway_hours'])
a,b0,t0=(F(d[k],3600) for k in ['alight_sec','board_sec','stop_sec'])
i,u,v=(F(d[k])/d['value_of_time'] for k in ['cost_stop_hour','cost_bus_hour','cost_bus_km'])
z=u*t0;K=d['capacity']
def endpoints(k,x):
    c=b[k]
    return [4*((L-x)*c[0][j]+x*c[1][j])/(L*L*W) for j in range(2)]
def quantities(x):
    p=endpoints('p',x);q=endpoints('d',x)
    return W*sum(p)/2,W*sum(q)/2,p[0]+q[0],p[1]+q[1]
def op(x):return (v+u/speed)*(W+x)
def line(P0,D0,p2,d2,x,s,h,k):
    return ((P0+D0)*s/(4*walk)+b0*ht*d2*s/2,P0*h/2,D0*k/2,
            (a+b0)*p2*s*h/2,a*d2*s*k/2,op(x)/(s*h),op(x)/(s*k))
def density(left,right,y):return left+(right-left)*y/W
def tail(left,right,y):return (W-y)*(right+density(left,right,y))/2
G=10**14
def root(q):
    assert q>=0
    return F(isqrt(q.numerator*G**2//q.denominator),G)
def rounddown(q,n):return F((q*n).__floor__(),n)
def roundup(q,n):return F((q*n).__ceil__(),n)
def dec(q,n):
    k=(q*10**n);assert k.denominator==1 and k>=0
    return f'{k.numerator//10**n}.{k.numerator%10**n:0{n}d}'
for matrix in b.values():
    assert all(matrix[r][0]>=matrix[r][1]>0 for r in range(2))
    assert all(matrix[0][j]>=matrix[1][j]>0 for j in range(2))
fixed=F()
for role,mat in b.items():
    transfer=d['feeder_to_trunk_walk_hours']+ht/2 if role=='p' else d['trunk_to_feeder_walk_hours']
    for m in range(2):
        for n in range(2):
            fixed+=mat[m][n]*((L*(m+1)+W*(n+1))/(3*speed)+transfer+u*(a+b0))
p00,d00,*_=quantities(0);p10,d10,*_=quantities(L)
corP=((p10-p00)/(2*nx))**2;corD=((d10-d00)/(2*nx))**2
small,big=F(1,100),F(10000)
assert K/(p10*lo)<=big and hi/lo<7 and ht>=lo
smallfloor=2*op(0)/(small*hi)
def node_lower(j):
    s,h,k=map(F,witness['tangent_anchors'][j])
    assert small<=s<=big and lo<=h<=hi and ht<=k<=hi
    x=j*dx
    pp,dd,ll,rr=quantities(x);ps,ds=pp**2-corP,dd**2-corD
    assert ps>=0 and ds>=0
    v1,v2,v3,v4,v5,v6,v7=line(pp,dd,ps,ds,x,s,h,k)
    cost=v1+v2+v3+v4+v5+v6+v7
    base=(i+z*(1/h+1/k))/s
    grads=[v1+v4+v5-v6-v7,v2+v4-v6,v3+v5-v7]
    ratio_lo=F(0)
    for m in range(ny):
        yl=m*dy;yr=(m+1)*dy
        dr=density(ll,rr,yr);true=tail(ll,rr,yr)
        # Exact right-end tangent to the y-tail, evaluated on the left and right.
        for den,tr in [(density(ll,rr,yl),true+dy*dr),(dr,true)]:
            ac=den/(4*walk);Q=t0*tr+base
            cost+=dy*root(ac*Q)
            ratio_lo+=dy/2*root(ac/Q)
    ratio_hi=ratio_lo+W/G
    for raw,mag,where,lower,upper,span in zip(grads,[base,z/(s*h),z/(s*k)],
              [s,h,k],[small,lo,ht],[big,hi,hi],[14,2,2]):
        gl=raw-ratio_hi*mag;gu=raw-ratio_lo*mag
        allowance=max(-gl if where<upper else 0,gu if where>lower else 0,F(0))
        cost-=span*allowance
    return min(smallfloor,rounddown(cost,G))
def strip_upper(j):
    s,h,k=map(F,witness['feasible_strips'][j])
    assert s>0 and lo<=h<=hi and ht<=k<=hi
    xp=j*dx;xq=xp+dx;m=(xp+xq)/2
    pp,dd,ll,rr=quantities(m)
    pp0,dd0,*_=quantities(xp);pp1,dd1,*_=quantities(xq)
    assert max(s*h*pp0,s*h*pp1,s*k*dd0,s*k*dd1)<=K
    ps=(pp0**2+pp0*pp1+pp1**2)/3;ds=(dd0**2+dd0*dd1+dd1**2)/3
    total=sum(line(pp,dd,ps,ds,m,s,h,k))
    base=(i+z*(1/h+1/k))/s
    for m in range(ny):
        l=m*dy;r=l+dy;mid=(l+r)/2
        density_mean=density(ll,rr,mid)
        tail_mean=(tail(ll,rr,l)+4*tail(ll,rr,mid)+tail(ll,rr,r))/6
        aa=density_mean/(4*walk);qq=t0*tail_mean+base
        # Feasible B is exactly sqrt(qq/aa) on this rectangle.
        total+=2*dy*(root(aa*qq)+F(1,G))
    return roundup(total,G)
lb=fixed;ub=fixed
for j in range(nx+1):
    lb+=dx*(F(1,2) if j in (0,nx) else 1)*node_lower(j)
for j in range(nx):ub+=dx*strip_upper(j)
newlo,newhi=rounddown(lb,10**9),roundup(ub,10**9)
assert newlo<=newhi
print(json.dumps(dict(continuous_full_domain_lower=dec(newlo,9),feasible_continuous_upper=dec(newhi,9))))
