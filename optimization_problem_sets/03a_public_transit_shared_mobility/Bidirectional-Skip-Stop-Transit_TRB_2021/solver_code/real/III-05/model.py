from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'III-05'
ANSWER=PROJECT/'solutions'/'real'/'III-05'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0529'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

BASE=DATA
def pin(pid):
 need(pid==PID,'identifier')
 return dict(input_path=str(INPUT),input_sha=sha(INPUT),decision_path=str(RESULT))


from math import comb, factorial, floor, ceil

from functools import lru_cache

import math,bisect

Q=F

require=need

pid='P0529'

r0=pin(pid)

x=rd(r0['input_path'])

def weights():
    # Closed rational Newton-Cotes integration weights on 0,1/8,...,1.
    nodes=[F(i,8) for i in range(9)]
    result=[]
    for i,u in enumerate(nodes):
        poly=[F(1)]; denom=F(1)
        for j,v in enumerate(nodes):
            if j==i: continue
            new=[F(0)]*(len(poly)+1)
            for k,val in enumerate(poly):
                new[k]-=v*val; new[k+1]+=val
            poly=new; denom*=u-v
        result.append(sum(p/(k+1) for k,p in enumerate(poly))/denom)
    return result

def moments(c):
    w=c["uniform_width_m"]; lm=c["loop_length_m"]
    weights9=weights(); totals=[F(0)]*4
    # Integrate the actual degree-seven relative-offset density on each knot interval.
    # Direction changes and corners of shortest-path distance are additional cuts.
    for i,row in enumerate(c["od_riders_per_hour"]):
        for j,mass in enumerate(row):
            if not mass: continue
            left=c["nodes"][j]["chainage_m"]-c["nodes"][i]["chainage_m"]-4*w
            right=left+8*w
            knots=sorted({F(left+k*w) for k in range(9)} | {F(k*lm,2) for k in range(floor(2*left/lm)-1,ceil(2*right/lm)+2) if left<F(k*lm,2)<right})
            part=[F(0)]*4
            for l,r in zip(knots,knots[1:]):
                mid=(r+l)/2; direction=int(mid%lm>F(lm,2))
                for ix,weight in enumerate(weights9):
                    u=l+(r-l)*ix/8
                    val=sum((-1)**k*comb(8,k)*max(u-left-k*w,0)**7 for k in range(9))/F(factorial(7)*w**8)
                    require(val>=0,"negative density")
                    q=val*weight*(r-l)
                    distance=min(u%lm,(-u)%lm)/1000
                    part[direction]+=q
                    part[direction+2]+=q*distance
            require(sum(part[:2])==1,"kernel not unit mass")
            totals=[a+b*mass for a,b in zip(totals,part)]
    return totals

L=Q(x['loop_length_m'],1000);w=Q(x['uniform_width_m'],1000);z=[Q(t['chainage_m'],1000)for t in x['nodes']]

L=Q(x['loop_length_m'],1000);w=Q(x['uniform_width_m'],1000);z=[Q(t['chainage_m'],1000)for t in x['nodes']]

L=Q(x['loop_length_m'],1000);w=Q(x['uniform_width_m'],1000);z=[Q(t['chainage_m'],1000)for t in x['nodes']]

N=sum(map(sum,x['od_riders_per_hour']))

def add(a,b):
    return [(a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0)for i in range(max(len(a),len(b)))]

def mult(c,a):return [c*t for t in a]

def diff(a,b):return add(a,mult(-1,b))

def mul(a,b):
    out=[Q(0)]*(len(a)+len(b)-1)
    for i,p in enumerate(a):
        for j,q in enumerate(b):out[i+j]+=p*q
    return out

def ig(a,h,c=0):return [c]+[h*t/(i+1)for i,t in enumerate(a)]

def val(a,t):
    ret=0
    for v in a[::-1]:ret=ret*t+v
    return ret

def cdf(p,hw,zh):
    n=(p-zh+2*w)//L
    if p-zh+2*w-n*L>=4*w:return [Q(n+1)]
    a=[Q(n)]
    for i in range(5):
        d=p-zh+(2-i)*w-n*L
        if d>=0:a=add(a,mult(Q((-1)**i*comb(4,i),24)/w**4,[comb(4,j)*hw**j*d**(4-j)for j in range(5)]))
    return a

def shape():
    grid=sorted(set([(v+k*w+t)%L for v in z for k in range(-2,3) for t in (0,L/2)]+[Q(0),L]))
    chunks=[];e=[0,0,0];T=[Q(0)]*4;Z=[Q(0)]*2
    for a,b in zip(grid,grid[1:]):
        h=b-a;M=[cdf(a,h,u)for u in z];g=[diff(cdf(a+L/2,h,u),m)for u,m in zip(z,M)]
        d=[[v*i/h for i,v in enumerate(m)if i]or [0] for m in M]
        P=[[]for _ in range(4)];J=[]
        for i,row in enumerate(x['od_riders_per_hour']):
            for j,val in enumerate(row):
                if not val:continue
                for k,(c,f) in enumerate(((d[i],g[j]),(d[j],diff([1],g[i])),(d[i],diff([1],g[j])),(d[j],g[i]))):
                    P[k]=add(P[k],mult(val,mul(c,f)))
                J=add(J,mult(val,mul(d[i],M[j])))
        for k in range(4):T[k]+=sum(ig(P[k],h))
        U=add(P[0],P[1]);V=add(P[2],P[3]);J=ig(J,h,e[2]);C1=ig(diff(P[0],P[1]),h,e[0]);C2=ig(diff(P[3],P[2]),h,e[1])
        e=[sum(q)for q in (C1,C2,J)]
        for k,C in enumerate((C1,C2)):Z[k]+=sum(ig(C,h))
        chunks.append([a,b,U,V,C1,C2,J,*M])
    u,v,z1,z2=moments(x);assert T==[u,u,v,v]and e[0]==e[1]==0
    for row in chunks:
        row[4][0]+=(z1-Z[0])/L
        row[5][0]+=(z2-Z[1])/L
    for a,b in zip(chunks,chunks[1:]):
        assert all(sum(p)==q[0]for p,q in zip(a[2:],b[2:]))
    assert all(sum(p)==q[0]+1 for p,q in zip(chunks[-1][7:],chunks[0][7:]))
    return chunks

p={k:Q(v)for k,v in x['parameters'].items()}

K=p['capacity'];v=p['speed_kmh'];r=p['walk_kmh'];tau=p['dwell_hours'];mu=p['dollars_per_user_hour'];tr=p['transfer_hours']

K=p['capacity'];v=p['speed_kmh'];r=p['walk_kmh'];tau=p['dwell_hours'];mu=p['dollars_per_user_hour'];tr=p['transfer_hours']

K=p['capacity'];v=p['speed_kmh'];r=p['walk_kmh'];tau=p['dwell_hours'];mu=p['dollars_per_user_hour'];tr=p['transfer_hours']

K=p['capacity'];v=p['speed_kmh'];r=p['walk_kmh'];tau=p['dwell_hours'];mu=p['dollars_per_user_hour'];tr=p['transfer_hours']

K=p['capacity'];v=p['speed_kmh'];r=p['walk_kmh'];tau=p['dwell_hours'];mu=p['dollars_per_user_hour'];tr=p['transfer_hours']

K=p['capacity'];v=p['speed_kmh'];r=p['walk_kmh'];tau=p['dwell_hours'];mu=p['dollars_per_user_hour'];tr=p['transfer_hours']

ph=p['dollars_per_vehicle_hour']/mu;pk=p['dollars_per_vehicle_km']/mu;ps=p['dollars_per_stop_hour']/mu;fixed=2*L*p['dollars_per_line_km_hour']/mu

ph=p['dollars_per_vehicle_hour']/mu;pk=p['dollars_per_vehicle_km']/mu;ps=p['dollars_per_stop_hour']/mu;fixed=2*L*p['dollars_per_line_km_hour']/mu

ph=p['dollars_per_vehicle_hour']/mu;pk=p['dollars_per_vehicle_km']/mu;ps=p['dollars_per_stop_hour']/mu;fixed=2*L*p['dollars_per_line_km_hour']/mu

ph=p['dollars_per_vehicle_hour']/mu;pk=p['dollars_per_vehicle_km']/mu;ps=p['dollars_per_stop_hour']/mu;fixed=2*L*p['dollars_per_line_km_hour']/mu

d1,d2,t1,t2=moments(x)

X=shape();br=[r[0]for r in X];M0=[p[0]for p in X[0][7:]];Jend=sum(X[-1][6])

X=shape();br=[r[0]for r in X];M0=[p[0]for p in X[0][7:]];Jend=sum(X[-1][6])

X=shape();br=[r[0]for r in X];M0=[p[0]for p in X[0][7:]];Jend=sum(X[-1][6])

X=shape();br=[r[0]for r in X];M0=[p[0]for p in X[0][7:]];Jend=sum(X[-1][6])

OD=x['od_riders_per_hour'];N=sum(map(sum,OD))

OD=x['od_riders_per_hour'];N=sum(map(sum,OD))

@lru_cache(maxsize=20000)
def primitive(u):
    n,t=divmod(u,L)
    seg=X[bisect.bisect_right(br,t)-1]
    xx=(t-seg[0])/(seg[1]-seg[0])
    J,*M=(val(p,xx)for p in seg[6:])
    return J+n*Jend+n*(n-1)*N//2+n*sum((a-b)*sum(row)for a,b,row in zip(M,M0,OD)),[m+n for m in M]

def triangle(u,v):
    if u>=v:return Q(0)
    J1,M1=primitive(u);J2,M2=primitive(v)
    f=J1-J2+sum((b-a)*sum(s*j for s,j in zip(row,M2))for a,b,row in zip(M1,M2,OD))
    assert f>=0
    return f

def precision(t):
    return Q(round(t*10**9),10**9)

def up(t):return Q(math.ceil(t*10**12),10**12)

def down(t):return Q(math.floor(t*10**12),10**12)

def zones(n):
    idx=0;chunks=X
    for i in range(n):
        a=i*L/n;b=a+L/n
        while chunks[idx][1]<=a:idx+=1
        lo=[10**9]*4;hi=[-10**9]*4
        for c in chunks[idx:]:
            u,v=c[:2];h=v-u
            if u>=b:break
            tl=(max(a,u)-u)/h;th=(min(b,v)-u)/h
            for j,p in enumerate(c[2:6]):
                # Bernstein control points on the clipped interval, rounded out later.
                m=len(p)-1
                dc=[sum(p[k]*comb(k,l)*tl**(k-l)for k in range(l,m+1))*(th-tl)**l for l in range(m+1)]
                bc=[sum(dc[k]*comb(t,k)/comb(m,k)for k in range(t+1))for t in range(m+1)]
                lo[j]=min(lo[j],min(bc));hi[j]=max(hi[j],max(bc))
        yield [max(0,down(t)) for t in lo],[up(t) for t in hi]

def check(d,u):
    need(d==x,"input mismatch")
    refine=4
    need(set(u)=={'type','m','H','s','D'},'spatial fields')
    m1,m2=u['m'];H1,H2=map(Q,u['H'])
    s=list(map(Q,u['s']));D=list(map(Q,u['D']));n=len(s)
    assert n==len(D)and n>0 and all(a>=b>0 for a,b in zip(D,s))
    assert 1<=m1<=4 and 1<=m2<=4 and isinstance(m1,int)and isinstance(m2,int)
    assert all(H>=p['min_headway_hours']+(m>1)*tau for H,m in zip([H1,H2],[m1,m2]))
    a1=1-Q(1,m1);a2=1-Q(1,m2);a=a1+a2
    f1=1/H1;f2=1/H2
    const=fixed+(t1+t2)/v+(H1*d1+H2*d2)/2+(pk+ph/v)*(f1+f2)*L
    G=(m2*H2-m1*H1)*(a1-a2)/2+a*a*tau/6;R=a/(3*v);U=a*(2-a)*tau/6
    low=high=0;max1=max2=0;dx=L/n
    for i,(lo,hi)in enumerate(zones(n)):
        j=(i+1)%n
        iters=refine if D[i]==s[i]and D[j]==s[j]else max(refine,8 if abs(D[i]-D[j])>1 else refine)
        for k in range(iters):
            t=Q(k,iters);tt=Q(k+1,iters);u=(i+t)*dx;y=(i+tt)*dx
            interp=lambda l,p:l[i]*(1-p)+l[j]*p
            dl,du=sorted((interp(D,t),interp(D,tt)))
            sl,su=sorted((interp(s,t),interp(s,tt)))
            ql,qu=sorted((1-interp(s,t)/interp(D,t),1-interp(s,tt)/interp(D,tt)))
            cl=cu=Q(0)
            if qu:
                assert y+du/2<=2*L and u-du/2>=-L
                cl=down(triangle(y-dl/2,u+dl/2))
                cu=up(triangle(u-du/2,y+du/2))
            max1=max(max1,(hi[2]+a*qu*qu*cu/2)*H1)
            max2=max(max2,(hi[3]+a*qu*qu*cu/2)*H2)
            def block(P,ql,qu,sl,su):
                A=(P[0]+P[1])/(4*r)
                B0=tau*((P[2]+P[3])*a1+ph*(f1*a1+f2*a2))
                B1=tau*((P[2]+P[3])*(1-a1)+ph*(f1*(1-a1)+f2*(1-a2)))+ps
                E=((m1-1)*H1*P[0]+(m2-1)*H2*P[1])/2
                F=tr*(a1*P[0]+a2*P[1])/2
                return A*sl+(B0*(1-qu)+B1)/su+E*ql+F*ql*ql
            gl=min(G/dl,G/du)+R+U/su;gh=max(G/dl,G/du)+R+U/sl
            al=block(lo,ql,qu,sl,su)+gl*(cl*ql*ql if gl>0 else cu*qu*qu)
            ah=block(hi,qu,ql,su,sl)+gh*(cu*qu*qu if gh>0 else cl*ql*ql)
            assert al<=ah
            low+=down(al*(y-u));high+=up(ah*(y-u))
    assert max(max1,max2)<=K
    return dict(passed=True,scope='Periodic continuous interpolation, exact shared-triangle interpretation Eq. (5), printed Eq. (8). Rigorous rational endpoint arithmetic applied to recomputed Bernstein ranges.',max_load_upper=[float(max1),float(max2)],capacity=int(K),cells=n,subdivision=refine,lower_by_policy=float(low+const),upper_by_policy=float(high+const),upper_rounded=up(high+const),range_s_km=[float(min(s)),float(max(s))],range_D_km=[float(min(D)),float(max(D))],range_T=[float(min(d/g for d,g in zip(D,s))),float(max(d/g for d,g in zip(D,s)))],nodes_bay_exceeds_loop=sum(t>L for t in D))
