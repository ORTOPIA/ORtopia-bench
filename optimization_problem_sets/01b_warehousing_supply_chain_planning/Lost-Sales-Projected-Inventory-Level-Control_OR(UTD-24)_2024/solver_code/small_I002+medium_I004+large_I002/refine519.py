"""Infinite-horizon optimal average cost via a rational piecewise linear Bellman certificate."""
import math
from fractions import Fraction as F
from solve import endpoints,store

def eliminate(A):
    n=len(A)
    for j in range(n):
        k=next(k for k in range(j,n)if A[k][j])
        A[j],A[k]=A[k],A[j]
        r=A[j][j]
        A[j]=[x/r for x in A[j]]
        for k in range(n):
            if k!=j:
                s=A[k][j]
                if s:A[k]=[x-s*y for x,y in zip(A[k],A[j])]
    return [row[-1]for row in A]

def refine(d,tier,fn,end):
    i=int(d['case'].split('_')[-1])-1
    P=[F(190+35*i,1000),F(370-25*i,1000),F(440-10*i,1000)]
    assert d['lead_time']==1 and d['demand']==[0,1,2] and sum(P)==1 and min(P)>0
    assert all(abs(float(a)-b)<1e-15 for a,b in zip(P,d['masses'],strict=True))
    h,b=map(lambda x:F(str(d[x])),('holding','lost'))
    assert h>0 and b>0
    cost=lambda x:sum(p*(h*max(x-j,0)+b*max(j-x,0)) for j,p in enumerate(P))
    M=12
    def f(x,q,j):return max(x-j,0)+q
    def step(x,q,v):return cost(x)+sum(p*v[min(M,f(x,q,j))] for j,p in enumerate(P))
    # A numerical search proposes a policy. All acceptance checks below use exact rational arithmetic.
    V=[0.0]*(M+1)
    for _ in range(250):
        Z=[min(float(step(x,q,V)) for q in range(M-x+1))for x in range(M+1)]
        new=[z-Z[0] for z in Z]
        if max(abs(a-b)for a,b in zip(new,V))<1.e-11:break
        V=new
    pi=[min(range(M-x+1),key=lambda q:step(x,q,V))for x in range(M+1)]
    mat=[]
    # Unknowns g, v(1)..v(M), v(0)=0.
    for x,q in enumerate(pi):
        row=[F(1)]+[F(int(i==x))for i in range(1,M+1)]+[cost(x)]
        for j,p in enumerate(P):
            y=f(x,q,j)
            if y:row[y]-=p
        mat.append(row)
    g,*vv=eliminate(mat);v=[F(0)]+vv
    assert all(step(x,q,v)==g+v[x]for x,q in enumerate(pi))
    # v(x) is linear on integer cells, constant for x>=M. For real x,q>=0 the residual
    # has a partition by x=i, q=j and x+q=k, including all lost-sales kinks.
    # Vertices are integral. q>=M has identical residual to q=M, and x>=M+2
    # has residual c(x), increasing in x. The test below therefore covers all real actions.
    slack=min(step(x,q,v)-v[min(x,M)]-g for x in range(M+3) for q in range(M+1))
    assert slack==0
    reach={0}
    while True:
        nxt=reach|{f(x,pi[x],j)for x in reach for j in range(3)}
        if nxt==reach:break
        reach=nxt
    assert max(reach)<=M and max(pi[x]for x in reach)<=d['order_cap']
    store('bellman.json',dict(g=str(g),P=list(map(str,P)),holding=str(h),lost=str(b),
        policy=pi,bias=list(map(str,v)),reachable=sorted(reach),cap=M,
        scope='Lead 1, infinite average, all admissible actions; independent of finite proxy horizon. Masses as exact generator decimals.',
        proof='Interpolate bias linearly, constant beyond cap. Cost + E v(q+(x-D)^+) - v(x) is affine within cells cut by x=i,q=j,x+q=k. Checked all integral vertices exactly for 0<=x<=M+2,0<=q<=M. Beyond q=M unchanged and beyond x=M+2 equals increasing cost. Telescoping yields lower bound and equality on every reachable policy state.'))
    lo,hi=endpoints(g)
    return dict(lower_bound=lo,upper_bound=hi,method='Exact average-cost continuous Bellman inequalities and matching integer policy',
                optimal_value_exact=str(g),global_proof=True)

