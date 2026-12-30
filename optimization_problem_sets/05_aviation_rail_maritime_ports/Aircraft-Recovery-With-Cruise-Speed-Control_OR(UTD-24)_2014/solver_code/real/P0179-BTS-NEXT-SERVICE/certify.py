from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0179-BTS-NEXT-SERVICE'
ANSWER=PROJECT/'solutions'/'real'/'P0179-BTS-NEXT-SERVICE'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'bounds.json'
PID='P0179'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

from collections import defaultdict
x=rd(INPUT);solution=rd(RESULT)
v=solution['decisions']['values'];w=x['native_window'];N=len(x['legs']);L=x['legs']+w['terminal_slots'];A=x['aircraft'];n=w['n'];p=w['psg']
assert all(L[i]['original']==L[n[i]]['original']for i in range(len(L)))

E=w['E_undirected']
assert len(E)==445
same=lambda i,j:L[i]['original']==L[j]['original']
def Q(v):return F(str(v))
width=10**10
floor=lambda q:math.floor(width*q)
ceil=lambda q:math.ceil(width*q)
adj=[[i]for i in range(len(L))]
for i,j,c in E:
    if same(i,j):adj[i].append(j);adj[j].append(i)
    else:
        assert max(A[L[i]['original']]['seats']-p[n[j]],A[L[j]['original']]['seats']-p[n[i]])>0
fuel_low=fuel_hi=0;low_t=[];hi_t=[]
for i,r in enumerate(L):
    k=r['original'];nom=Q(r['dist'])/r['base_time']if i<N else Q(w['nominal_marker_speed'][k])
    top=nom*Q(x['upper_speed_factor']);point=min(top,max(nom,Q(v['v[%d,%d]'%(i,k)])))
    a,b,c,d=map(Q,A[k]['coeff']);D=Q(r['dist'])
    def g(z):return D*(a*z*z+b*z+c/z**2+d/z**3)
    grad=D*(2*a*point+b-2*c/point**3-3*d/point**4)
    lower=g(point)+min(grad*(nom-point),grad*(top-point))-g(nom)
    fuel_low+=floor(lower)
    fuel_hi+=ceil(g(point)-g(nom))
    low_t.append(floor(D/top));hi_t.append(ceil(D/point))
def propagate(tt):
    lag=[0]*len(L)
    for zz in range(len(L)):
        changed=False
        for i,row in enumerate(L):
            y=n[i]
            for j in adj[i]:
                delta=lag[j]+tt[j]+width*(L[j]['dep']+L[j]['noncruise']+(x['turn_minutes']if j<N else 0)-L[y]['dep'])
                if delta>lag[y]:lag[y]=delta;changed=True
        if not changed:break
    assert not changed and max(lag[N:])==0 and max(lag)<=width*x['delay_cap']
    return sum(max(0,h+t+width*(r['dep']+r['noncruise']-r['arr']))for h,t,r in zip(lag,tt,L))
lo=propagate(low_t);hi=propagate(hi_t)
price=Q(x['fuel_price'])+Q(x['carbon_price'])*Q(x['kappa'])
assert fuel_hi<0
lb=F(floor((lo*x['delay_price']+fuel_low*price)/width),width)
ub=F(ceil((hi*x['delay_price']+fuel_hi*price)/width),width)
assert lb<=ub 

print(float(lb),float(ub),(ub-lb)/abs(ub))
