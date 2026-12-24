from api import *

from fractions import Fraction as Q

from decimal import Decimal

import math, json, itertools,collections

from functools import lru_cache

def exact(sense,obj,decision,method,checks):
    obj=Q(obj); v=float(obj)
    decision['objective_value']=v
    checks['exact_value']=str(obj)
    save(sense,v,decision,bound=v,proof=True,method=method,checks=checks)

def p0447():
    rates=x['fare_products_cents'];n=len(rates);types=x['preference_types'];bags=[[]for _ in rates]
    for row in types:
        assert max(row['rank'])-min(row['rank'])<=3
        bags[max(row['rank'])].append(row)
    tabs=[]
    for j,bag in enumerate(bags):
        table=[]
        for mask in range(16):
            mass=money=0
            for row in bag:
                for k in row['rank']:
                    if mask&(1<<(j-k)):
                        mass+=row['weight'];money+=row['weight']*rates[k];break
            table.append((mass,money))
        tabs.append(table)
    decode={}
    def oracle(nu,de):
        cur={0:(0,0,0,0)}
        for j,tab in enumerate(tabs):
            nxt={}
            for prev,(score,s,v,code) in cur.items():
                for bit in range(2):
                    k=prev*2+bit;ds,dv=tab[k]
                    new=score+dv*de-nu*ds,s+ds,v+dv,code+(bit<<j)
                    if k%8 not in nxt or new>nxt[k%8]:nxt[k%8]=new
            cur=nxt
        _,s,v,code=max(cur.values());decode[s,v]=code;return s,v
    decode[0,0]=0
    pts={(0,0),oracle(0,1)};stk=[tuple(sorted(pts))]
    while stk:
        l,r=stk.pop();nu=r[1]-l[1];de=r[0]-l[0];q=oracle(nu,de)
        if (q[1]-l[1])*de>nu*(q[0]-l[0]):
            assert l[0]<q[0]<r[0]
            stk.extend([(l,q),(q,r)]);pts.add(q)
    h=sorted(pts)
    for m,y in h:
        code=decode[m,y];mass=value=0
        for row in types:
            for k in row['rank']:
                if code&(1<<k):mass+=row['weight'];value+=row['weight']*rates[k];break
        assert (mass,value)==(m,y)
    # Pricing slope = value of an additional seat. Segment search uses only integer comparisons.
    alpha=Q(x['arrival_num'],x['arrival_den']*sum(g['weight'] for g in types));a,d=alpha.numerator,alpha.denominator
    n=x['capacity'];den=1;V=[0]*(n+1);values=[V.copy()];menus=[]
    for t in range(x['horizon']):
        nxt=[0];menu=[]
        for k in range(1,n+1):
            slope=V[k]-V[k-1];assert slope>=0
            l=0;r=len(h)-1
            while l<r:
                j=(l+r)//2
                if (h[j+1][1]-h[j][1])*den>(h[j+1][0]-h[j][0])*slope:l=j+1
                else:r=j
            q,v=h[l]
            nxt.append(V[k]*d+a*(v*den-q*slope));menu.append(str(decode[h[l]]))
        den*=d;V=nxt;values.append([z/den for z in V]);menus.append(menu)
    exact('max',Q(V[-1],den),dict(menus=menus,values=values),'Exact width-three preference DP and upper hull, integer backward induction in cents',dict(hull_vertices=len(h),menus_checked_by_width_dp='2^204',horizon=len(menus),units='cents'))


if __name__=='__main__':
    p0447()
