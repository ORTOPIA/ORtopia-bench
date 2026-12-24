"""One first-week realization with exact expected second-week value, in thirteenths of a cent."""
from collections import Counter,defaultdict
def compile_branch(j,b):
    areas=j['areas'];n=len(areas);pos={o:t for t,o in enumerate(areas)}
    fleet=j['initial_fleet'];cost=j['cents_per_empty_car_mile'];limit=j['weekly_car_miles']
    mkt=[(pos[m[0]],pos[m[1]],m[3]) for m in j['market_table']]
    dist=j['distance_miles'];h0,h1=j['loaded_handling_premium_cents']
    assert 0==h0<h1
    draws=j['second_stage_draw_indices'];p=len(draws)
    # Expected order statistics at each destination. The first n0 slots save
    # the type premium as well as earning the base value of the pooled fleet.
    gains=defaultdict(Counter)
    for z in draws:
        at=defaultdict(list)
        for m,units in j['weeks'][z]['loads']:
            origin,to,credit=mkt[m];at[origin].append((credit,units))
        for dest,lst in at.items():
            rank=0
            for credit,qty in sorted(lst,reverse=True):
                for r in range(rank,rank+qty):
                    gains[dest,'total'][r]+=max(0,credit-h1)
                    gains[dest,'cheap'][r]+=max(0,credit-h0)-max(0,credit-h1)
                rank+=qty
    # row keys: supply (equality), shared observed requests / continuation pools (upper limits).
    rows=[];rhs=[];loc={}
    def row(key,cap):
        loc[key]=len(rows);rows.append(key);rhs.append(cap)
        return len(rows)-1
    for i in range(n):
        for k in (0,1):row(('supply',i,k),fleet[i][k])
    neq=len(rows)
    loads=j['weeks'][b]['loads']
    for m,qty in loads:row(('request',m),qty)
    for i in range(n):
        for g in ('total','cheap'):row((g,i),0)
    keys=[];upper=[];profits=[];terms=[]
    def col(key,ub,profit,entries):
        if ub:
            keys.append(key);upper.append(ub);profits.append(profit);terms.append(entries)
    def action(kind,i,k,to,m,cap,net):
        coefficients=[(loc['supply',i,k],1)]
        if m>=0:coefficients.append((loc['request',m],1))
        if dist[i][to]<=limit:
            coefficients.append((loc['total',to],-1))
            if k==0:coefficients.append((loc['cheap',to],-1))
        col((kind,i,k,to,m),cap,p*net,coefficients)
    for i in range(n):
        for k in (0,1):
            if not fleet[i][k]:continue
            for to in range(n):
                distance=dist[i][to]
                benefit=gains[to,'total'][0]+(gains[to,'cheap'][0] if k==0 else 0)
                if i!=to and (distance>limit or cost*distance*p>=benefit):continue
                action('E',i,k,to,-1,fleet[i][k],-cost*distance)
    for m,qty in loads:
        i,to,credit=mkt[m]
        for k in (0,1):
            action('L',i,k,to,m,min(qty,fleet[i][k]),credit-[h0,h1][k])
    action_count=len(keys)
    for i in range(n):
        for kind in ('total','cheap'):
            cap=sum(sum(r) if kind=='total' else r[0] for r in fleet)
            freq=Counter(gains[i,kind][r] for r in range(min(cap,len(gains[i,kind]))))
            for slope,width in sorted(freq.items(),reverse=True):
                if slope>0:col((kind,i,slope),width,slope,[(loc[kind,i],1)])
    return keys,upper,profits,terms,rhs,neq,action_count
