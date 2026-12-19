"""Independent enumeration by tree leaf balances and dual-potential propagation, plus trace conservation."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache


@lru_cache(maxsize=4)
def rooted_trees(n):
    edges=[(i,n+j) for i in range(n) for j in range(n)]+[(n+j,2*n) for j in range(n)]
    result=[]
    for selected in combinations(range(len(edges)),2*n):
        adj=[[] for _ in range(2*n+1)]
        for e in selected:
            u,v=edges[e];adj[u].append((v,e));adj[v].append((u,e))
        seen={2*n};order=[];stack=[2*n]
        while stack:
            v=stack.pop()
            for u,e in adj[v]:
                if u in seen:continue
                seen.add(u);stack.append(u);order.append((v,u,e))
        if len(seen)==2*n+1:result.append(order)
    return edges,result


def independently(d):
    n=d["I"];l=n*n; dem=d["lambda"]; caps=[m-d["epsilon"] for m in d["mu"]];den=d["theta_denominator"];w=d["theta_numerator"]+[0]*n
    edges,trees=rooted_trees(n)
    flowvals=[];primal0=dual=0;mindelta=None;minloads=[sum(dem)]*n;maxloads=[0]*n;loads_per_server=[set() for _ in dem]
    best=-1;opt=None;price=None;bestdual=None
    b=dem+[-v for v in caps]+[sum(caps)-sum(dem)]
    b0=dem+[-v for v in d["mu"]]+[sum(d["mu"])-sum(dem)]
    for order in trees:
        values=[0]*(l+n);bo=b.copy();bp=b0.copy();basic=[];orig=[];pot=[0]*(2*n+1)
        for parent,child,e in order:
            if e<l:pot[child]=w[e]-pot[parent]
            else:pot[child]=0
        for parent,child,e in reversed(order):
            # Edges oriented customer -> server and root -> server.
            positive=child<n or child==2*n
            z=bo[child] if positive else -bo[child]
            z0=bp[child] if positive else -bp[child]
            values[e]=z;basic.append(z);orig.append(z0)
            bo[parent]+=bo[child];bp[parent]+=bp[child]
        if min(orig)>=0:
            assert min(orig)>0
            primal0+=1
        if min(basic)>=0:
            assert min(basic)>0
            val=sum(v*c for v,c in zip(values,w));flowvals.append(val)
            pos=min(basic[h] for h,(_,_,e) in enumerate(reversed(order)) if e<l)
            mindelta=pos if mindelta is None else min(mindelta,pos)
            for j in range(n):
                r=sum(values[j:l:n]);minloads[j]=min(minloads[j],r);maxloads[j]=max(maxloads[j],r);loads_per_server[j].add(r)
            if val>best:best=val;opt=values
        inequalities=[pot[i]+pot[n+j]-w[i*n+j] for i in range(n) for j in range(n)]+pot[n:2*n]
        if min(inequalities)>=0:
            assert inequalities.count(0)==2*n
            dual+=1;v=sum(x*y for x,y in zip(dem+caps,pot))
            if bestdual is None or v<bestdual:bestdual=v;price=pot[:2*n]
    assert best==bestdual and flowvals.count(best)==1
    flowvals.sort()
    hbound=D(1)
    with localcontext() as ctx:
        ctx.prec=50
        for j,loads in enumerate(loads_per_server):
            mu=D(d["mu"][j]);assert min(loads)>0 and max(loads)<=caps[j]
            for rate in loads:
                r=D(rate);log=(r/mu).ln();g=mu-r
                hbound=max(hbound,(3*(r+mu)*log-2*(g*g+9*r*mu*log*log).sqrt())/(2*g*g*log))
    assert d["alpha"]>=hbound and d["H0"]>=max(1,F(4,mindelta))
    return {"objective_rate":str(F(best,den)),"runner_up_gap":str(F(best-flowvals[-2],den)),
        "optimal_flow":opt[:l],"optimal_slack":opt[l:],"dual_numerator":price,"actions":len(flowvals),"bases":len(trees),
        "dual_basic_feasible":dual,"nonsingular_feasible_bases_at_epsilon_zero":primal0,"x_min":mindelta,
        "min_server_rates_across_actions":minloads,"max_server_rates_across_actions":maxloads,"alpha_threshold_direct_50digits":str(hbound)}
