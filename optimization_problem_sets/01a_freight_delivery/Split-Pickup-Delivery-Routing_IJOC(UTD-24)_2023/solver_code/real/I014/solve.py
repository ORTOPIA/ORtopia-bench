"""Compute a global relaxation and construct an operationally load-feasible tour."""
from pathlib import Path
from functools import lru_cache
import json
root=Path(__file__).resolve().parent
a=json.loads((root/'instance.json').read_text());n=a['end']-1;Q=a['capacity']; q=a['q']
c=[r[:n+1] for r in a['cost'][:n+1]]
for i in range(n+1):c[i][i]=0
closure=[r[:] for r in c]
for k in range(n+1):
    for i in range(n+1):
        for j in range(n+1):
            closure[i][j]=min(closure[i][j],closure[i][k]+closure[k][j])
full=(1<<n)-1
weight=[0]*(full+1)
for mask in range(1,full+1):
    bit=mask&-mask;weight[mask]=weight[mask^bit]+q[bit.bit_length()]
def tour(cost,initial=None):
    @lru_cache(None)
    def suffix(current,remaining):
        if not remaining:return cost[current][0],0
        best=(10**12,0)
        bits=remaining
        while bits:
            bit=bits&-bits;bits-=bit;j=bit.bit_length();r=remaining^bit
            if initial is not None and not (0<=initial+weight[full^r]<=Q):continue
            best=min(best,(cost[current][j]+suffix(j,r)[0],j))
        return best
    val=suffix(0,full)[0];nodes=[];rem=full;cur=0
    if val<10**12:
        while rem:
            cur=suffix(cur,rem)[1];nodes.append(cur);rem^=1<<(cur-1)
    suffix.cache_clear()
    return val,nodes
bound=tour(closure)[0]
best=(10**12,[],0)
for initial in range(max(0,-sum(q)),min(Q,Q-sum(q))+1):
    score,path=tour(c,initial); best=min(best,(score,path,initial))
    if score==bound:break
value,path,initial=best
assert len(path)==n
end=a['end']; route=[0]+path+[end,0];loads=[0]*(end+1);loads[0]=initial;amount=initial
for j in path:amount+=q[j];loads[j]=amount
loads[end]=amount
result=dict(problem_id='P0051',instance_id='I014',objective=value,lower_bound=bound,optimal=value==bound,
    fleet_routes=[route]+[[] for _ in range(a['fleet']-1)],y=[q]+[[0]*len(q) for _ in range(a['fleet']-1)],
    z=[loads]+[[0]*len(q) for _ in range(a['fleet']-1)],
    x_encoding='x[i,j,k] is 1 exactly for successive ordered pairs in fleet_routes[k], otherwise 0.')
(root/'solution.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
print(value,bound,route,initial,amount)
