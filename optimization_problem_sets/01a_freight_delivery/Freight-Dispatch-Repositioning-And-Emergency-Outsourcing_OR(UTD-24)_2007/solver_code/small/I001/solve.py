"""P0449 small I001. Exact integer flow solver. Standard library only."""
from fractions import Fraction
from pathlib import Path
import json,sys

M=10**6
def scale(c):
    n=Fraction(str(c))*M
    if n.denominator!=1:raise ValueError('Precision exceeds 6 places')
    return n.numerator

def epoch(data,t):
    period=data['policy']
    slopes=period['terminal_slopes'] if t+1==data['horizon'] else period['continuation_slopes'][t]
    R=data['fleet_size']
    costs=data['dispatch_costs'][t]
    demand=data['load_realizations'][t]
    n=len(data['locations'])
    modes=data['load_type_count']+1
    assert all(len(s)==R and sorted(s)==s for s in slopes)
    prices=[[[scale(c) for c in row] for row in plane] for plane in costs]
    limits=[[[R if q=='+infinity' else q for q in row] for row in plane] for plane in demand]
    assert all(limits[i][j][0]==R and len(limits[i][j])==modes for i in range(n) for j in range(n))
    return t,prices,limits,[[scale(s)for s in row]for row in slopes]

def route(arc,nnode,initial):
    # One additional unit of supply at a time. Reversals reroute earlier units.
    values=[0]*len(arc)
    for i,r in enumerate(initial):
        for _ in range(r):
            price=[None]*nnode
            price[i]=0
            predecessor=[None]*nnode
            for step in range(nnode):
                improved=False
                for e,(u,v,cost,cap) in enumerate(arc):
                    if cap>values[e] and price[u] is not None:
                        cand=price[u]+cost
                        if price[v] is None or price[v]>cand:
                            price[v]=cand
                            predecessor[v]=(e,1,u)
                            improved=True
                    if values[e] and price[v] is not None:
                        cand=price[v]-cost
                        if price[u] is None or price[u]>cand:
                            price[u]=cand
                            predecessor[u]=(e,-1,v)
                            improved=True
                if not improved:break
            else:raise ValueError('Negative cycle')
            v=nnode-1
            seen=set()
            while v!=i:
                assert v not in seen
                seen.add(v)
                e,sign,v=predecessor[v]
                values[e]+=sign
    return values

def optimize(initial,block,include_slopes):
    R=sum(initial)
    n=len(initial)
    sink=len(block)*2*n
    arcs=[]
    moves={}
    for h,(t,c,limits,slopes) in enumerate(block):
        base=h*2*n
        for i in range(n):
            for j in range(n):
                for l,cost in enumerate(c[i][j]):
                    moves[h,i,j,l]=len(arcs)
                    arcs.append((base+i,base+n+j,cost,limits[i][j][l]))
        for j in range(n):
            for s in slopes[j]:
                arcs.append((base+n+j,min(base+2*n+j,sink),s if include_slopes else 0,1))
    x=route(arcs,sink+1,initial)
    out=[]
    for h,(t,c,limits,slopes) in enumerate(block):
        movement=[[[x[moves[h,i,j,l]] for l in range(len(c[i][j]))] for j in range(n)] for i in range(n)]
        state=[sum(sum(movement[i][j]) for i in range(n)) for j in range(n)]
        y=sum(sum(s[:w]) for s,w in zip(slopes,state))
        p=sum(c[i][j][l]*val for i,z in enumerate(movement) for j,r in enumerate(z) for l,val in enumerate(r))
        out.append(dict(period=t+1,x=movement,r_next=state,z=[[int(q<v) for q in range(R)] for v in state],
                        dispatch_cost=p/M,continuation_cost=y/M,stage_objective=(p+y)/M))
    return out

def solve(data):
    tmax=data['horizon']
    initial=data['initial_state']
    stages=[]
    state=initial
    for t in range(tmax):
        action=optimize(state,[epoch(data,t)],True)[0]
        stages.append(action)
        state=action['r_next']
    total=sum(scale(str(s['dispatch_cost'])) for s in stages)
    return dict(instance_id=data['metadata']['instance_id'],objective_value=total/M,variables=dict(
                locations=data['locations'],initial_state=initial,stages=stages))

if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_bytes(),parse_float=Fraction)
    answer=solve(data)
    Path(sys.argv[2]).write_text(json.dumps(answer,separators=(',',':')),encoding='utf8')
