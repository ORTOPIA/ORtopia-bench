"""Exhaustively relax inter-stop synchronization to an additive lower bound.
Enumerate remaining customers, consecutive truck edges, and one or two air parcels per edge.
Every real stop serializes all driver tasks and every paired edge satisfies RT<=E.
"""
import json,itertools,math
from functools import lru_cache
from pathlib import Path
p=Path(__file__).resolve().parent;d=json.loads((p/'instance.json').read_bytes())['model_data']
C=frozenset(d['C']);CU=frozenset(d['C_U']);end=d['end'];full=(1<<len(C))-1
def at(f,*ix):return d[f][','.join(map(str,ix))]
def bits(m):return [i for i in sorted(C) if m&(1<<(i-1))]
def remove(m,c):return m & ~(1<<(c-1)) if c in C else m
@lru_cache(None)
def options(i,remain,flex,stage):
    if stage==d['S'][-1]:return []
    moves=[]
    for k in ([end] if i==end else [*bits(remain),*([end-1] if not flex else []),end]):
        rest=remove(remain,k);eligible=[]
        for j in set(bits(rest))&CU:
            if any(max(at('RT',i,k),at('RU',i,j,k,u)+at('VU',j))<=at('E',i,j,k,u) for u in d['U']):eligible.append(j)
        for m in range(len(d['U'])+1):
            for J in itertools.combinations(sorted(eligible),m):
                mask=rest
                for j in J:mask=remove(mask,j)
                if k==end and set(bits(mask))-CU:continue
                work=at('RT',i,k)+m*(at('H',i)+at('G',k))+(at('VT',k) if k in C else 0)
                moves.append((k,mask,flex or k==end-1,stage+1,J,work))
    return moves
@lru_cache(None)
def lb(i,mask,f,s):
    if s==d['S'][-1]:return 0 if mask==0 and i==end else math.inf
    return min((w+lb(k,x,h,t) for k,x,h,t,J,w in options(i,mask,f,s)),default=math.inf)
if __name__=='__main__':
    lo=lb(0,full,False,0);hi=json.loads((p/'solution.json').read_bytes())['objective_seconds']
    records=0;unique=set()
    def walk(i,m,f,s,w,path):
        global records
        if s==d['S'][-1]:
            if m==0 and i==end:
                records+=1;unique.add(tuple(path))
            return
        for k,x,h,t,J,v in options(i,m,f,s):
            if w+v+lb(k,x,h,t)>=hi:continue
            walk(k,x,h,t,w+v,([*path,(i,k,J)] if (i,k,J)!=(end,end,()) else path))
    walk(0,full,False,0,0,[])
    out=dict(bound_seconds=lo,policy_incumbent_seconds=hi,states=lb.cache_info().currsize,strict_improvement_plans=records,distinct_plans_mod_terminal_idle= len(unique))
    print(out);(p/'bound.json').write_text(json.dumps(out,indent=2)+'\n')
