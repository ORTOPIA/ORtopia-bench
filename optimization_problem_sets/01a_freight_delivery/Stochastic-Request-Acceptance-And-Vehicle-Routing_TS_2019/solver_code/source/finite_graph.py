"""Construct feasible nonanticipating actions and their rational transition rows."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import lcm

from input_adapter import to_backend


def graph(primary):
    data=to_backend(primary)
    T,dt,d=data["T"],data["wait"],data["d"]
    initial=(0,0,0,tuple(data["early"]),())

    @lru_cache(None)
    def observe(t,u):
        rows=[alts for at,alts in data["events"] if t<at<=u]
        law=defaultdict(Fraction)
        for events in product(*rows):
            observed=[];mass=Fraction(1)
            for p,batch in events:
                observed.extend(batch);mass*=Fraction(p)
            law[tuple(sorted(observed))]+=mass
        if any(p<=0 for p in law.values()) or sum(law.values())!=1:
            raise ValueError("Invalid transition law")
        return tuple(sorted(law.items()))

    @lru_cache(None)
    def admissible(state):
        k,i,t,B,N=state
        accepted=[]
        for size in range(len(N)+1):
            for take in combinations(N,size):
                due=set(B)|set(take)
                for dest in sorted(due|{i,0}):
                    if dest==0 and due-{i}:
                        continue
                    waiting=dest==i
                    u=t+(dt if waiting else d[i][dest])
                    if not t<u<=T:
                        continue
                    left=tuple(sorted(due if waiting else due-{i}))
                    if dest==0 and (not waiting or u==T):
                        if not left:
                            accepted.append(((take,dest),()))
                        continue
                    children=tuple(((k+1,dest,u,left,obs),p) for obs,p in observe(t,u))
                    # Positive-mass branches must each admit a finite return to the empty depot.
                    # Only feasibility is computed here. No action values enter the native model.
                    if all(admissible(child) for child,p in children):
                        accepted.append(((take,dest),children))
        return tuple(accepted)

    frontier=[initial]
    ids={initial:0}
    edges=[]
    for s in frontier:
        row=[]
        for action,children in admissible(s):
            targets=[]
            for child,p in children:
                if child not in ids:
                    ids[child]=len(frontier)
                    frontier.append(child)
                targets.append((ids[child],p))
            row.append((action,tuple(targets)))
        if not row:raise ValueError("No feasible terminal continuation for reachable state")
        edges.append(row)
    return frontier,edges


def integer_row(parent,action,children):
    multiple=lcm(*(p.denominator for child,p in children)) if children else 1
    coefs={parent:multiple}
    for child,p in children:
        coefs[child]=coefs.get(child,0)-int(p*multiple)
    rhs=multiple*len(action[0])
    if any(abs(n)>2**53 for n in (*coefs.values(),rhs)):
        raise ValueError("Cannot encode this row exactly in binary64")
    return coefs,rhs
