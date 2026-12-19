"""Reconstruct every physical shipment choice and successor without using the old solver."""
from collections import Counter,defaultdict,deque
from fractions import Fraction as F
from functools import lru_cache
from heapq import heappush,heappop
from itertools import product


def sparse(c):
    return tuple((*k,v) for k,v in sorted(c.items()) if v)


def network(p):
    graph=defaultdict(list);flat=defaultdict(dict);cap={}
    n,T=p["n"],p["T"]
    for i in range(n):
        for day in range(T):
            graph[day,i].append(i)
    for day,i,j,q,length in p["moves"]:
        length=F(length)
        if (day,i,j) in cap or i==j or not 0<q:raise ValueError("Invalid movement")
        graph[day,i].append(j);cap[day,i,j]=q
        if j in flat[i] and flat[i][j]!=length:raise ValueError("Inconsistent flat lengths")
        flat[i][j]=length
    dt={};dl={}
    for start in range(n):
        heap=[(0,start)];settled={}
        while heap:
            cost,a=heappop(heap)
            if a in settled:continue
            settled[a]=cost
            for b,w in flat[a].items():heappush(heap,(cost+w,b))
        if len(settled)!=n:raise ValueError("Disconnected length network")
        dl.update({(start,j):v for j,v in settled.items()})
        for day in range(T):
            pending=deque([(day,start,0)]);seen=set();shortest={}
            while pending:
                at,i,time=pending.popleft()
                if (at,i) in seen:continue
                seen.add((at,i));shortest.setdefault(i,time)
                for j in graph[at,i]:pending.append(((at+1)%T,j,time+1))
            if len(shortest)!=n:raise ValueError("Disconnected timetable")
            dt.update({(day,start,j):v for j,v in shortest.items()})
    return cap,dl,dt


def compile_physical(data):
    n,T=data["n"],data["T"];cap,dl,dt=network(data)
    beta,late_fee,out=(F(data[k]) for k in ("beta","c_late","c_out"))
    options={(i,d):(a,b) for i,d,a,b in data["options"]}
    release={};laws=[]
    for day,worlds in enumerate(data["demand"]):
        daily=[]
        for mass,rows in worlds:
            cargo={tuple(row[:3]):row[3] for row in rows}
            if len(cargo)!=len(rows):raise ValueError("Repeated shipment coordinate")
            for i,d,l in cargo:
                if release.setdefault((d,l),day)!=day:raise ValueError("Ambiguous release for promised date")
            daily.append((F(mass),cargo))
        if sum(p for p,_ in daily)!=1 or any(p<=0 for p,_ in daily):raise ValueError("Invalid joint probability")
        laws.append(daily)
    initial=tuple((0,sparse(c)) for mass,c in laws[0])
    todo=deque(initial);seen=set(initial);catalog=[{()} for _ in range(T)]
    graph={};stats=Counter()
    while todo:
        state=todo.popleft();day,inv=state;tomorrow=(day+1)%T
        pallet=[(i,d,l) for i,d,l,q in inv for _ in range(q)]
        choices=[(i,*[j for j in options[i,d] if (day,i,j) in cap]) for i,d,l in pallet]
        row={}
        for route in product(*choices):
            loaded=Counter();flow=Counter()
            for (i,d,l),j in zip(pallet,route):
                if i!=j:loaded[i,j]+=1;flow[i,j,d,l]+=1
            if any(loaded[i,j]>cap[day,i,j] for i,j in loaded):
                stats["capacity_rejected_assignments"]+=1;continue
            movement=sparse(flow)
            if movement in row:continue
            reward=0;carry=Counter()
            for (i,d,l),j in zip(pallet,route):
                e=release[d,l];age=(day-e)%T;due=(l-e)%T
                if j==d:
                    late=max(0,age-due);reward+=beta-late_fee*late
                    stats["delivered"]+=1
                    if late:stats["late_delivery"]+=1
                elif age+dt[tomorrow,j,d]-due>=data["p"]:
                    reward-=out*dl[j,d];stats["outsourced"]+=1
                else:
                    if age+1>=T:raise ValueError("Possible carry into next release")
                    carry[j,d,l]+=1
                    if i!=j:stats["transfer"]+=1
            distribution=defaultdict(F)
            for mass,new in laws[tomorrow]:
                target=(tomorrow,sparse(carry+Counter(new)))
                distribution[target]+=mass
                if target not in seen:
                    if len(seen)>=500:raise ValueError("Fixed case exceeds enumerated-state cap")
                    seen.add(target);todo.append(target)
            catalog[day].add(movement)
            row[movement]=(F(reward),dict(distribution))
        if not row:raise ValueError("Missing feasible action")
        graph[state]=row
    return [sorted(c) for c in catalog],graph,dict(stats)
