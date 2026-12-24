import sys, os, time, json, hashlib
from pathlib import Path
start = time.monotonic()
budget = int(os.environ['ORTOPIA_SECONDS_LEFT'])
deadline = start + min(1600, max(3, budget-55))
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
import scipy.sparse as sparse
from scipy.optimize import linprog
import gurobipy as gp

raw = Path(sys.argv[1]).read_bytes()
data = json.loads(raw)
dist,road = data['d_m'],data['road']
early,late,service,grams = ([0]+data[key] for key in ('early','late','service','grams'))
count = len(grams)-1
length,limit,capacity,rate,fleet,docks = (data[key] for key in ('L','T','Q','grams_per_slot','K','C'))
periods = limit//length
assert periods*length == limit

node_ids=np.arange(1,count+1,dtype=np.int32)
travel=np.array(road,dtype=np.int32)+np.array(service,dtype=np.int32)[:,None]
distance=np.array(dist,dtype=np.int32)
opens,closes,loads=[np.array(values,dtype=np.int32) for values in (early,late,grams)]

def search(dual,keep,depth,fast,cut,penalty=.12,blocked=(),triples=()):
    if triples:
        membership=np.zeros((count+1,len(triples)),np.int8)
        for index,group in enumerate(triples):membership[np.array(group)+1,index]=1
        rates=membership.T*(-dual[len(rhs):,None])
        hits=membership[1:]
    width=min(500,max(20,keep))
    prices=np.r_[0.,dual[:count]]
    if blocked:prices[list(blocked)]=-1e7
    fleet_cost=np.r_[0.,-dual[count:count+periods].cumsum()]
    dock_cost=np.r_[0.,-dual[count+periods:count+2*periods].cumsum()]
    paths=node_ids[:,None]
    times=np.maximum(opens[1:],travel[0,1:]);durations=travel[0,1:]
    latest=closes[1:]-durations;weights=loads[1:];costs=distance[0,1:]
    reduced=costs-prices[1:]
    results=[]
    for level in range(1,depth+1):
        last=paths[:,-1]
        tails=travel[last,0]
        sizes=(weights+rate-1)//rate
        first=(times+tails+length-1)//length
        total=costs+distance[last,0]
        score=reduced+distance[last,0]
        candidates=np.flatnonzero((first+sizes<=periods)&(score<=cut))
        if len(candidates):
            starts=first[candidates];span=durations[candidates]+tails[candidates];duration=sizes[candidates]
            chosen=starts.copy();ends=starts+duration
            departures=np.minimum(latest[candidates],starts*length-span)//length
            values=score[candidates]+fleet_cost[ends]-fleet_cost[departures]+dock_cost[ends]-dock_cost[starts]
            if fleet_cost[-1]+dock_cost[-1]>1e-6:
                for delay in range(1,21):
                    slot=starts+delay;end=slot+duration
                    dep=np.minimum(latest[candidates],slot*length-span)//length
                    safe=np.minimum(end,periods)
                    other=score[candidates]+fleet_cost[safe]-fleet_cost[dep]+dock_cost[safe]-dock_cost[np.minimum(slot,periods)]
                    improve=(other<values-1e-7)&(end<=periods)
                    chosen[improve]=slot[improve];departures[improve]=dep[improve];values[improve]=other[improve]
            order=np.lexsort((values,last[candidates]))
            labels=last[candidates[order]];ranks=np.arange(len(order))
            positions=ranks-np.maximum.accumulate(np.where(np.r_[True,labels[1:]!=labels[:-1]],ranks,0))
            for pos in order[(positions<keep)&(values[order]<=cut)]:
                index=candidates[pos]
                results.append((values[pos],(int(total[index]),int(departures[pos]),int(chosen[pos]),int(duration[pos]),tuple(paths[index].tolist()))))
        if level==depth or time.monotonic()>deadline-2:break
        arrival=times[:,None]+travel[last,1:]
        feasible=(arrival<=closes[1:])&(weights[:,None]+loads[1:]<=capacity)
        if blocked:feasible[:,np.array(list(blocked))-1]=False
        if fast:feasible &= (arrival+4200>=opens[1:])
        feasible[np.arange(len(last))[:,None],paths-1]=False
        parent,dest=np.nonzero(feasible);dest+=1
        if not len(parent):break
        arrival=np.maximum(arrival[parent,dest-1],opens[dest])
        duration=durations[parent]+travel[last[parent],dest]
        latest_new=np.minimum(latest[parent],closes[dest]-duration)
        cost=costs[parent]+distance[last[parent],dest]
        red=reduced[parent]+distance[last[parent],dest]-prices[dest]
        if triples:
            extra_cost=(hits==1)@rates
            red+=extra_cost[parent,dest]
        weight=weights[parent]+loads[dest]
        end=np.minimum(periods,(arrival+travel[dest,0]+length-1)//length+(weight+rate-1)//rate)
        merit=red+fleet_cost[end]-fleet_cost[latest_new//length]+penalty*weight+.3*(arrival-opens[dest])
        order=np.lexsort((merit,dest));labels=dest[order];ranks=np.arange(len(order))
        positions=ranks-np.maximum.accumulate(np.where(np.r_[True,labels[1:]!=labels[:-1]],ranks,0))
        chosen=order[positions<width]
        paths=np.column_stack((paths[parent[chosen]],dest[chosen]))
        if triples:hits=hits[parent[chosen]]+membership[dest[chosen]]
        times,durations,latest,weights,costs,reduced=[arr[chosen] for arr in (arrival,duration,latest_new,weight,cost,red)]
    used=[0]*(count+1)
    for value,route in sorted(results):
        last=route[-1][-1]
        if used[last]<keep:
            yield route
            used[last]+=1

def timings(route,extra):
    cost,_,_,size,path=route
    previous=duration=clock=0
    last=limit
    for node in path+(0,):
        step=service[previous]+road[previous][node]
        duration+=step
        clock=max(clock+step,early[node])
        if node:last=min(last,late[node]-duration)
        previous=node
    first=(clock+length-1)//length
    for slot in range(first,min(periods-size,first+extra)+1):
        yield cost,min(last,slot*length-duration)//length,slot,size,path

def rows(route):
    cost,dep,slot,size,path=route
    return [node-1 for node in path]+list(range(count+dep,count+slot+size))+list(range(count+periods+slot,count+periods+slot+size))

rhs=np.repeat([1.,float(fleet),float(docks)],[count,periods,periods])
lower=rhs.copy();lower[count:]=-np.inf
def matrix(routes):
    indices=[];pointers=[0]
    for route in routes:
        indices.extend(rows(route));pointers.append(len(indices))
    return sparse.csc_matrix((np.ones(len(indices)),indices,pointers),shape=(len(rhs),len(routes)))

best_cost=float('inf');incumbent=[]
def export(selected):
    global best_cost,incumbent
    vehicles=[0]*fleet;occupancy=[0]*periods;covered=[];trips=[];objective=0
    for cost,dep,slot,size,path in sorted(selected,key=lambda route:route[1]):
        vehicle=int(np.argmin(vehicles));assert vehicles[vehicle]<=dep
        vehicles[vehicle]=slot+size
        for pos in range(slot,slot+size):occupancy[pos]+=1
        clock=dep*length;previous=0;starts=[];distance=0
        for node in path+(0,):
            clock=max(early[node],clock+service[previous]+road[previous][node]);distance+=dist[previous][node]
            if node:
                assert clock<=late[node];starts.append(clock)
            previous=node
        assert clock<=slot*length and distance==cost and slot+size<=periods
        assert sum(grams[node] for node in path)<=min(capacity,size*rate)
        trips.append(dict(vehicle=vehicle+1,depart=dep*length,stops=path,service_starts=starts,back=clock,slots=[slot+1,slot+size]))
        covered.extend(path);objective+=distance
    assert sorted(covered)==list(range(1,count+1)) and max(occupancy)<=docks
    if objective>=best_cost:return
    best_cost=objective;incumbent=selected
    result=dict(problem_id=data['topic'],schema_version='benchmark.template.v1',instance_sha256=hashlib.sha256(raw).hexdigest(),objective=objective,decisions=dict(trips=trips,units='seconds, grams, meters',indexing='Customers and vehicles 1-based; depot 0; unloading slots 1-based inclusive'))
    Path(sys.argv[2]).write_text(json.dumps(result,indent=2))
    print('incumbent',objective,len(selected),round(time.monotonic()-start,2),flush=True)

def integer(routes,seconds):
    routes=list(dict.fromkeys(incumbent+routes))
    seconds=min(seconds,deadline-time.monotonic())
    if seconds<0.2:return
    mat=matrix(routes);costs=np.array([route[0] for route in routes],float)
    if len(routes)<=1990:
        model=gp.Model();model.Params.OutputFlag=0;model.Params.Threads=2;model.Params.TimeLimit=seconds;model.Params.MIPGap=0
        choice=model.addMVar(len(routes),vtype='B',obj=costs)
        model.addMConstr(mat,choice,np.array(['=']*count+['<']*(2*periods)),rhs)
        if incumbent:choice.Start=np.arange(len(routes))<len(incumbent)
        model.optimize()
        if model.SolCount:export([routes[index] for index in np.where(choice.X>.5)[0]])
        print('MIP',len(routes),model.ObjBound,flush=True);model.dispose()

def relaxation(routes,triples=None,passes=0):
    mat=matrix(routes)
    costs=np.array([route[0] for route in routes],float)
    inequalities=mat[count:]
    if triples is None:triples=[]
    appended=0
    if passes or triples:coverage=mat[:count].toarray().astype(np.int8)
    for iteration in range(passes+1):
        if len(triples)>appended:
            first,second,third=np.array(triples[appended:]).T
            cuts=coverage[first]+coverage[second]+coverage[third]>=2
            inequalities=sparse.vstack([inequalities,sparse.csr_matrix(cuts)],format='csc')
            appended=len(triples)
        res=linprog(costs,inequalities,np.r_[rhs[count:],np.ones(appended)],mat[:count],rhs[:count],method='highs-ds')
        assert res.success,res.message
        if iteration==passes or time.monotonic()>deadline-10:break
        active=res.x>1e-7
        support=coverage[:,active].astype(float)
        pairs=(support*res.x[active])@support.T
        violations=[]
        for first in range(count-2):
            if pairs[first].max()<1e-8:continue
            joint=(support*(support[first]*res.x[active]))@support.T
            error=pairs+pairs[first,:,None]+pairs[first,None,:]-2*joint-1
            second,third=np.where(np.triu(error[first+1:,first+1:],1)>1e-5)
            for left,right in zip(second+first+1,third+first+1):
                violations.append((error[left,right],(first,left,right)))
        if not violations:break
        triples.extend(group for _,group in sorted(violations,reverse=True)[:28])
    dual=np.r_[res.eqlin.marginals,res.ineqlin.marginals]
    return res.fun,dual,res.lower.marginals,res.x

def seeds():
    for first in range(1,count+1):
        cost=clock=weight=previous=0
        for node in range(first,count+1):
            clock=max(early[node],clock+service[previous]+road[previous][node]);weight+=grams[node]
            if clock>late[node] or weight>capacity:break
            cost+=dist[previous][node];previous=node
            yield from timings((cost+dist[node][0],0,0,(weight+rate-1)//rate,tuple(range(first,node+1))),16)

pool=list(seeds())
value,dual,rc,solution=relaxation(pool)
integer([pool[index] for index in np.argsort(rc-solution)[:1900]],4)
for iteration in range(100):
    fast=iteration<8
    additions=list(search(dual,9,7 if fast else count,fast,-.0001))
    print(iteration,round(value,3),len(pool),len(additions),round(time.monotonic()-start,2),flush=True)
    if not additions and not fast:break
    pool=list(dict.fromkeys([pool[index] for index in np.argsort(rc-solution)[:4500]]+additions))
    value,dual,rc,solution=relaxation(pool)
    if time.monotonic()>deadline-10:break
integer([pool[index] for index in np.argsort(rc-solution)[:1900]],12)
random=np.random.default_rng(9421)
archive=set(pool)
for iteration in range(10):
    if time.monotonic()>deadline-5:break
    keep=[45,100,150,180,240,140,160,200,200,250][iteration]
    perturb=dual.copy()
    if iteration>=5:perturb[:count]+=random.normal(0,550,count)
    penalty=[.12,.9,1.7,.25,.7,1.1,.5,1.9,.4,1.2][iteration]
    generated=list(search(perturb,keep,count,False,14000,penalty))
    archive.update(generated)
    pool=sorted(archive)
    value,dual,rc,solution=relaxation(pool)
    ranked=np.argsort(rc-100*solution)
    print('pool',iteration,len(pool),value,round(time.monotonic()-start,2),flush=True)
    unique={}
    for index in ranked:
        route=pool[index]
        key=tuple(sorted(route[-1]))
        if key not in unique:unique[key]=index
    shortlist=list(unique.values())
    archive={pool[index] for index in shortlist[:12000]}
    archive.update(pool[index] for index in ranked[:600])
    for index in shortlist[:500]:archive.update(timings(pool[index],4))
    if iteration in [1,3,5,7,9]:
        if iteration>=3:
            strength,_,rc,solution=relaxation(pool,[],5)
            print('strengthened',strength,flush=True)
            ranked=np.argsort(rc-100*solution)
            shortlist=list(dict.fromkeys(tuple(sorted(pool[index][-1])) for index in ranked))
            shortlist=[unique[key] for key in shortlist]
        choices=[pool[index] for index in shortlist[:1450]]
        choices.extend(pool[index] for index in ranked if solution[index]>1e-6)
        for route in choices[:120]:choices.extend(timings(route,3))
        selected=list(dict.fromkeys(choices))[:1950]
        integer(selected,25 if iteration<5 else 55)
    if iteration>=5:
        for repeat in range(1):
            if time.monotonic()>deadline-5:break
            scaled=rc+random.exponential(2200,len(pool))
            scaled[solution>1e-6]=-1
            options=[pool[index] for index in np.argsort(scaled)[:1450]]
            for route in options[:110]:options.extend(timings(route,3))
            integer(list(dict.fromkeys(options))[:1950],15)
def modifications(path):
    for remove in range(-1,len(path)):
        base=path if remove<0 else path[:remove]+path[remove+1:]
        mass=sum(grams[node] for node in base)
        if base:yield base,mass
        for node in range(1,count+1):
            if node in base or mass+grams[node]>capacity:continue
            for pos in range(len(base)+1):
                if pos and early[base[pos-1]]>late[node]:continue
                if pos<len(base) and early[node]>late[base[pos]]:continue
                yield base[:pos]+(node,)+base[pos:],mass+grams[node]

def changed_routes(path):
    for sequence,mass in modifications(path):
        clock=previous=cost=0
        for node in sequence:
            clock=max(early[node],clock+service[previous]+road[previous][node])
            if clock>late[node]:break
            cost+=dist[previous][node];previous=node
        else:
            size=(mass+rate-1)//rate
            yield from timings((cost+dist[previous][0],0,0,size,sequence),1)

def refine(round_id):
    global archive
    active=sorted(incumbent,key=lambda route:route[1]+route[2])
    fixed_count=[5,7,3,6,0,4][round_id%6]
    if round_id%3==0:
        left=int(random.integers(fixed_count+1))
        fixed=active[:left]+active[len(active)-fixed_count+left:]
    else:
        fixed=[active[index] for index in random.choice(len(active),fixed_count,replace=False)]
    blocked={node for route in fixed for node in route[-1]}
    local={route for route in archive if blocked.isdisjoint(route[-1])}
    local.update(active)
    for route in active:
        local.update(timings(route,7))
    triples=[]
    for step in range(5):
        if time.monotonic()>deadline-8:return
        routes=sorted(local)
        bound,prices,reduced,fractions=relaxation(routes,triples,2 if step in (0,4) else 1)
        if step==4:break
        if step==3:
            prices[:count]+=random.normal(0,720,count)
        generated=set(search(prices,[12,18,26,45][step],count,False,5000 if step>=2 else -.001,random.uniform(.05,1.7),blocked,triples))
        local.update(generated)
        archive.update(generated)
    print('neighborhood',round_id,len(local),round(bound,2),flush=True)
    if bound>=best_cost-.1:return
    ranks=reduced+random.exponential([0,300,900,1500][round_id%4],len(routes))
    ranks[fractions>1e-7]=-1000-fractions[fractions>1e-7]
    chosen=[];seen=set()
    for index in np.argsort(ranks):
        route=routes[index];key=tuple(sorted(route[-1]))
        if key not in seen or fractions[index]>1e-7:
            chosen.append(route);seen.add(key)
        if len(chosen)>=1410:break
    options=list(active)+chosen
    for route in active+chosen[:145]:options.extend(timings(route,4))
    integer(list(dict.fromkeys(options))[:1970],22 if fixed_count else 48)

expanded=set()
for round_id in range(55):
    if not incumbent or time.monotonic()>deadline-12:break
    for route in incumbent:
        if route[-1] not in expanded:
            archive.update(changed_routes(route[-1]))
            expanded.add(route[-1])
    if len(archive)>31500:
        routes=sorted(archive.union(incumbent))
        _,_,reduced,fractions=relaxation(routes)
        archive={routes[index] for index in np.argsort(reduced-100*fractions)[:18500]}
    refine(round_id)
print('final',best_cost,flush=True)
