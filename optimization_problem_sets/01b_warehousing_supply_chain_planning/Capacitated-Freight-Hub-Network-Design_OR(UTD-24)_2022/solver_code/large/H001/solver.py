import os,sys,time,io,base64,json
from pathlib import Path
start=time.monotonic()
budget=int(os.environ['ORTOPIA_SECONDS_LEFT'])
deadline=start+max(1,budget-min(50,budget*.12))
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import numpy as np

path=Path(sys.argv[1])
data=np.load(path.parent/json.loads(path.read_text())['data_file'],allow_pickle=False)
dest,vol,quote,opening,cap,unit,fixed,limit=(data[key] for key in
    ('dest','volume','quote','opening','hub_capacity','unit','fixed','transport_capacity'))
count,hubs=quote.shape
nodes=np.arange(count)
out=vol.sum(1)
incoming=np.argsort(dest,axis=0)
cheap,fast=unit.transpose(2,0,1)
threshold=limit[:,:,0]
cross=~np.eye(hubs,dtype=bool)
rng=np.random.default_rng(153)
best=np.inf

def traffic(labels):
    codes=labels[:,None]*hubs+labels[dest]
    return np.bincount(codes.ravel(),vol.ravel(),minlength=hubs*hubs).reshape(hubs,hubs)

def export(labels):
    global best,incumbent
    matrix=traffic(labels)
    opened=matrix.sum(1)>0
    if (matrix.sum(1)>cap).any() or (matrix[cross]>limit.sum(2)[cross]).any():
        return np.inf
    assert np.all(labels[:hubs][opened]==np.flatnonzero(opened))
    needed=cross & opened[:,None] & opened[None,:]
    low=np.minimum(matrix,threshold)
    costs=np.stack((np.where(matrix<=threshold,fixed[:,:,0]+matrix*cheap,np.inf),
                    np.where(matrix<=limit[:,:,1],fixed[:,:,1]+matrix*fast,np.inf),
                    fixed.sum(2)+low*cheap+(matrix-low)*fast),axis=2)
    choice=costs.argmin(2)
    active=np.stack((needed & (choice!=1),needed & (choice!=0)),axis=2)
    base=opening[opened].sum()+quote[nodes,labels].sum()
    value=base+costs.min(2)[needed].sum()
    if value>=best: return value
    flow=np.zeros((count,2*hubs*hubs-hubs))
    column=0
    desthub=labels[dest]
    check=base+(active*fixed).sum()
    for send in range(hubs):
        ids=np.flatnonzero(labels==send)
        for receive in range(hubs):
            demand=(vol[ids]*(desthub[ids]==receive)).sum(1)
            if send==receive:
                flow[ids,column]=demand
                column+=1
                continue
            used=np.minimum(demand,np.maximum(0,threshold[send,receive]*active[send,receive,0]-(demand.cumsum()-demand)))
            flow[ids,column]=used
            flow[ids,column+1]=demand-used
            amounts=flow[ids,column:column+2].sum(0)
            assert np.all(amounts<=limit[send,receive]*active[send,receive]+1e-7)
            check+=amounts@unit[send,receive]
            column+=2
    assert abs(check-value)<1e-5 and np.allclose(flow.sum(1),out)
    lanes=np.array([(send,receive) for send in range(hubs) for receive in range(hubs)
                    for service in range(1+(send!=receive))])
    assert np.all(flow>=0) and np.all(active.any(2)==needed)
    for hub in range(hubs):
        assert np.allclose(flow[:,lanes[:,0]==hub].sum(1),out*(labels==hub),rtol=0,atol=1e-7)
        demand=(vol*(desthub==hub)).sum(1)
        assert np.allclose(flow[:,lanes[:,1]==hub].sum(1),demand,rtol=0,atol=1e-7)
    buf=io.BytesIO()
    np.savez_compressed(buf,assignment=labels.astype(np.int16),service=active[cross].ravel(),flow=flow)
    output=sys.argv[2]
    with open(output+'.tmp','w') as handle:
        json.dump({'npz_base64':base64.b64encode(buf.getvalue()).decode(),'objective':check},handle)
    os.replace(output+'.tmp',output)
    best=value
    incumbent=labels.copy()
    print('best',round(time.monotonic()-start,1),round(best,3),matrix.sum(1).astype(int),int(matrix[cross].sum()),flush=True)
    return value

from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow,breadth_first_order
from itertools import permutations

cycle=np.zeros(count,dtype=int)
for index in range(1,count): cycle[index]=dest[cycle[index-1],0]
rank=cycle.argsort()
frequencies=np.arange(1,count//2+1)
shifts=(frequencies[:,None]*rank[dest[0]]+count//2)%count-count//2
frequency=frequencies[abs(shifts).sum(1).argmin()]
coordinate=rank*frequency%count
order=coordinate.argsort()
shift=coordinate[dest[0]]
assert np.all((coordinate[dest]-coordinate[:,None])%count==shift)
expected=shift@vol.mean(0)

def estimate(seq):
    remaining=out.sum()
    value=opening[list(seq)].sum()+fixed[list(seq)][:,list(seq),1].sum()
    for hub in sorted(seq,key=lambda hub:quote[:,hub].mean()):
        amount=min(remaining,int(cap[hub]))
        value+=amount/out.mean()*quote[:,hub].mean()
        remaining-=amount
    for left,right in zip(seq,seq[1:]+seq[:1]):
        value+=expected*cheap[left,right]+fixed[left,right,0]-fixed[left,right,1]
    return value

sequence=min((seq for seq in permutations(range(hubs),5) if seq[0]==min(seq)),key=estimate)
print('cycle',sequence,'shifts',shift,flush=True)
anchors=np.array(sequence)
rates=fast.copy()
rates[anchors,np.roll(anchors,-1)]=cheap[anchors,np.roll(anchors,-1)]
unary=quote.copy()
volume=vol.copy()
loads=out.copy()
loads[anchors]=0
capacity=cap.astype(int)-out[:hubs]
for hub in anchors:
    for edge in range(3):
        target=dest[hub,edge]
        unary[target]+=vol[hub,edge]*rates[hub]
        source=incoming[hub,edge]
        unary[source]+=vol[source,edge]*rates[:,hub]
        volume[hub,edge]=volume[source,edge]=0
unary[anchors]=0
prefix=np.r_[0,loads[order].cumsum()]
total=prefix[-1]
slack=capacity[anchors].sum()-total
target_size=capacity[anchors].copy()
target_size[-1]-=slack
temp_labels=anchors[np.searchsorted(target_size.cumsum(),prefix[coordinate],side='right').clip(max=4)]
temp_labels[anchors]=anchors
for hub in anchors[:-1]:
    excess=out[temp_labels==hub].sum()-cap[hub]
    if excess>0:
        ids=order[(temp_labels[order]==hub)&(order>=hubs)]
        remove=1+np.searchsorted(out[ids[::-1]].cumsum(),excess)
        temp_labels[ids[-remove:]]=anchors[-1]
export(temp_labels)

class Boundary:
    def __init__(self,left,right):
        self.left=left
        self.right=right
        self.delta=(unary[:,left]-unary[:,right])[order]
        self.sums=np.r_[0,self.delta.cumsum()]
        self.drift=self.sums[-1]
        self.cuts={}
        self.forward=rates[left,right]
        self.reverse=rates[right,left]

    def generate(self,center,width,strength,offset=0,reference=None,penalty=0):
        start_index=center-width//2
        pos=(np.arange(width)+start_index)%count
        ids=order[pos]
        before=volume[order[(pos[:,None]-shift)%count],np.arange(3)]
        after=volume[ids]
        local=np.arange(width)
        field=self.delta[pos]+loads[ids]*(offset-self.drift/total)+strength*(local/width-.5)
        if reference is not None:
            field+=penalty*np.where(reference,-1.,1.)
        field+=self.forward*((after*(local[:,None]+shift>=width)).sum(1)-(before*(local[:,None]<shift)).sum(1))
        rows,edges=np.nonzero(local[:,None]+shift<width)
        cols=rows+shift[edges]
        weights=after[rows,edges]
        source,sink=width,width+1
        startpoints=np.concatenate((rows,cols,np.where(field<0,source,local)))
        endpoints=np.concatenate((cols,rows,np.where(field<0,local,sink)))
        costs=np.concatenate((weights*self.forward,weights*self.reverse,abs(field)))
        graph=csr_matrix((np.rint(costs*10000).astype(np.int32),(startpoints,endpoints)),shape=(width+2,width+2))
        solution=maximum_flow(graph,source,sink)
        residual=graph-solution.flow
        residual.eliminate_zeros()
        reachable=breadth_first_order(residual,source,return_predecessors=False)
        mask=np.zeros(width+2,bool)
        mask[reachable]=True
        mask=mask[:width]
        rounds,first=divmod(start_index,count)
        amount=prefix[first]+loads[ids][mask].sum()+rounds*total
        turns,key=divmod(amount,total)
        cost=self.sums[first]+self.delta[pos][mask].sum()+(rounds-turns)*self.drift
        cost+=weights[mask[rows]&~mask[cols]].sum()*self.forward
        cost+=weights[~mask[rows]&mask[cols]].sum()*self.reverse
        cost+=self.forward*((after*(local[:,None]+shift>=width)).sum(1)[mask].sum()+(before*(local[:,None]<shift)).sum(1)[~mask].sum())
        if key not in self.cuts or cost<self.cuts[key][0]:
            self.cuts[key]=(cost,start_index-turns*count,np.packbits(mask),width)

        return amount

    def sweep(self,position,penalty):
        turns,key=divmod(position,total)
        cost,first,packed,width=self.cuts[key]
        first+=turns*count
        reference=np.unpackbits(packed)[:width].astype(bool)
        center=first+width//2
        lower,upper=-.055,.055
        for step in range(12):
            if time.monotonic()>deadline-8: break
            offset=(lower+upper)/2
            result=self.generate(center,width,0,offset,reference,penalty)
            if result>position: lower=offset
            else: upper=offset

    def refine(self,position,steps,noise):
        cost,first,packed,width=self.cuts[position%total]
        local=np.arange(width)
        pos=(first+local)%count
        ids=order[pos]
        targets=local[:,None]+shift
        sources=local[:,None]-shift
        after=volume[ids]
        before=volume[incoming[ids],np.arange(3)]
        initial=np.unpackbits(packed)[:width].astype(bool)
        next_left=initial[targets.clip(max=width-1)] & (targets<width)
        prev_left=initial[sources.clip(min=0)] | (sources<0)
        initial_delta=self.delta[pos].copy()
        initial_delta+=(after*np.where(next_left,-self.reverse,self.forward)).sum(1)
        initial_delta+=(before*np.where(prev_left,-self.forward,self.reverse)).sum(1)
        for direction in (1,-1):
            mask=initial.copy()
            amount=position%total
            value=cost
            delta=initial_delta.copy()
            priority=direction*(delta-loads[ids]*self.drift/total)
            priority[(mask==(direction==1))|(loads[ids]==0)]=np.inf
            if noise: priority+=rng.normal(0,noise,width)
            for step in range(steps):
                index=priority.argmin()
                if not np.isfinite(priority[index]): break
                priority[index]=np.inf
                mask[index]=direction==1
                amount+=direction*loads[ids[index]]
                value+=direction*delta[index]
                turns,key=divmod(amount,total)
                adjusted=value-turns*self.drift
                if key not in self.cuts or adjusted<self.cuts[key][0]:
                    self.cuts[key]=(adjusted,first-turns*count,np.packbits(mask),width)
                neighbors=np.r_[sources[index],targets[index]]
                weights=np.r_[before[index],after[index]]*(self.forward+self.reverse)
                keep=(neighbors>=0)&(neighbors<width)
                delta[neighbors[keep]]-=direction*weights[keep]
                priority[neighbors[keep]]-=weights[keep]

    def prepare(self):
        self.keys=np.array(sorted(self.cuts))
        self.costs=np.array([self.cuts[key][0] for key in self.keys])
        self.positions=np.r_[self.keys,self.keys+total]
        self.values=np.r_[self.costs,self.costs+self.drift]

boundaries=[Boundary(sequence[index-1],hub) for index,hub in enumerate(sequence)]

def combine():
    for boundary in boundaries: boundary.prepare()
    optimum=np.inf
    chosen=None
    for key,base in zip(boundaries[0].keys,boundaries[0].costs):
        if time.monotonic()>deadline-2: break
        volumes=np.array([key])
        values=np.array([base])
        limit_pos=key
        trace=[]
        for index,boundary in enumerate(boundaries[1:]):
            bound=capacity[sequence[index]]
            limit_pos+=bound
            begin,end=boundary.positions.searchsorted([limit_pos-slack,limit_pos+1])
            options=boundary.positions[begin:end]
            prev=volumes.searchsorted(options-bound)
            valid=prev<len(values)
            options=options[valid]
            if not len(options): break
            suffix=np.minimum.accumulate(values[::-1])[::-1]
            winner=np.minimum.accumulate(np.where(values==suffix,np.arange(len(values)),len(values))[::-1])[::-1]
            selected=winner[prev[valid]]
            values=values[selected]+boundary.values[begin:end][valid]
            volumes=options
            trace.append((volumes,selected))
        else:
            last=values.argmin()
            if values[last]<optimum:
                optimum=values[last]
                path=[]
                for positions,parents in reversed(trace):
                    path.append(positions[last])
                    last=parents[last]
                chosen=[key]+path[::-1]
    if chosen is None: return None
    labels=np.full(count,-1,int)
    starts=[]
    masks=[]
    for position,boundary in zip(chosen,boundaries):
        turns,key=divmod(position,total)
        cost,first,packed,width=boundary.cuts[key]
        starts.append(first+turns*count)
        masks.append(np.unpackbits(packed)[:width].astype(bool))
    for index,hub in enumerate(sequence):
        begin=starts[index]
        end=starts[index+1] if index<4 else starts[0]+count
        labels[order[np.arange(begin,end)%count]]=hub
    for begin,mask,boundary in zip(starts,masks,boundaries):
        labels[order[(begin+np.flatnonzero(mask))%count]]=boundary.left
    labels[anchors]=anchors
    value=export(labels)
    print('cuts',len(boundaries[0].keys),'objective',round(value,3),'centers',np.searchsorted(prefix,np.array(chosen)%total),flush=True)
    return chosen

for stride,width,strength in [(1200,3000,3),(400,4400,1.2),(200,4800,.45),(100,3600,1.1)]:
    for center in range(0,count,stride):
        if time.monotonic()>deadline-1: break
        for boundary in boundaries:
            boundary.generate(center,width,strength)
    chosen=combine()
    if time.monotonic()>deadline-2: break

for iteration in range(12):
    if chosen is None or time.monotonic()>deadline-3: break
    centers=np.searchsorted(prefix,np.array(chosen)%total)
    for sample in range(30):
        if time.monotonic()>deadline-3: break
        for boundary,center in zip(boundaries,centers):
            width=int(rng.integers(2300,4350))
            radius=450 if iteration<4 else 160
            point=center+rng.integers(-radius,radius+1)
            boundary.generate(point,width,rng.uniform(.05,1.1),rng.normal(0,.0035))
    chosen=combine()

for iteration in range(7):
    if chosen is None or time.monotonic()>deadline-35: break
    for boundary,position in zip(boundaries,chosen):
        boundary.sweep(position,[0,.03,.12,.35,.65,.05,.18][iteration])
        boundary.refine(position,90,0)
        boundary.refine(position,65,.45)
        nearby=boundary.keys[np.abs(boundary.keys-position%total)<15000]
        for key in rng.choice(nearby,min(len(nearby),5),replace=False):
            boundary.refine(key,35,0)
    chosen=combine()

def polish(rounds):
    if time.monotonic()>deadline-4 or not np.isfinite(best): return
    import gurobipy as gp
    inbound=vol[incoming,np.arange(3)]
    neighbors=np.column_stack((dest,incoming))
    for step in range(rounds):
        if time.monotonic()>deadline-4: break
        labels=incumbent
        frontier=np.flatnonzero((labels[neighbors]!=labels[:,None]).any(1)&(nodes>=hubs))
        candidates=np.unique(np.r_[frontier,neighbors[frontier].ravel()])
        candidates=candidates[candidates>=hubs]
        scores=quote[candidates].copy()
        for edge in range(3):
            scores+=vol[candidates,edge,None]*rates[:,labels[dest[candidates,edge]]].T
            scores+=inbound[candidates,edge,None]*rates[labels[incoming[candidates,edge]]]
        rows=np.arange(len(candidates))
        scores-=scores[rows,labels[candidates],None]
        scores[rows,labels[candidates]]=np.inf
        scores[:,np.setdiff1d(np.arange(hubs),anchors)]=np.inf
        alternatives=scores.argmin(1)
        delta=scores[rows,alternatives]
        priority=delta.copy()
        if step%3:
            priority+=rng.gumbel(size=len(rows))*rng.uniform(.4,4)
        if step%3==2:
            seed=candidates[priority.argsort()[:95]]
            patch=np.unique(np.r_[seed,neighbors[seed].ravel()])
            priority[np.isin(candidates,patch)]-=14
        if step>=12 and step%4 in (0,1):
            lookup=np.full(count,-1,int)
            lookup[candidates]=rows
            active_rows=lookup[frontier]
            potential=delta[active_rows].copy()
            for edge in range(6):
                linked=lookup[neighbors[frontier,edge]]
                common=(linked>=0)&(labels[frontier]==labels[neighbors[frontier,edge]])&(alternatives[active_rows]==alternatives[linked])
                weight=vol[frontier,edge] if edge<3 else inbound[frontier,edge-3]
                saved=weight*(rates[labels[frontier],alternatives[active_rows]]+rates[alternatives[active_rows],labels[frontier]])
                potential=np.minimum(potential,np.where(common,delta[active_rows]+delta[linked]-saved,np.inf))
            patch=frontier[(potential+rng.gumbel(size=len(frontier))*2).argsort()[:30]]
            for depth in range(2):
                patch=np.unique(np.r_[patch,neighbors[patch].ravel()])
                patch=patch[lookup[patch]>=0]
                priority[lookup[patch]]-=10
            priority[delta.argsort()[:100]]-=40
        selected=priority.argsort()[:560]
        while True:
            ids=candidates[selected]
            index=np.full(count,-1,int)
            index[ids]=np.arange(len(ids))
            sources,edges=np.nonzero(index[dest[ids]]>=0)
            if len(sources)<=980: break
            selected=selected[:-40]
        old=labels[ids]
        new=alternatives[selected]
        with gp.Model(env=environment) as model:
            model.Params.Threads=2
            model.Params.TimeLimit=min(5, max(.1,deadline-time.monotonic()-2))
            model.Params.MIPGapAbs=.001
            flip=model.addVars(len(ids),vtype='B')
            for position in range(len(ids)): flip[position].Start=0
            objective=gp.LinExpr(delta[selected].tolist(),list(flip.values()))
            for source,edge in zip(sources,edges):
                target=index[dest[ids[source],edge]]
                coupling=vol[ids[source],edge]*(rates[new[source],new[target]]-rates[old[source],new[target]]-rates[new[source],old[target]]+rates[old[source],old[target]])
                if abs(coupling)<1e-9: continue
                joint=model.addVar(ub=1)
                if coupling>0:
                    model.addConstr(joint>=flip[source]+flip[target]-1)
                else:
                    model.addConstr(joint<=flip[source])
                    model.addConstr(joint<=flip[target])
                objective+=coupling*joint
            used=np.bincount(labels,out,minlength=hubs)
            for hub in anchors:
                change=out[ids]*((new==hub).astype(int)-(old==hub).astype(int))
                model.addConstr(gp.LinExpr(change.tolist(),list(flip.values()))<=int(cap[hub])-used[hub])
            model.setObjective(objective)
            model.optimize()
            if model.SolCount and model.ObjVal<-.00001:
                trial=labels.copy()
                moved=np.array([variable.X>.5 for variable in flip.values()])
                trial[ids[moved]]=new[moved]
                export(trial)

if time.monotonic()<deadline-4:
    import gurobipy as gp
    with gp.Env(empty=True) as environment:
        environment.setParam('OutputFlag',0)
        environment.start()
        try:
            polish(160)
        except gp.GurobiError as error:
            print('Retaining validated solution:',error,flush=True)
print('final objective',best,flush=True)
