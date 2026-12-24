import os,time,sys,io,json,base64
start=time.monotonic()
stop=start+int(os.environ['ORTOPIA_SECONDS_LEFT'])-30
for name in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS']: os.environ[name]='1'
from pathlib import Path
import numpy as np
import gurobipy as gp
from gurobipy import quicksum as qs
source,target=sys.argv[1:]
info=json.loads(Path(source).read_text())
with np.load(Path(source).parent/info['data_file'],allow_pickle=False) as archive:
    data=dict(archive)
load,impact,bus,parent,line,energy=[data[name] for name in ('load','impact','bus','parent','line','energy')]
T,B=load.shape
M=len(bus)
units=range(M); buses=range(B); edges=range(1,B)
optional=np.flatnonzero(data['kind']).tolist()
local=[np.flatnonzero(bus==node).tolist() for node in buses]
children=[np.flatnonzero(parent==node).tolist() for node in buses]
tree=np.eye(B)
for node in reversed(edges): tree[parent[node]]+=tree[node]
cuts=[]
for mask in range(1,1<<B):
    group=[node for node in buses if mask>>node&1]
    if sum(parent[node] not in group for node in group)!=1: continue
    border=[node for node in edges if (node in group)!=(parent[node] in group)]
    members=np.flatnonzero(np.isin(bus,group)).tolist()
    cuts.append((members,border,np.abs(impact[:,:,group].sum(2)).max(0)))
on=np.tile(data['initial'],(T,1)).astype(int)
power=np.zeros((T,M)); room=power.copy()
def changes():
    change=np.diff(on,axis=0,prepend=data['initial'][None,:])
    return change.clip(min=0),(-change).clip(min=0)

def window(left,right,rolling,limit,gap,region=None):
    buses=range(B) if region is None else sorted(region)
    units=[unit for node in buses for unit in local[node]]
    optional=[unit for unit in units if data['kind'][unit]]
    edges=[node for node in buses if node and parent[node] in buses]
    fixed_flow=(power.reshape(T,B,3).sum(2)-load)@tree.T
    reduced={}
    for members,border,need in cuts:
        inside=tuple(unit for unit in members if unit in units)
        if not inside: continue
        crossing=tuple(node for node in border if node in edges)
        required=need.copy()
        for unit in members:
            if unit not in units: required-=room[:,unit]
        for node in border:
            if node not in edges: required-=line[node-1]-abs(fixed_flow[:,node])
        signature=inside,crossing
        reduced[signature]=np.maximum(reduced.get(signature,-np.inf),required)
    model=gp.Model(); params=model.Params
    params.OutputFlag=0; params.Threads=2; params.IntFeasTol=1e-9; params.FeasibilityTol=1e-9
    params.TimeLimit=max(.2,min(limit,stop-time.monotonic())); params.MIPGap=gap
    times=range(left,right); boundary=not rolling and right<T
    status=model.addVars(times,optional,vtype='B')
    rise=model.addVars(times,optional,ub=1); fall=model.addVars(times,optional,ub=1)
    prod=model.addVars(times,units); radius=model.addVars(times,units)
    flow=model.addVars(times,edges,lb=-gp.GRB.INFINITY); margin=model.addVars(times,edges)
    for step in times:
        for node in range(1,B):
            if node not in edges: flow[step,node]=float(fixed_flow[step,node])
    oldrise,oldfall=changes()
    def state(step,unit):
        if step<0: return int(data['initial'][unit])
        if step not in times: return int(on[step,unit])
        return status.get((step,unit),1)
    cost=gp.LinExpr()
    for unit in optional:
        if boundary:
            nxt=int(on[right,unit]); prev=status[right-1,unit]
            rise[right,unit]=nxt*(1-prev); fall[right,unit]=(1-nxt)*prev
            cost+=data['startup'][unit]*rise[right,unit]
        for step in times:
            key=step,unit
            model.addConstr(status[key]-state(step-1,unit)==rise[key]-fall[key])
            cost+=data['fixed'][unit]*status[key]+data['startup'][unit]*rise[key]
            if not rolling: status[key].Start=int(on[key])
        for duration,events,prior,desired in [(data['minup'][unit],rise,oldrise,1),(data['mindown'][unit],fall,oldfall,0)]:
            for step in range(left,min(T,right+duration) if boundary else right):
                if step>=right and on[step,unit]==desired: continue
                active=state(step,unit)
                model.addConstr(qs(events.get((past,unit),int(prior[past,unit])) for past in range(max(0,step-duration+1),step+1))<=(active if desired else 1-active))
                if step>=right: break
    for step in times:
        for unit in units:
            key=step,unit; active=state(step,unit)
            model.addConstr(prod[key]+radius[key]<=data['pmax'][unit]*active)
            model.addConstr(prod[key]-radius[key]>=data['pmin'][unit]*active)
            cost+=energy[unit]*prod[key]
        for node in buses:
            model.addConstr(qs(prod[step,unit] for unit in local[node])+qs(flow[step,child] for child in children[node])-flow.get((step,node),0)==load[step,node])
            if node in edges:
                for sign in (-1,1): model.addConstr(margin[step,node]+sign*flow[step,node]<=line[node-1])
        for (members,border),need in reduced.items():
            if need[step]<-1e-7: continue
            model.addConstr(qs(radius[step,unit] for unit in members)+qs(margin[step,node] for node in border)>=need[step]+1e-7)
    for step in range(left,right+int(boundary)):
        for unit in units:
            key=step,unit; prev=step-1,unit
            delta=prod.get(key,power[key])-prod.get(prev,power[prev] if step else data['p0'][unit])
            span=radius.get(key,room[key])+radius.get(prev,room[prev] if step else 0)
            model.addConstr(delta+span<=data['rampup'][unit]*state(step-1,unit)+data['startup_ramp'][unit]*rise.get(key,0))
            model.addConstr(-delta+span<=data['rampdown'][unit]*state(step,unit)+data['shutdown_ramp'][unit]*fall.get(key,0))
    model.setObjective(cost); model.optimize()
    if not model.SolCount:
        print('failed',left,right,model.Status,flush=True); model.dispose(); return False
    for key,var in status.items(): on[key]=round(var.X)
    for key,var in prod.items(): power[key]=var.X
    for key,var in radius.items(): room[key]=var.X
    print(left,right,round(model.ObjVal,2),round(model.MIPGap,6),round(time.monotonic()-start,2),flush=True)
    model.dispose(); return True

def construct():
    answer=np.zeros((T,T*B,M))
    for step in range(T):
        active=slice(max(0,step-2)*B,(step+1)*B)
        demand=impact[active,step]
        net=power[step].reshape(B,3).sum(1)-load[step]
        slack=np.r_[0,line]-np.abs(tree@net)
        slack[0]=0
        capacities=np.maximum(0,room[step]).reshape(B,3).sum(1)
        low=-capacities-demand; high=capacities-demand
        for node in reversed(edges):
            low[:,node]=np.maximum(low[:,node],-slack[node])
            high[:,node]=np.minimum(high[:,node],slack[node])
            low[:,parent[node]]+=low[:,node]; high[:,parent[node]]+=high[:,node]
        actual=np.zeros_like(demand)
        for node in buses:
            needed=actual[:,node]+demand[:,node]
            for child in children[node]:
                actual[:,child]=np.clip(0,low[:,child],high[:,child]); needed-=actual[:,child]
            for unit in sorted(local[node],key=lambda entry:energy[entry]):
                amount=np.clip(needed,-room[step,unit],room[step,unit]); needed-=amount
                answer[step,active,unit]=amount
            for child in children[node]:
                amount=np.clip(needed,low[:,child]-actual[:,child],high[:,child]-actual[:,child])
                actual[:,child]+=amount; needed-=amount
            assert abs(needed).max()<2e-6,(step,node,needed)
    return answer

def bounds():
    up,down=changes()
    previous=np.vstack((data['initial'],on[:-1]))
    delta=np.diff(power,axis=0,prepend=data['p0'][None,:])
    ramps=np.minimum(data['rampup']*previous+data['startup_ramp']*up-delta,data['rampdown']*on+data['shutdown_ramp']*down+delta)
    caps=np.minimum(power-on*data['pmin'],on*data['pmax']-power)
    flows=(power.reshape(T,B,3).sum(2)-load)@tree[1:].T
    return caps,ramps,line-abs(flows)

def polish(answer):
    caps,ramps,lines=bounds()
    costs=abs(answer.sum(0)@energy); best=0
    for direction in np.argsort(-costs):
        if costs[direction]<=best+1e-5 or time.monotonic()>stop: break
        first=int(direction)//B; last=min(first+12,T)
        model=gp.Model(); model.Params.OutputFlag=0; model.Params.Threads=1; model.Params.FeasibilityTol=1e-9
        adjustments={}; expense=gp.LinExpr()
        for step in range(first,last):
            for unit in units:
                capacity=max(0,caps[step,unit])
                if step==last-1 and last<T: capacity=min(capacity,max(0,ramps[last,unit]))
                value=model.addVar(lb=-capacity,ub=capacity)
                adjustments[step,unit]=value; expense+=energy[unit]*value
                diff=value-adjustments.get((step-1,unit),0)
                limit=max(0,ramps[step,unit]); model.addConstr(diff<=limit); model.addConstr(diff>=-limit)
            flow={node:model.addVar(lb=-max(0,lines[step,node-1]),ub=max(0,lines[step,node-1])) for node in edges}
            for node in buses:
                model.addConstr(qs(adjustments[step,unit] for unit in local[node])+qs(flow[child] for child in children[node])-flow.get(node,0)==impact[direction,step,node])
        worst=model.addVar(obj=1); model.addConstr(worst>=expense); model.addConstr(worst>=-expense)
        model.optimize()
        if model.SolCount:
            for key,var in adjustments.items(): answer[key[0],direction,key[1]]=var.X
        best=max(best,abs(answer[:,direction].sum(0)@energy)); model.dispose()

best_value=float('inf')
def export(improve=False,answer=None):
    global best_value
    if answer is None: answer=construct()
    if improve: polish(answer)
    up,down=changes(); caps,ramps,lines=bounds()
    for step,unit in zip(*np.nonzero(up)):
        assert on[step:step+data['minup'][unit],unit].all()
    for step,unit in zip(*np.nonzero(down)):
        assert not on[step:step+data['mindown'][unit],unit].any()
    change=np.diff(answer,axis=0,prepend=np.zeros_like(answer[:1]))
    injection=answer.reshape(T,T*B,B,3).sum(3)-impact.transpose(1,0,2)
    error=max((abs(answer)-caps[:,None]).max(),(abs(change)-ramps[:,None]).max(),(abs(injection@tree[1:].T)-lines[:,None]).max(),abs(injection.sum(2)).max(),abs(power.sum(1)-load.sum(1)).max())
    if error>1e-7:
        print("skipped numerical candidate",error,flush=True)
        return
    premium=abs(answer.sum(0)@energy).max()
    value=float((on@data['fixed']+up@data['startup']+power@energy).sum()+premium)
    print('verified',value,'premium',premium,'residual',error,flush=True)
    if value>=best_value: return
    stacked=np.vstack([answer[step,:(step+1)*B] for step in range(T)])
    buffer=io.BytesIO()
    np.savez_compressed(buffer,on=on.astype(bool),up=up.astype(bool),down=down.astype(bool),nominal=power,response=stacked)
    Path(target+'.tmp').write_text(json.dumps(dict(objective=value,npz_base64=base64.b64encode(buffer.getvalue()).decode())))
    os.replace(target+'.tmp',target); best_value=value

def redispatch():
    from scipy import sparse as sp
    from scipy.optimize import linprog
    up,down=changes()
    previous=np.vstack((data['initial'],on[:-1]))
    increase=data['rampup']*previous+data['startup_ramp']*up
    decrease=data['rampdown']*on+data['shutdown_ramp']*down
    transfer=sp.csr_matrix(tree[1:,bus])
    answer=construct()
    for offset in (0,8):
        for left in range(offset,T,16):
            if time.monotonic()>stop-8: return
            right=min(T,left+16)
            slots={}
            for step in range(left,right):
                slots[step,-1]=len(slots)
                for direction in range(max(0,step-2)*B,(step+1)*B):
                    slots[step,direction]=len(slots)
            count=len(slots)
            cost=np.array([energy if direction==-1 else np.zeros(M) for step,direction in slots])
            demand=np.array([load[step] if direction==-1 else impact[direction,step] for step,direction in slots])
            equal=sp.kron(sp.eye(count),np.ones((1,M)),format='csr')
            rows=[]; cols=[]; coeff=[]; lower=[]; upper=[]; line_center=[]
            for step in range(left,right):
                for direction in range(max(0,step-2)*B,(step+1)*B):
                    for sign in (-1,1):
                        rows.extend([len(lower)]*2); cols.extend([slots[step,-1],slots[step,direction]]); coeff.extend([1,sign])
                        lower.append(on[step]*data['pmin']); upper.append(on[step]*data['pmax'])
                        line_center.append(tree[1:]@(load[step]+sign*impact[direction,step]))
            endpoint=sp.csr_matrix((coeff,(rows,cols)),shape=(len(lower),count))
            flows=sp.kron(endpoint,transfer,format='csr')
            output=sp.kron(endpoint,sp.eye(M),format='csr')
            rows=[]; cols=[]; coeff=[]; low_ramp=[]; high_ramp=[]
            for step in range(left,min(right+1,T)):
                for direction in range(max(0,step-3)*B,min(T,step+1)*B):
                    for sign in (-1,1):
                        constant=np.zeros(M)
                        for period,mult in [(step,1),(step-1,-1)]:
                            if period<0: constant-=data['p0']
                            elif not left<=period<right:
                                constant+=mult*(power[period]+sign*answer[period,direction])
                            else:
                                for shock,scale in [(-1,1),(direction,sign)]:
                                    if (period,shock) in slots:
                                        rows.append(len(low_ramp)); cols.append(slots[period,shock]); coeff.append(mult*scale)
                        low_ramp.append(-decrease[step]-constant); high_ramp.append(increase[step]-constant)
            differences=sp.csr_matrix((coeff,(rows,cols)),shape=(len(low_ramp),count))
            ramps=sp.kron(differences,sp.eye(M),format='csr')
            matrix=sp.vstack([output,flows,ramps],format='csr')
            low=np.concatenate([np.ravel(lower),np.ravel(line_center-line),np.ravel(low_ramp)])
            high=np.concatenate([np.ravel(upper),np.ravel(line_center+line),np.ravel(high_ramp)])
            result=linprog(cost.ravel(),sp.vstack([matrix,-matrix]),np.r_[high,-low],equal,demand.sum(1),bounds=(None,None),method='highs-ds',options={'time_limit':max(1,min(45,stop-time.monotonic())),'primal_feasibility_tolerance':1e-9})
            if result.success:
                values=result.x.reshape(count,M)
                for (step,direction),index in slots.items():
                    if direction==-1: power[step]=values[index]
                    else: answer[step,direction]=values[index]
            print('dispatch',left,right,result.status,round(time.monotonic()-start,2),flush=True)
        export(True,answer.copy())

for left in range(0,T,4):
    right=min(T,left+6)
    assert window(left,right,True,4,.00025) or window(left,right,True,25,.005)
    if right==T: break
export()
for offset in [2,0,3]:
    starts=list(range(offset,T-5,5))+[T-6,0]
    if offset==2: starts.reverse()
    for left in starts:
        if time.monotonic()>stop-5: break
        window(left,left+6,False,6,.00002)
    export(True)
    if time.monotonic()>stop-5: break

regions=[[3,7,1],[4,1,0],[0,2,5],[2,5,6],[1,0,2],[6,2,0],[1,3,4]]
for offset in (0,7):
    for region in regions:
        for left in sorted(set(list(range(offset,T-14,12))+[T-15])):
            if time.monotonic()>stop-10: break
            window(left,left+15,False,5,.00001,region)
    if time.monotonic()>stop-5: break
    export(True)
    for left in range(0,T-5,4):
        if time.monotonic()>stop-5: break
        window(left,left+6,False,5,.00001)
    export(True)
if time.monotonic()<stop-10: redispatch()
