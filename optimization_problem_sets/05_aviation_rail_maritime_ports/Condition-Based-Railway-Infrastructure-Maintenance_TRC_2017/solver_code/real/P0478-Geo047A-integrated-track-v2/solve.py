"""Integrated multistage rail maintenance search, NumPy and local Gurobi."""
import os,collections
for env in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[env]='1'
import gurobipy as gp
import numpy as np
import itertools as it
from functools import lru_cache
from check import net,layout,evaluate

def scheduler(d):
    pos=tuple(u['id']for u in d['units'])
    @lru_cache(None)
    def clusters(z,jobs):
        # Enumerate all partitions into contiguous work stretches. Extending a
        # stretch into an untreated cell saves at most 0.48 but costs >=12.
        best=None
        for cuts in it.product((0,1),repeat=len(jobs)-1):
            pieces=[[jobs[0]-1,jobs[0]]]
            for h,cut in zip(jobs[1:],cuts):
                if cut:pieces.append([h-1,h])
                else:pieces[-1][1]=h
            if any(b-a>6 or any(a<x<=b and x not in jobs for x in pos)for a,b in pieces):continue
            if any(pieces[i][1]>=pieces[i+1][0]for i in range(len(pieces)-1)):continue
            B=250+sum(25*(40+12*z*(r-l))+12*((pieces[q+1][0]if q+1<len(pieces)else 72)-r)for q,(l,r)in enumerate(pieces))
            duration=max(65,(B+24)//25)
            if duration>213:continue
            item=(B+25*len(pieces),duration,pieces)
            if best is None or item<best:best=item
        return best
    @lru_cache(None)
    def arrange(a):
        if sum(a)>6:return None
        pairs=[(z,pos[j])for j,z in enumerate(a)if z]
        if not pairs:return (0,[])
        if len(pairs)>3 and a.count(1)>3 and a.count(2)>0:return None
        winner=None
        for mask in range(1,1<<len(pairs)):
            first=tuple(t for j,t in enumerate(pairs)if mask>>j&1)
            other=tuple(t for j,t in enumerate(pairs)if not mask>>j&1)
            if max(len(first),len(other))>3:continue
            if first[0][0]!=first[-1][0]or (other and other[0][0]!=other[-1][0]):continue
            teams=[first,other]if other else [first]
            if any(len(set(z for z,h in team))>1 for team in teams):continue
            work=[clusters(team[0][0],tuple(h for z,h in team))for team in teams]
            if None in work:continue
            T=[w[1]for w in work]
            if len(T)==2 and first[0][0]==other[0][0]:
                delta=max(0,net(first[0][0],len(pairs))+20-sum(T))
                extra=min(213-T[0],delta)
                T[0]+=extra;T[1]+=delta-extra
            else:
                for b,team in enumerate(teams):T[b]=max(T[b],net(team[0][0],len(team))+10)
            if max(T)>213:continue
            fee=sum(25*((i+1)*t+18)+work[i][0]for i,t in enumerate(T))
            if winner is None or fee<winner[0]:
                slots=[[i*227,i*227+t,teams[i][0][0],work[i][2]]for i,t in enumerate(T)]
                winner=fee,slots
        if winner is not None and layout(d,list(a),winner[1],0)!=winner[0]:raise RuntimeError('slot discrepancy')
        return winner
    return arrange

def optimize(d):
    schedule=scheduler(d)
    seq=[v for v in it.product(range(3),repeat=5)if v.count(2)<=1 and v.count(1)<=2 and (1,1)not in zip(v,v[1:])]
    paths=np.array(list(it.product(range(5),repeat=6)),dtype=np.int16)
    n=len(d['units']);m=len(seq);N=len(paths)
    C=np.zeros((n,m,N),np.int32)
    bad=np.zeros((n,m,N),bool)
    for j,u in enumerate(d['units']):
        drift=np.array(u['drift'])[paths]
        for a,plan in enumerate(seq):
            x=u['con'];history=0
            for t,q in enumerate(plan+(0,)):
                r=drift[:,t]
                if q==0:x=x+r
                elif q==1:
                    x=350+x//4+80*history+r//4;history+=1
                else:x=200+r//5;history=0
                C[j,a]+=x+4*d['gamma'][q]
                bad[j,a]|=x>d['limit']
    # Anticipative relaxation. Dualize crew limits with nonnegative prices and
    # drop closure expense and the joint chance requirement. Integer arithmetic.
    lower=0
    for price in (0,100,200,400,600,800):
        pi=np.array([price,price*2//3,price//3,0,0])
        charge=(np.array(seq)@pi).astype(np.int32)
        val=sum(int(np.min(costs+charge[:,None],axis=0).sum())for costs in C)-N*6*int(sum(pi))
        lower=max(lower,val)
    # Start from a common strategic schedule. Group identical risk masks exactly.
    env=gp.Env(empty=True);env.setParam('OutputFlag',0);env.start()
    model=gp.Model(env=env)
    model.Params.Threads=2
    model.Params.TimeLimit=30
    model.Params.Seed=70
    model.Params.MIPGap=1e-6
    U={};mask={};groups=[];charge=[]
    for j in range(n):
        for a,plan in enumerate(seq):
            if int(bad[j,a].sum())*5>N:continue
            v=U[j,a]=model.addVar(vtype='B')
            charge.append(float(C[j,a].mean())*v)
            k=np.packbits(bad[j,a]).tobytes()
            if k not in mask:mask[k]=len(groups);groups.append((bad[j,a],[]))
            groups[mask[k]][1].append(v)
        model.addConstr(gp.quicksum(v for (i,a),v in U.items()if i==j)==1)
    flags=[model.addVar(vtype='B')for q in groups]
    for hit,flag in zip(groups,flags):
        for v in hit[1]:model.addConstr(v<=flag)
    patterns,weights=np.unique(np.stack([g[0]for g in groups],axis=1),axis=0,return_counts=True)
    slack=[]
    for pat,w in zip(patterns,weights):
        used=model.addVar(vtype='B')
        for active,flag in zip(pat,flags):
            if active:model.addConstr(used>=flag)
        slack.append(int(w)*used)
    model.addConstr(gp.quicksum(slack)<=N//5)
    # Coarse closure prices select the initial schedule. Exact machine runs
    # replace them for all accepted plans and subsequent adaptive moves.
    for t in range(5):
        choices={}
        for tam in range(7):
            for ren in range(4):
                if tam+2*ren>6 or (tam>3 and ren):continue
                a=tuple([1]*tam+[2]*ren+[0]*(n-tam-ren))
                result=schedule(a)
                if not result:continue
                v=choices[tam,ren]=model.addVar(vtype='B')
                charge.append(v*(result[0]/25))
        model.addConstr(gp.quicksum(choices.values())==1)
        for z in (1,2):
            model.addConstr(gp.quicksum(v for (j,a),v in U.items()if seq[a][t]==z)==gp.quicksum(p[z-1]*v for p,v in choices.items()))
    model.setObjective(gp.quicksum(charge))
    model.optimize()
    if not model.SolCount:raise RuntimeError('seed schedule')
    codes=np.array([next(a for a in range(m)if (j,a)in U and U[j,a].X>.5)for j in range(n)])
    model.dispose();env.dispose()
    # Expand to the scenario tree, then modify one observation-prefix
    # decision at a time. All descendant paths and all affected deadlines
    # are recomputed through the action catalogue. No in-sample risk proxy.
    actions=[]
    for t in range(5):
        row=tuple(seq[a][t]for a in codes)
        if not schedule(row):raise RuntimeError('seed layout')
        actions.extend([row]*5**t)
    chosen=np.tile(codes[:,None],(1,N))
    Fails=bad[np.arange(n),codes].sum(axis=0).astype(np.int16)
    viol=int((Fails>0).sum())
    def candidate():
        return dict(actions=[list(a)for a in actions],possessions=[schedule(a)[1]for a in actions])
    initial=evaluate(d,candidate())['objective']
    lookup={v:i for i,v in enumerate(seq)}
    change=np.array([[[lookup.get(a[:t]+(z,)+a[t+1:],-1)for a in seq]for z in range(3)]for t in range(5)])
    moves=[]
    for sweep in range(3):
        successes=0
        for t in ([4,3,2,1,0]if sweep!=1 else [0,1,2,3,4]):
            width=5**(6-t)
            for k in range(5**t):
                idx=d['stage_offsets'][t]+k
                row=actions[idx]
                cols=np.arange(k*width,(k+1)*width)
                oldcharge=schedule(row)[0]
                violation=Fails[cols];before=int((violation>0).sum())
                changes={}
                for j,current in enumerate(row):
                    ids=chosen[j,cols]
                    for z in range(3):
                        if current==z:continue
                        swap=change[t,z,ids]
                        if min(swap)<0:continue
                        delta=int(C[j,swap,cols].sum()-C[j,ids,cols].sum())
                        dv=bad[j,swap,cols].astype(np.int16)-bad[j,ids,cols]
                        changes[j,z]=(swap,delta,dv)
                best=None
                edits=[(pair,)for pair in changes]
                if t<=3:
                    edits.extend(((i,0),(j,z))for i,v in enumerate(row)if v and (i,0)in changes for j,old in enumerate(row)if not old for z in (1,2)if (j,z)in changes)
                for patch in edits:
                    a=list(row)
                    cost=0
                    for key in patch:
                        a[key[0]]=key[1];cost+=changes[key][1]
                    if sum(a)>6 or cost*25>=oldcharge*width:continue
                    a=tuple(a)
                    trial=schedule(a)
                    if trial is None:continue
                    delta=cost*25+width*(trial[0]-oldcharge)
                    if delta>=0 or (best is not None and delta>=best[0]):continue
                    proposed=violation.copy()
                    for key in patch:proposed+=changes[key][2]
                    new=viol-before+int((proposed>0).sum())
                    if new*5<=N:best=(delta,a,patch,proposed,new)
                if best:
                    _,actions[idx],patch,proposed,viol=best
                    for j,z in patch:chosen[j,cols]=changes[j,z][0]
                    Fails[cols]=proposed
                    successes+=1
        moves.append(successes)
        if not successes:break
    # A single change can never exchange two dates when both crews are full.
    # At a selected prefix, exchange two units' *entire remaining* schedules
    # on each descendant path. Require every affected work shift to remain
    # physically bookable and price the resulting exact closure plans.
    tail_moves=[]
    for sweep in range(4):
        accepted=0
        for t in ([0,1,2]if sweep%2==0 else [2,1,0]):
            width=5**(6-t)
            exchange=np.array([[lookup.get(v[:t]+u[t:],-1)for u in seq]for v in seq])
            for k in range(5**t):
                cols=np.arange(k*width,(k+1)*width)
                violation=Fails[cols]
                before=int((violation>0).sum())
                descendants=collections.Counter()
                for later in range(t,5):
                    size=5**(later-t)
                    for node in range(d['stage_offsets'][later]+k*size,d['stage_offsets'][later]+(k+1)*size):
                        descendants[actions[node]]+=5**(6-later)
                best=None
                for i,j in it.combinations(range(n),2):
                    if all(a[i]==a[j]for a in descendants):continue
                    A,B=chosen[i,cols],chosen[j,cols]
                    a,b=exchange[A,B],exchange[B,A]
                    if a.min()<0 or b.min()<0:continue
                    proposed=violation-bad[i,A,cols]-bad[j,B,cols]+bad[i,a,cols]+bad[j,b,cols]
                    new=viol-before+int((proposed>0).sum())
                    if new*5>N:continue
                    delta=25*int((C[i,a,cols]+C[j,b,cols]-C[i,A,cols]-C[j,B,cols]).sum())
                    revised={}
                    for row,freq in descendants.items():
                        swap=list(row);swap[i],swap[j]=row[j],row[i]
                        swap=tuple(swap)
                        fees=schedule(swap)
                        if fees is None:break
                        delta+=freq*(fees[0]-schedule(row)[0])
                        revised[row]=swap
                    else:
                        if delta<0 and (best is None or delta<best[0]):
                            best=(delta,i,j,a,b,revised,proposed,new)
                if best is not None:
                    _,i,j,a,b,revised,proposed,viol=best
                    chosen[i,cols]=a;chosen[j,cols]=b;Fails[cols]=proposed
                    for later in range(t,5):
                        size=5**(later-t)
                        for node in range(d['stage_offsets'][later]+k*size,d['stage_offsets'][later]+(k+1)*size):
                            actions[node]=revised[actions[node]]
                    accepted+=1
        tail_moves.append(accepted)
        if accepted==0:break
    out=candidate()
    final=evaluate(d,out)
    if final['objective']>initial+1e-8 or final['safe_paths']!=N-viol:raise RuntimeError('rollout')
    return out,dict(solve_status='FEASIBLE',bound=lower/(N*1000),
        method='穷举每处 55 条合法动作序列，逐条模拟 15,625 个压力路径。Gurobi 按相同失效集合分组求初始计划。逐个观测前缀替换动作并交换两处剩余的整段计划，精确重算影响的路径和风险。枚举工种班次、作业段分割及净封锁需求，按实际时钟计费。',
        limitations='联合求解新增排程目标和保护窗口，非原论文逐层启发式。初始整数规划用近似封锁价格，最终解按实际排程复核。下界允许预知全部漂移，松弛风险、去掉施工费用并对共用工时作对偶松弛。未证明全局最优。',
        metrics=dict(initial=initial,tail_exchanges=tail_moves,accepted_by_sweep=moves,sequences=len(seq),retained_columns=len(U),risk_patterns=len(patterns),
                     evaluated_slot_plans=schedule.cache_info().currsize))

if __name__=='__main__':
    from check import run
    run('--build')
