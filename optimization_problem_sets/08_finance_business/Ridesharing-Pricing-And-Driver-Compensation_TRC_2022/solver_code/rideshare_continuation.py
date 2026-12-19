"""Distinct post-decision distributions in the shared premium-trip MDP."""
import os
import time
import numpy as np
from scipy import sparse


def future_balances(spec):
    clock,B,_,_,info=spec
    # A zero bit gap between attainable pathwise expenditures cannot distinguish
    # two available reserves. Positive support, not a probability tolerance,
    # determines which future expenditure paths are possible.
    future=[1]*len(clock[0]);bud=np.arange(B+1);maps=[];levels=[]
    for t in reversed(range(len(clock))):
        _,debit,P=info[t];spend=[]
        for s in range(len(future)):
            code=0
            supports=P[s]>0
            for a,fee in enumerate(debit[s]):
                after=0
                for j in np.flatnonzero(supports[a]):after|=future[j]
                code|=after<<int(fee)
            spend.append(code)
        future=spend
        level=[np.flatnonzero([(bits>>i)&1 for i in range(min(bits.bit_length(),B+1))]) for bits in future]
        if any(len(v)==0 or v[0]!=0 for v in level):raise ValueError("A no-premium dispatch is required at each state")
        levels.insert(0,level);maps.insert(0,np.array([q[np.searchsorted(q,bud,side='right')-1] for q in level]))
    ids=[];offset=0
    for rows,lookup in zip(levels,maps):
        stage=[]
        for s,q in enumerate(rows):
            stage.append(offset+np.searchsorted(q,lookup[s]));offset+=len(q)
        ids.append(np.asarray(stage,np.int32))
    return levels,ids,offset


def distinct_market_groups(spec,policy,values,gamma):
    clock,B,A,initial,info=spec;levels,vid,nv=future_balances(spec);N=len(clock[0]);ng=0;blocks=[]
    for t,(_,debit,P) in enumerate(info[:-1]):
        reward=info[t][0];kernels,labels=np.unique(P.reshape(-1,N),axis=0,return_inverse=True)
        labels=labels.reshape(N,A)
        # Same transition probabilities and the same economically distinguishable
        # successor balances designate exactly one expected continuation.
        nextrows,remclass=np.unique(vid[t+1].T,axis=0,return_inverse=True)
        M=len(nextrows);grid=len(kernels)*M
        best=np.full(grid,np.inf);representative=np.full(grid,-1,np.int32);rep_reward=np.zeros(grid)
        active_rows=[];active_key=[];active_rhs=[]
        for s,bud in enumerate(levels[t]):
            bi,a=np.nonzero(bud[:,None]>=debit[s]);b=bud[bi];rem=b-debit[s,a]
            key=labels[s,a]*M+remclass[rem];current=vid[t][s,b];rhs=reward[s,a]
            expected=P[s]@values[t+1]
            slack=values[t][s,b]-rhs-gamma*expected[a,rem]
            order=np.lexsort((a,slack,key));uniq=np.r_[True,key[order[1:]]!=key[order[:-1]]];ix=order[uniq]
            better=slack[ix]<best[key[ix]];ix=ix[better];q=key[ix]
            best[q]=slack[ix];representative[q]=current[ix];rep_reward[q]=rhs[ix]
            chosen=policy[t][s,b]==a
            active_rows.append(current[chosen]);active_rhs.append(rhs[chosen]);active_key.append(key[chosen])
        present=np.flatnonzero(representative>=0);rep=representative[present];rr=rep_reward[present]
        key_to_col=np.full(grid,-1,np.int32);kcols=np.arange(ng,ng+len(present),dtype=np.int32);key_to_col[present]=kcols
        ar=np.concatenate(active_rows);ac=key_to_col[np.concatenate(active_key)];ah=np.concatenate(active_rhs)
        # One binding real quote per current state is a warm basis. Also retain
        # an actual comparison using every feasible continuation distribution.
        redundant=np.isin(kcols,ac)
        rows=np.r_[ar,rep[~redundant]].astype(np.int32);cols=np.r_[ac,kcols[~redundant]].astype(np.int32)
        rhs=np.r_[ah,rr[~redundant]];mask=np.arange(len(rows))<len(ar)
        # Distinct at 12 decimal places gives a conservative check against extra
        # classes from the last few bits of the supplied floating-point kernel.
        _,rounded=np.unique(np.round(kernels,12),axis=0,return_inverse=True)
        econ=np.unique(rounded[present//M]*M+present%M).size
        blocks.append((nextrows[present%M],kernels[present//M],rows,cols,rhs,mask,econ))
        ng+=len(present)
    return nv,ng,blocks,levels,vid


def recover_bellman(data,spec,policy,values,deadline):
    import gurobipy as gp
    H=len(spec[0]);gamma=data['model_data']['gamma'];nv,ng,blocks,levels,vid=distinct_market_groups(spec,policy,values,gamma)
    # Unique expectation equations first; all following rows compare real
    # admissible price/wage actions to the state opportunity value.
    edge_next=np.concatenate([q[0] for q in blocks]);prob=np.concatenate([q[1] for q in blocks])
    left=np.concatenate([q[2] for q in blocks]);right=np.concatenate([q[3] for q in blocks]);fi=np.concatenate([q[4] for q in blocks]);active=np.concatenate([q[5] for q in blocks])
    conservative=sum(q[6] for q in blocks);del blocks
    t=H-1;terminal=np.concatenate([vid[t][s,b] for s,b in enumerate(levels[t])]);term_rewards=np.concatenate([values[t][s,b] for s,b in enumerate(levels[t])])
    ncols=nv+ng;nrows=ng+len(left)+len(terminal);group_idx=np.arange(ng,dtype=np.int32);cuts=ng+np.arange(len(left),dtype=np.int32)
    row=np.concatenate([group_idx,np.repeat(group_idx,edge_next.shape[1]),cuts,cuts,np.arange(nrows-len(terminal),nrows,dtype=np.int32)])
    col=np.concatenate([nv+group_idx,edge_next.ravel(),left,nv+right,terminal])
    coef=np.concatenate([np.ones(ng),-prob.ravel(),np.ones(len(left)),np.full(len(left),-gamma),np.ones(len(terminal))])
    matrix=sparse.coo_matrix((coef,(row,col)),shape=(nrows,ncols)).tocsc();matrix.eliminate_zeros();del coef,row,col,edge_next,prob
    rhs=np.r_[np.zeros(ng),fi,term_rewards];sense=np.full(nrows,b'>');sense[:ng]=b'='
    cbasis=np.zeros(nrows,np.int32);cbasis[:ng]=-1;cbasis[cuts[active]]=-1;cbasis[-len(terminal):]=-1
    if np.sum(cbasis==-1)!=ncols:raise ArithmeticError('Incomplete Bellman basis')
    objective=np.r_[np.full(nv,1./nv),np.zeros(ng)]
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1)
        if os.environ.get('BENCHMARK_SOLVER_LOG'):
            env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG']+'.bellman');env.setParam('OutputFlag',1);env.setParam('LogToConsole',0)
        env.start()
        with gp.loadModel(env=env,numvars=ncols,numconstrs=nrows,obj=objective,lb=np.full(ncols,-gp.GRB.INFINITY),sense=sense,rhs=rhs,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix,rhs,sense
            model.setAttr('VBasis',np.zeros(ncols,np.int32));model.setAttr('CBasis',cbasis);del cbasis
            model.Params.Method=1;model.Params.LPWarmStart=1;model.Params.TimeLimit=max(.01,deadline-time.monotonic()-2);model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise RuntimeError(f'Bellman opportunity model stopped at {model.Status}')
            sol=np.asarray(model.getAttr('X'));val=sol[:nv].copy();del sol
            meta=dict(variables=model.NumVars,constraints=model.NumConstrs,matrix_nonzeros=model.NumNZs,
                      native_status=model.Status,seconds=model.Runtime,uniform_mean_state_value=model.ObjVal,
                      state_values=nv,unique_continuation_values=ng,unique_at_twelve_decimals=conservative,
                      retained_real_action_rows=nrows-ng,terminal_value_rows=len(terminal))
    # Full separation recomputes all original actions, independently of which
    # state happened to supply a representative for each continuation.
    maximum=0.;agreement=0.;action_count=0;future=np.zeros_like(spec[3]);bud=np.arange(spec[1]+1)
    for t in reversed(range(H)):
        reward,debit,P=spec[4][t];current=val[vid[t]];agreement=max(agreement,float(np.max(np.abs(current-values[t]))))
        for s in range(len(current)):
            cond=P[s]@future
            for a,cost in enumerate(debit[s]):
                if cost<=spec[1]:
                    upper=reward[s,a]+gamma*cond[a,:len(bud)-cost]
                    maximum=max(maximum,float(np.max(upper-current[s,cost:],initial=0)))
                    action_count+=len(upper)
        future=current
    physical=float(np.sum(spec[3]*future))
    if max(agreement,maximum)>1.e-6:raise ValueError((agreement,maximum))
    meta.update(checked_all_original_actions=action_count,maximum_omitted_action_violation=maximum,
                max_difference_from_reverse_dp=agreement,initial_market_expected_return=physical)
    return meta


def restricted_occupation(data,spec,policy,values,deadline):
    import gurobipy as gp
    from rideshare_budget import occupancy_replay
    clock,B,A,initial,info=spec;N=len(clock[0]);gamma=data['model_data']['gamma'];stage=N*(B+1)
    md=data['model_data'];wages=np.array([a['wage_per_km'] for a in md['actions']])
    # Regional fares vary freely. Start with all uniform citywide wage quotes
    # and the DP-improving quote at every state. Full action pricing follows.
    pool=(wages==wages[:,:1]).all(axis=1);grid=np.arange(B+1);parts=[];mats=[];costs=[];warm=[];offset=0;pricing=0.
    for t,(reward,debit,P) in enumerate(info):
        affordable=grid[None,:,None]>=debit[:,None,:]
        chosen=policy[t][:,:,None]==np.arange(A)
        s,b,a=np.nonzero(affordable&(pool[None,None,:]|chosen));nc=len(s);cols=np.arange(nc,dtype=np.int32)
        k=offset+cols;offset+=nc;parts.append((s,b,a,k))
        rr=[t*stage+s*(B+1)+b];cc=[cols];vv=[np.ones(nc)];war=chosen[s,b,a];warm.append(np.where(war,0,-1).astype(np.int32))
        if t+1<len(info):
            rem=b-debit[s,a]
            for j in range(N):rr.append((t+1)*stage+j*(B+1)+rem);cc.append(cols);vv.append(-P[s,a,j])
        mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(len(info)*stage,nc)).tocsc();mat.eliminate_zeros()
        mats.append(mat);costs.append(gamma**t*reward[s,a])
    matrix=sparse.hstack(mats,format='csc');del mats;nr=matrix.shape[0]
    rhs=np.zeros(nr);rhs[:stage]=initial.ravel();objective=np.concatenate(costs)
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1)
        if os.environ.get('BENCHMARK_SOLVER_LOG'):
            env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG']+'.occupancy');env.setParam('OutputFlag',1);env.setParam('LogToConsole',0)
        env.start()
        with gp.loadModel(env=env,numvars=offset,numconstrs=nr,modelsense=gp.GRB.MAXIMIZE,obj=objective,rhs=rhs,sense=np.full(nr,b'='),constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix;m=model
            m.setAttr('VBasis',np.concatenate(warm));m.setAttr('CBasis',np.full(nr,-1,dtype=np.int32));m.Params.Method=1;m.Params.LPWarmStart=1
            m.Params.TimeLimit=max(.01,deadline-time.monotonic()-2);m.optimize()
            if m.Status!=gp.GRB.OPTIMAL:raise RuntimeError(f'Occupation LP stopped at {m.Status}')
            x=np.asarray(m.getAttr('X'));verify=occupancy_replay(data,spec,parts,x);dual=np.asarray(m.getAttr('Pi')).reshape((len(info),N,B+1))
            out=dict(variables=m.NumVars,constraints=m.NumConstrs,matrix_nonzeros=m.NumNZs,native_status=m.Status,seconds=m.Runtime,
                     initial_market_expected_return=m.ObjVal,full_forward_replay=verify)
    priced=0
    for t,(reward,debit,P) in enumerate(info):
        after=dual[t+1] if t+1<len(info) else np.zeros_like(initial)
        for s in range(N):
            expected=P[s]@after
            for a,c in enumerate(debit[s]):
                if c<=B:
                    gain=gamma**t*reward[s,a]+expected[a,:B+1-c]-dual[t,s,c:]
                    priced+=len(gain);pricing=max(pricing,float(np.max(gain,initial=0)))
    if pricing>1e-6 or not verify['passed']:raise ValueError((pricing,verify))
    out.update(priced_full_original_actions=priced,maximum_positive_reduced_cost=pricing)
    return out


def solve_market_continuations(data,limit=3600):
    from rideshare_budget import arrays,policy_values,ORIGINAL
    start=time.monotonic();deadline=min(start+limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    spec=arrays(data);policy,values,opt,actions,_=policy_values(data,spec)
    occup=restricted_occupation(data,spec,policy,values,deadline)
    bell=recover_bellman(data,spec,policy,values,deadline)
    if max(abs(opt-bell['initial_market_expected_return']),abs(opt-occup['initial_market_expected_return']))>1.e-6:raise ValueError('The two separate optimizations disagree')
    answer={};V={'terminal':0.}
    for t,states in enumerate(spec[0]):
        for s,name in enumerate(states):
            for b in range(spec[1]+1):
                key=f'{name}|reserve={b}';answer[key]=int(policy[t][s,b]);V[key]=float(values[t][s,b])
    c={key:bell[key] for key in ('variables','constraints','matrix_nonzeros')}
    return dict(status='optimal',objective_value=opt,best_bound=occup['initial_market_expected_return'],native_status=bell['native_status'],
                policy_action_index=answer,value_function=V,model_variant='coupled_extension',original_dimensions=dict(ORIGINAL),
                native_seconds=occup['seconds']+bell['seconds'],validation=occup['full_forward_replay'],
                solver_metadata=dict(actual_counts=c,postdecision_bellman_lp=bell,distinct_original_occupancy_lp=occup,original_policy_actions=actions))
