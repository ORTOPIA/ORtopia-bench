"""Coupled extension of the twelve-hour ridesharing MDP with a shared premium-driver booking reserve."""
import math
import time
import numpy as np
from scipy import sparse

ORIGINAL={'horizon_hours':12,'nonterminal_states':108,'terminal_states':1,'actions':216,'policy_probabilities':23328,'state_values':109,'policy_and_value_variables':23437}


def add_shared_reserve(data,rng,capacity):
    if not 1<=capacity<=400:raise ValueError('Reserve must be a positive number of premium trip blocks, up to 400')
    weights=np.array([rng.uniform(.4,1.3) for _ in range(capacity+1)])
    data['model_variant']='coupled_extension'
    data['original_dimensions']=dict(ORIGINAL)
    data['shared_premium_reserve']={'maximum_blocks':capacity,'trips_per_block':6,'standard_wage_per_km':1.3,
        'initial_reserve_probability':(weights/weights.sum()).tolist(),
        'coupling':'Premium-pay driver trips in any of the three service areas debit the same daily reserve. The balance carries across the remaining clock hours. The opening balance is observed before the first pricing decision.'}
    return data


def arrays(data):
    md=data['model_data'];r=data['shared_premium_reserve'];B=int(r['maximum_blocks']);H=md['horizon_hours']
    clock=[[s['id'] for s in md['states'] if s['time']==t] for t in range(H)];N=len(clock[0]);A=len(md['actions'])
    if any(len(st)!=N for st in clock) or B<1:raise ValueError('Inconsistent source clock/state dimensions')
    pay=np.array([[v>r['standard_wage_per_km'] for v in act['wage_per_km']] for act in md['actions']])
    initial=np.outer([md['initial_distribution'][s] for s in clock[0]],r['initial_reserve_probability'])
    if initial.shape!=(N,B+1) or not np.isfinite(initial).all() or min(initial.flat)<0 or abs(initial.sum()-1)>1e-9:raise ValueError('Initial reserve or regime probabilities')
    data_t=[]
    for t in range(H):
        rows=[md['transition_reward'][s] for s in clock[t]]
        reward=np.array([[v['reward'] for v in state] for state in rows]);served=np.array([[v['expected_served'] for v in state] for state in rows])
        debit=np.ceil((served*pay[None,:,:]).sum(axis=2)/r['trips_per_block']-1.e-12).astype(int)
        P=np.zeros((N,A,N));pos={s:i for i,s in enumerate(clock[t+1])} if t+1<H else {'terminal':0}
        for k,state in enumerate(rows):
            for a,row in enumerate(state):
                for q in row['next']:P[k,a,pos[q['state']]]+=q['probability']
        if np.any(P<0) or not np.allclose(P.sum(axis=2),1,rtol=0,atol=1.e-9):raise ValueError('Invalid original transition probabilities')
        data_t.append((reward,debit,P))
    return clock,B,A,initial,data_t


def policy_values(data,spec,choices=None):
    clock,B,A,initial,info=spec;N=len(clock[0]);H=len(clock);gamma=data['model_data']['gamma']
    future=np.zeros((N,B+1));bud=np.arange(B+1);best=[None]*H;vs=[None]*H;action_totals=0;residual=0.
    for t in reversed(range(H)):
        reward,debit,P=info[t];values=np.full((N,B+1,A),-np.inf)
        for s in range(N):
            expected=P[s]@future
            for a in range(A):
                cost=debit[s,a]
                if cost<=B:values[s,cost:,a]=reward[s,a]+gamma*expected[a,:B+1-cost]
        action_totals+=np.isfinite(values).sum()
        act=np.argmax(values,axis=2) if choices is None else choices[t]
        if act.shape!=(N,B+1) or np.any(act<0) or np.any(act>=A):raise ValueError('Inadmissible policy coordinates')
        val=np.take_along_axis(values,act[...,None],axis=2)[:,:,0]
        if not np.isfinite(val).all():raise ValueError('Action exceeds available reserve')
        if choices is None:residual=max(residual,np.max(values-val[:,:,None],initial=0))
        best[t]=act;vs[t]=val;future=val
    return best,vs,float((initial*vs[0]).sum()),int(action_totals),float(residual)


def occupancy_blocks(spec):
    clock,B,A,initial,info=spec;bud=np.arange(B+1);offset=0;bl=[]
    for reward,debit,P in info:
        s,b,a=np.nonzero(bud[None,:,None]>=debit[:,None,:]);k=np.arange(offset,offset+len(s),dtype=np.int32);offset+=len(s)
        bl.append((s.astype(np.int32),b.astype(np.int32),a.astype(np.int32),k))
    return bl,offset


def occupancy_replay(data,spec,bl,x):
    clock,B,A,required,info=spec;N=len(clock[0]);gamma=data['model_data']['gamma']
    if not np.isfinite(x).all() or min(x)<-1e-8:raise ValueError('Nonfinite or negative occupancy')
    worst=0.;objective=0.
    for t,(s,b,a,k) in enumerate(bl):
        reward,debit,P=info[t];mass=x[k];out=np.bincount(s*(B+1)+b,weights=mass,minlength=N*(B+1)).reshape(N,B+1)
        worst=max(worst,float(abs(out-required).max()));objective+=gamma**t*float(reward[s,a]@mass)
        next_p=np.zeros((N,B+1));remaining=b-debit[s,a]
        for j in range(N):next_p[j]=np.bincount(remaining,weights=mass*P[s,a,j],minlength=B+1)
        required=next_p
    return dict(passed=worst<=1.e-7,maximum_state_flow_residual=worst,objective_recomputed=objective)


def solve_market(data,limit=3600):
    import gurobipy as gp
    start=time.monotonic();spec=arrays(data);clock,B,A,initial,info=spec;N=len(clock[0]);H=len(clock);gamma=data['model_data']['gamma']
    policy,vs,opt,cols,dp_error=policy_values(data,spec);bl,count=occupancy_blocks(spec);assert count==cols
    obj=np.concatenate([gamma**t*info[t][0][s,a] for t,(s,b,a,k) in enumerate(bl)])
    with gp.Model('city_premium_reserve_occupancy') as model:
        model.Params.OutputFlag=0;model.Params.Threads=2;model.Params.Method=1;model.Params.LPWarmStart=1
        X=model.addMVar(cols,lb=0)
        model.setObjective(obj@X,gp.GRB.MAXIMIZE)
        constraint=[];basis=np.full(cols,-1,dtype=np.int32)
        for t,(s,b,a,k) in enumerate(bl):
            rr=[s*(B+1)+b];cc=[k];vv=[np.ones(len(k))];chosen=(policy[t][s,b]==a);basis[k[chosen]]=0
            if t:
                ps,pb,pa,pk=bl[t-1];_,debit,P=info[t-1];rem=pb-debit[ps,pa]
                for j in range(N):
                    prob=P[ps,pa,j];active=prob>0
                    rr.append((j*(B+1)+rem)[active]);cc.append(pk[active]);vv.append(-prob[active])
            mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(N*(B+1),cols)).tocsr()
            rhs=initial.ravel() if t==0 else np.zeros(N*(B+1))
            constraint.append(model.addMConstr(mat,X,'=',rhs))
        model.update()
        X.VBasis=basis
        for block in constraint:block.CBasis=np.full(N*(B+1),-1,dtype=np.int32)
        model.Params.TimeLimit=max(.01,limit-(time.monotonic()-start)-min(20,limit*.02));model.optimize()
        if model.Status!=gp.GRB.OPTIMAL:raise RuntimeError('Expanded native occupation LP did not reach optimality')
        values=X.X;verify=occupancy_replay(data,spec,bl,values)
        if not verify['passed'] or abs(opt-model.ObjVal)>1e-5 or abs(opt-verify['objective_recomputed'])>1e-5:raise ValueError((model.ObjVal,opt,verify))
        answer={};V={'terminal':0.}
        for t,states in enumerate(clock):
            for j,state in enumerate(states):
                for b in range(B+1):
                    key=f'{state}|reserve={b}';answer[key]=int(policy[t][j,b]);V[key]=float(vs[t][j,b])
        if np.max(abs(vs[0][:,-1]-vs[0][:,0]))<1.e-6:raise ValueError('The shared reserve does not change the optimal market value')
        return dict(status='optimal',objective_value=opt,best_bound=float(model.ObjVal),policy_action_index=answer,value_function=V,
               model_variant='coupled_extension',original_dimensions=dict(ORIGINAL),validation=verify,native_seconds=float(model.Runtime),native_status=int(model.Status),
               solver_metadata={'actual_counts':{'variables':int(model.NumVars),'constraints':int(model.NumConstrs)},'full_bellman_action_inequalities_checked':cols,'bellman_residual':dp_error,
                   'objective_gain_from_largest_over_zero_reserve_by_initial_regime':(vs[0][:,-1]-vs[0][:,0]).tolist()})


def check_submission(data,sub,ctx=None):
    try:
        spec=arrays(data);clock,B,A,initial,info=spec;pol=sub.get('policy_action_index');original=sub.get('value_function')
        if not isinstance(pol,dict):raise ValueError('Expected a pricing action for every clock, demand/supply regime and remaining reserve')
        choices=[]
        for states in clock:
            cols=[[pol[f'{s}|reserve={b}'] for b in range(B+1)] for s in states]
            if any(type(v) is not int for row in cols for v in row):raise ValueError('Nonintegral policy action')
            choices.append(np.array(cols))
        if len(pol)!=sum(v.size for v in choices):raise ValueError('Unknown policy coordinate')
        _,v,obj,_,_=policy_values(data,spec,choices);error=0.
        if isinstance(original,dict):
            if len(original)!=len(pol)+1 or original['terminal']!=0:raise ValueError('Terminal or value-function table size')
            for t,states in enumerate(clock):
                field=np.array([[original[f'{s}|reserve={b}'] for b in range(B+1)] for s in states],dtype=float)
                if not np.isfinite(field).all():raise ValueError('Nonfinite state value')
                error=max(error,float(abs(field-v[t]).max()))
        if 'objective_value' in sub:
            supplied=float(sub['objective_value'])
            if not math.isfinite(supplied):raise ValueError('Nonfinite expected return')
            error=max(error,abs(supplied-obj))
        return dict(passed=error<=1.e-6,objective_recomputed=obj,maximum_value_residual=error,policy_states=len(pol),replayed_remaining_reserve=True)
    except (TypeError,ValueError,KeyError,IndexError) as ex:return dict(passed=False,violation=str(ex))
