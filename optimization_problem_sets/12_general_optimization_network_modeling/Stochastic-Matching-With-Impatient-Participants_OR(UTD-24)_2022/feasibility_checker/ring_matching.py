"""Original DSM-R on a connected cycle of positive cross rewards."""
def ring_instance(n,seed):
    import random
    if type(n) is not int or n<4 or type(seed) is not int:raise ValueError('Provide at least four types and an integer seed')
    rng=random.Random(seed);groups=[]
    for k in range(12):
        arrival=rng.randint(2,8);patience=arrival*rng.randint(1,3);bias=rng.randint(3,11)
        groups.append({'arrival':arrival,'patience':patience,'self_reward':(2+patience//arrival)*bias})
    return {'type_graph':'periodic_reward_cycle_v1','type_count':n,'seed':seed,'type_groups':groups,
            'assignment':'zero-based type i uses group i modulo group count',
            'edges':'edge i joins i and (i+1) modulo type_count; diagonal rewards are given by type group; all other edges have zero reward',
            'cross_reward_fractions':[[1,1],[3,4],[7,8],[5,8]]}

def ring_arrays(data):
    import numpy as np
    if data['type_graph']!='periodic_reward_cycle_v1':raise ValueError('Unknown graph')
    n=data['type_count'];groups=data['type_groups'];frac=data['cross_reward_fractions']
    if type(n) is not int or n<4 or not groups or not frac:raise ValueError('Invalid cycle dimensions')
    if any(set(g)!={'arrival','patience','self_reward'} or any(type(v) is not int or not 0<v<=1000000 for v in g.values()) for g in groups):
        raise ValueError('Type parameters must be positive integers')
    if any(type(v) is not list or len(v)!=2 or any(type(z) is not int for z in v) or not 0<v[0]<=v[1]<=1000000 for v in frac):
        raise ValueError('Positive edge multipliers must be bounded by one')
    i=np.arange(n,dtype=np.int32);groups_array=np.asarray([[g['arrival'],g['patience'],g['self_reward']] for g in groups],dtype=float)
    a,mu,r=groups_array[i%len(groups)].T;b=a*r/(2*a+mu)
    fractions=np.asarray(frac,dtype=float);s=fractions[:,0]/fractions[:,1];reward=(b+np.roll(b,-1))*s[i%len(s)]
    return a,mu,r,b,reward

def ring_policy_edges(spec,n):
    import base64,zlib,numpy as np
    mode=spec.get('encoding') if isinstance(spec,dict) else None
    if mode=='empty' and set(spec)=={'encoding'}:return np.empty(0,dtype=np.int32)
    if mode=='residue' and set(spec)=={'encoding','period','offset'}:
        k,off=spec['period'],spec['offset']
        if type(k) is not int or type(off) is not int or k<1 or not 0<=off<k:raise ValueError('Invalid edge progression')
        indices=np.arange(off,n,k,dtype=np.int64)
    elif mode=='indices' and set(spec)=={'encoding','values'}:
        values=spec['values']
        if not isinstance(values,list) or any(type(v) is not int or not 0<=v<n for v in values):raise ValueError('Invalid edge ID')
        indices=np.sort(np.asarray(values,dtype=np.int64))
    elif mode=='bitset' and set(spec)=={'encoding','base64_zlib_little_bit_order'}:
        size=(n+7)//8;reader=zlib.decompressobj()
        raw=reader.decompress(base64.b64decode(spec['base64_zlib_little_bit_order'],validate=True),size+1)
        if len(raw)!=size or not reader.eof or reader.unused_data:raise ValueError('Expected one bit per ring edge')
        bits=np.unpackbits(np.frombuffer(raw,dtype=np.uint8),bitorder='little')
        if np.any(bits[n:]):raise ValueError('Unexpected nonzero padding')
        indices=np.flatnonzero(bits[:n])
    else:raise ValueError('Unknown matching edge encoding')
    if len(indices)>1 and (np.any(np.diff(indices)<=1) or indices[0]+n-indices[-1]<=1):
        raise ValueError('Submitted cross edges share a participant at the all-singleton state')
    return indices

def ring_check(data,submission):
    import json,math,zlib,numpy as np
    try:
        a,mu,r,b,reward=ring_arrays(data);n=len(a)
        if 'ring_policy' in submission and 'policy' in submission:raise ValueError('Conflicting policy fields')
        if 'ring_policy' not in submission and 'policy' in submission:submission=ring_legacy_submission(data,submission)
        rule=json.loads(submission['ring_policy']) if isinstance(submission['ring_policy'],str) else submission['ring_policy']
        if set(rule)!={'same_type','cross_edges'} or rule['same_type'] not in ('pair_all','wait'):raise ValueError('Unknown count-state policy')
        spec=rule['cross_edges']
        if isinstance(spec,dict) and spec.get('encoding')=='pairs':
            pairs=spec.get('values')
            if set(spec)!={'encoding','values'} or not isinstance(pairs,list) or any(not isinstance(pair,list) or len(pair)!=2 or
                 any(type(k) is not int or not 0<=k<n for k in pair) or pair[0]==pair[1] for pair in pairs):raise ValueError('Invalid cross-type pair')
            pairs=np.asarray(pairs,dtype=np.int64).reshape(-1,2)
            if np.unique(pairs).size!=pairs.size:raise ValueError('Submitted pairs share a participant')
            edges,j=pairs.T
            cross=np.where(j==(edges+1)%n,reward[edges],np.where(edges==(j+1)%n,reward[j],0.))
        else:
            edges=ring_policy_edges(spec,n);j=(edges+1)%n;cross=reward[edges]
        if rule['same_type']=='wait':
            if len(edges):raise ValueError('The wait policy has no matching edges')
            gain=0.
        else:
            gain=float(np.sum(a*b,dtype=np.float64))
            if len(edges):
                # After same-type pairing each type holds at most one person.
                # For a disjoint always-matched pair the only post-action states
                # are 00, 10 and 01. Detailed balance gives their probabilities.
                li=a[edges];lj=a[j];wi=li/(li+lj+mu[edges]);wj=lj/(li+lj+mu[j])
                denom=1+wi+wj
                duo=(wi*(li*r[edges]+lj*cross)+wj*(lj*r[j]+li*cross))/denom
                gain+=float(np.sum(duo-li*b[edges]-lj*b[j],dtype=np.float64))
        claimed=submission['objective_value']
        if isinstance(claimed,bool) or not isinstance(claimed,(float,int)) or not math.isfinite(claimed):raise ValueError('Expected finite average reward')
        tol=max(1e-7,1e-10*max(1,abs(gain)))
        if abs(gain-claimed)>tol:raise ValueError('Claimed average reward disagrees with the submitted policy')
        return dict(passed=True,method='infinite-horizon disjoint policy with exact one- and two-type stationary rewards',
                    variables=2*n,constraints=n,individually_feasible_cross_actions=n,checked_disjoint_cross_edges=len(edges),
                    objective_recomputed=gain,capacity_identity='Diagonal matching uses two of its own type; cross actions use only residual singletons of the disjoint submitted edges.',
                    full_domain='Every nonnegative count state, including nonoptimal stationary policies and the empty policy.')
    except (ValueError,KeyError,IndexError,TypeError,OverflowError,zlib.error) as exc:return dict(passed=False,violations=[str(exc)])

def ring_legacy_submission(data,submission):
    import json,numpy as np
    if 'ring_policy' in submission:raise ValueError('Conflicting policy fields')
    p=submission['policy']
    if p=={'after_external_event':'a_ii=floor(n_i/2); a_ij=0 for i!=j'}:action='pair_all'
    elif p=={'name':'wait'}:action='wait'
    elif isinstance(p,dict) and p.get('kind')=='immediate_self_matching':
        n=data['type_count'];groups=len(data['type_groups'])
        # Validate redundant descriptions too. An edge, disabled group or
        # nonuniform threshold would change the transition probabilities.
        if (set(p)!={'kind','type_count','group_modulus','enabled_groups','self_match_thresholds',
                     'initial_action','after_each_event','cross_edges'} or
                p['type_count']!=n or p['group_modulus']!=groups or
                p['enabled_groups']!=list(range(groups)) or p['initial_action']!='no_matches' or
                p['cross_edges']!=[]):
            raise ValueError('Incomplete or conflicting immediate self-matching policy')
        thresholds=p['self_match_thresholds']
        if not isinstance(thresholds,list) or len(thresholds)!=n or any(type(x) is not int or x!=2 for x in thresholds):
            raise ValueError('Expected a self-match threshold of two for every type')
        event=p['after_each_event']
        if (not isinstance(event,dict) or set(event)!={'diagonal','off_diagonal'} or
                type(event['off_diagonal']) is not int or event['off_diagonal']!=0 or
                event['diagonal']!='a[i,i] = floor(nu[i]/2) if self_match_thresholds[i] == 2 else 0'):
            raise ValueError('Unrecognized same-type pairing or cross-match rule')
        action='pair_all'
    else:raise ValueError('Unrecognized legacy policy. Supply ring_policy with same_type and cross_edges.')
    a,_,_,b,_=ring_arrays(data);gain=float(np.sum(a*b)) if action=='pair_all' else 0.
    return dict(ring_policy=json.dumps({'same_type':action,'cross_edges':{'encoding':'empty'}},separators=(',',':')),
                objective_value=submission.get('objective_value',submission.get('objective',gain)))

def ring_stage(data,limit):
    import math,time,numpy as np
    try:
        import highspy as api
        model=api.Highs()
    except ImportError:
        from scipy.optimize._highspy import _core as api
        model=api._Highs()
    a,mu,r,b,reward=ring_arrays(data);n=len(a);idx=np.arange(n,dtype=np.int32)
    columns=np.arange(0,2*n+1,2,dtype=np.int32);rows=np.empty(2*n,dtype=np.int32);rows[::2]=idx;rows[1::2]=(idx+1)%n
    penalty=b+np.roll(b,-1)-reward
    if np.min(penalty)<-1e-10:raise ValueError('Positive-reward graph violates the global bias inequality')
    model.setOptionValue('output_flag',False);model.setOptionValue('threads',1);model.setOptionValue('time_limit',float(limit))
    ok=api.HighsStatus.kOk
    state=model.passModel(n,n,2*n,int(api.MatrixFormat.kColwise),int(api.ObjSense.kMinimize),0.,
        penalty,np.zeros(n),np.ones(n),np.full(n,-np.inf),np.ones(n),columns,rows,np.ones(2*n),np.ones(n,dtype=np.int32))
    if state!=ok:raise RuntimeError('HiGHS could not load the original integer matching stage')
    dims=(model.getNumCol(),model.getNumRow(),model.getNumNz())
    if dims!=(n,n,2*n):raise RuntimeError('Native matrix counts differ from the submitted stage')
    if model.run()!=ok or model.getModelStatus()!=api.HighsModelStatus.kOptimal:raise RuntimeError(model.modelStatusToString(model.getModelStatus()))
    x=np.asarray(model.getSolution().col_value)
    if np.max(np.abs(x-np.rint(x)))>1e-8 or np.min(x)<-1e-8 or np.max(x+np.roll(x,1))>1+1e-8 or abs(float(penalty@x))>1e-7:
        raise ValueError('Native stage assignment violated capacity, integrality or its zero optimum')
    # Product of strictly positive next-arrival probabilities for empty-action
    # prefixes until every type has exactly one participant.
    rates=a.sum()+np.r_[0.,np.cumsum(mu[:-1])]
    logp=float(np.sum(np.log(a)-np.log(rates)))
    return dict(variables=dims[0],constraints=dims[1],matrix_nonzeros=dims[2],solver='HiGHS MILP',solver_status='optimal',
                original_action_count_with_positive_reward=2*n,singleton_state_diagonal_fixed_zero=n,
                individually_feasible_cross_actions=n,nonredundant_type_capacities=n,selected_stage_edges=int(x.sum()),
                objective=float(model.getObjectiveValue()),mip_dual_bound=float(model.getInfo().mip_dual_bound),
                ordered_history_log_probability=logp,unbounded_state_space=True,passed=True,
                scope='Native singleton-state action matrix before HiGHS presolve. Every ring edge is selectable; the two incident edges make each type capacity necessary.')

def ring_solve(data,limit=3600):
    import json,numpy as np
    a,mu,r,b,rewards=ring_arrays(data)
    if not (np.all((b>0)&(b<r/2)) and np.all(rewards<=b+np.roll(b,-1))):raise ArithmeticError('Infinite-horizon gain certificate failed')
    gain=float(np.sum(a*b,dtype=np.float64));stage=ring_stage(data,limit)
    rule=json.dumps({'same_type':'pair_all','cross_edges':{'encoding':'empty'}},separators=(',',':'))
    sol=dict(status='Optimal',objective_value=gain,lower_bound=gain,upper_bound=gain,ring_policy=rule,
             certificate=dict(singleton_bias='b_i=lambda_i*r_ii/(2*lambda_i+mu_i)',gain='sum_i lambda_i*b_i',
                bias='h(n)=sum_i(floor(n_i/2)*r_ii+(n_i mod 2)*b_i)',max_positive_edge_excess=float(np.max(rewards-b-np.roll(b,-1))),
                proof='Single-person bias increments alternate between b_i and r_ii-b_i. Each removal loses at least b_i, covering every cross reward, including zero-reward nonedges. Same-type pairs lose exactly r_ii. No-action drift equals lambda_i*b_i at counts 0 and 1 and decreases by 2*mu_i*(r_ii-b_i) or 2*mu_i*b_i for each additional two people. Summing across types bounds every nonanticipative policy over the unbounded horizon; finite-horizon integrability follows from the arrival processes. Immediate same-type pairing attains equality and has bounded post-action bias.'),
             stage_model=stage)
    if not ring_check(data,sol)['passed']:raise ArithmeticError('Full count-state policy failed independent original equations')
    return sol
