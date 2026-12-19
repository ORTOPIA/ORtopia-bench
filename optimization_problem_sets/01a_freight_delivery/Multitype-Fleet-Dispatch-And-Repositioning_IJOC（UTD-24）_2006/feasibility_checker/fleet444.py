"""P0444 registered large-instance feasibility checks."""

import numpy as np

def layout(d,terminal=False):
    n,K,C=d['locations'],d['types'],d['customers']
    # Empty movements with positive costs and no in-horizon arrival are
    # dominated at the terminal period. Waiting consumes a truck at zero cost.
    empty=[(i,j,k,-1) for i in range(n) for j in range(n) if not terminal or i==j for k in range(K)]
    loads=[(i,j,k,c) for i in range(n) for j in range(n) if j!=i for c in range(C) for k in range(K)]
    mat=np.array(empty+loads,dtype='i4').T
    load_od=np.array([(i,j,c) for i in range(n) for j in range(n) if i!=j for c in range(C)],dtype='i4').T
    return mat,load_od

def prices(a,t,options):
    i,j,k,c=options;v=np.empty(len(i),dtype='i4');loaded=c>=0
    v[~loaded]=-a['empty_cost'][t,i[~loaded],j[~loaded],k[~loaded]]
    v[loaded]=a['loaded_profit'][t,i[loaded],j[loaded],k[loaded],c[loaded]]
    return v

def verify(d,a,s):
    n,K,T,B=d['locations'],d['types'],d['periods'],d['outcomes']
    flat=s['dispatch']
    a=dict(a)
    if flat.ndim!=1 or np.max(flat,initial=0)>a['initial'].sum():return dict(passed=False)
    if not np.isfinite(flat).all() or np.min(flat)<-1.e-5 or np.max(np.abs(flat-np.rint(flat)))>1.e-5:
        return dict(passed=False,objective=0.)
    normal,od=layout(d);final,_=layout(d,True);offset=0
    # Pipeline layer 0 is available now and layer 1 arrives the next day.
    stage=np.zeros((1,2,K,n),dtype='i4');stage[0,0]=a['initial']
    history=[];den=d['probability_denominator'];prob=np.ones(1,dtype='i8');reward=0
    for t in range(T):
        ops=final if t==T-1 else normal;i,j,k,c=ops;H=B**(t+1);count=H*len(i)
        if len(flat)<offset+count:return dict(passed=False,objective=0.)
        x=np.rint(flat[offset:offset+count].reshape(H,-1)).astype('i4');offset+=count
        stage=np.repeat(stage,B,axis=0);y=np.zeros_like(stage);y[:,0]=stage[:,1]
        source=np.zeros_like(stage[:,0])
        for h in range(len(i)):
            source[:,k[h],i[h]]+=x[:,h]
            y[:,a['travel'][i[h],j[h]]-1,k[h],j[h]]+=x[:,h]
        if not np.array_equal(source,stage[:,0]):return dict(passed=False,objective=0.)
        transport=x[:,c>=0].reshape(H,len(od[0]),K).sum(axis=2)
        cap=a['demand'][t][:,od[0],od[1],od[2]]
        if np.any(transport>cap[np.arange(H)%B]):return dict(passed=False,objective=0.)
        profit=x@prices(a,t,ops).astype('i8')
        conditional=a['probability_numerator'][t] if not t or 'transition_numerator' not in a else a['transition_numerator'][t-1,np.arange(len(prob))%B]
        prob=(prob[:,None]*conditional).ravel()
        reward+=int(prob@profit)*den**(T-1-t)
        history.append((stage,y,profit));stage=y
    if offset!=len(flat):return dict(passed=False,objective=0.)
    if 'transition_numerator' in a:
        # Each row is a complete observation history. Its predecessor fleet
        # is fixed before the next shock, so no determinization is needed.
        return dict(passed=True,objective=reward/den**T)
    # Determinize a history policy if different histories choose different
    # actions at an identical fleet state and identical observed demand.
    # Each retained action is taken from a feasible scenario policy. For
    # its dispatch all possible successor shocks appear in the next layer.
    child_values={}
    for t in range(T-1,-1,-1):
        states,future,profits=history[t]
        options={}
        for h in range(len(profits)):
            key=(states[h].tobytes(),h%B)
            val=int(profits[h])*den**(T-1-t)
            if t+1<T:val+=child_values[future[h].tobytes()]
            if key not in options or val>options[key]:options[key]=val
        child_values={}
        for (state,shock),val in options.items():
            child_values[state]=child_values.get(state,0)+int(a['probability_numerator'][t,shock])*val
    markov=next(iter(child_values.values()))
    return dict(passed=bool(markov>=reward),objective=reward/den**T,
                deterministic_markov_feasible_value=markov/den**T,objective_numerator=reward,
                exact_probability_denominator=den**T)
