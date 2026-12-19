"""P0436 registered large-instance feasibility checks."""

import numpy as np

def history(d, a):
    """Each decision row has exactly one predecessor for energy and generation."""
    T = d['horizon']
    nodes = [(0, -1, -1, 1.)]
    row_at = {}
    time, previous, weights, faults = [], [], [], []
    for h, (start, event, parent, reach) in enumerate(nodes):
        delay = d['delays'][event] if event >= 0 else 0
        for t in range(start, T):
            old = -1 if t == 0 else row_at[parent if t == start else h, t-1]
            row_at[h, t] = len(time)
            time.append(t)
            previous.append(old)
            weights.append(reach * a['wait'][max(0, t-start-delay):].sum())
            faults.append(event if event >= 0 and t <= start+delay else -1)
        for gap, pgap in enumerate(a['wait'], 1):
            when = start+delay+gap
            if when >= T:
                break
            for e, prob in enumerate(a['event']):
                nodes.append((when, e, h, reach*pgap*prob))
    return nodes, row_at, *(np.asarray(v) for v in (time, previous, weights, faults))

def availability(d, a, faults):
    online_g = np.ones((len(faults), len(a['pcap'])), dtype=bool)
    online_l = np.ones((len(faults), len(a['rating'])), dtype=bool)
    for e, (kind, i) in enumerate(zip(d['fault_kind'], d['fault_index'])):
        (online_l if kind == 'line' else online_g)[faults == e, i] = False
    return online_g, online_l

def verify(d,a,s):
    nodes,where,t,prev,_,faults=history(d,a)
    K=len(t);n=d['buses']
    u,pg,qg,p,q,v,w,y,zp,zq=(np.asarray(s[key]) for key in ('u','pg','qg','p','q','v','w','y','zp','zq'))
    errors=[]
    def maximum(value):return float(np.max(value,initial=0.))
    def interval(value,lo,hi):errors.extend([maximum(lo-value),maximum(value-hi)])
    def equal(value):errors.append(maximum(abs(value)))
    g_on,l_on=availability(d,a,faults)
    interval(pg,0,g_on*a['pcap']);interval(qg,-(g_on*a['qcap']),g_on*a['qcap'])
    interval(u,0,a['ucap']);interval(v,a['vlow'],a['vhigh']);interval(w,0,a['energy'])
    last=np.maximum(prev,0)
    delta=(pg-pg[last])[prev>=0]
    off=~g_on[prev>=0]
    interval(delta,-a['ramp_dn']-d['big_m']*off,a['ramp_up']+d['big_m']*off)
    equal(w - np.where(prev[:,None]>=0,w[last],a['initial']) + y*d['period_hours'])
    errors.append(maximum(np.hypot(zp,zq)-u))
    errors.append(maximum(zp-np.minimum(y*a['discharge'],y/a['charge'])))
    errors.append(maximum(np.hypot(p,q)-l_on*a['rating']))
    drop=v[:,a['child']]-v[:,a['parent']]+2*(p*a['res']+q*a['react'])
    errors.append(maximum(abs(drop) - d['big_m']*(~l_on)))
    stage=pg@a['c1']+(pg**2)@a['c2']
    for gen,bat,flow,pos,neg,dem in ((pg,zp,p,'plusp','minusp','dp'),(qg,zq,q,'plusq','minusq','dq')):
        plus,minus=np.asarray(s[pos]),np.asarray(s[neg])
        errors.extend((maximum(-plus),maximum(-minus)))
        stage+=d['imbalance_penalty']*(plus+minus).sum(axis=1)
        for k in range(K):
            injected=np.bincount(a['generator_bus'],weights=gen[k],minlength=n)
            injected+=np.bincount(a['battery_bus'],weights=bat[k],minlength=n)
            outgoing=np.bincount(a['parent'],weights=flow[k],minlength=n)-np.bincount(a['child'],weights=flow[k],minlength=n)
            equal(injected+plus[k]-minus[k]-a[dem][t[k]]-outgoing)
    # Evaluate the defining nested expectation, instead of reusing stage weights.
    T=d['horizon'];children={(parent,start,event):i for i,(start,event,parent,_) in enumerate(nodes) if parent>=0}
    future={}
    for i in reversed(range(len(nodes))):
        start,event,_,_=nodes[i];delay=d['delays'][event] if event>=0 else 0
        cost=0.
        for gap,prob in enumerate(a['wait'],1):
            nxt=start+delay+gap
            subtotal=sum(stage[where[i,date]] for date in range(start,min(nxt,T)))
            if nxt<T:subtotal+=sum(p0*future[children[i,nxt,e]] for e,p0 in enumerate(a['event']))
            cost+=prob*subtotal
        future[i]=cost
    objective=float(a['invest']@u+future[0])
    violation=max(errors)
    finite=all(np.all(np.isfinite(s[key])) for key in s)
    return dict(passed=bool(finite and violation<=2e-5),objective=objective,max_violation=violation,
                history_nodes=len(nodes),history_periods=K,investment=float(a['invest']@u))

def local_policy_limit(d,a):
    # Constant output when available; dropping on a fault and ramping back from zero.
    return np.min(np.stack((a['pcap'],a['ramp_up'],a['dp'][:,a['generator_bus']].min(axis=0))),axis=0)

def policy_cost(d,a,power):
    """Outward-rounded upper bound; all weights are normalized positive probabilities."""
    from fractions import Fraction
    if np.shape(power)!=a['pcap'].shape or not np.all(np.isfinite(power)) or np.any(power<0) or np.any(power>local_policy_limit(d,a)):
        raise ValueError('Invalid constant local dispatch')
    # The paper admits any nonnegative load mismatch. At a tripped generator pg=0.
    # V=1, zero branch/battery flows and constant battery energy satisfy all other rows.
    if np.any(a['pcap']>d['big_m']+a['ramp_dn']) or np.any(a['vlow']>1) or np.any(a['vhigh']<1):
        raise ValueError('Static policy not admissible for these generator/voltage bounds')
    Q=Fraction.from_float
    wait=[Q(float(x)) for x in a['wait']];events=[Q(float(x)) for x in a['event']]
    if sum(wait)!=1 or sum(events)!=1:raise ValueError('Non-normalized physical probabilities')
    T=d['horizon'];pen=Q(d['imbalance_penalty'])
    penalties=[pen*sum(Q(float(x)) for x in np.r_[a['dp'][t],a['dq'][t]]) for t in range(T)]
    delta=[(Q(float(c1))-pen)*Q(float(x))+Q(float(c2))*Q(float(x))**2
           for c1,c2,x in zip(a['c1'],a['c2'],power)]
    total_delta=sum(delta);future={}
    for start in reversed(range(T)):
        for event in range(-1,len(events)):
            delay=0 if event<0 else d['delays'][event]
            unit=(d['fault_index'][event] if event>=0 and d['fault_kind'][event]=='generator' else None)
            val=Fraction()
            for gap,mass in enumerate(wait,1):
                nxt=start+delay+gap
                subtotal=sum(penalties[t]+total_delta-(delta[unit] if unit is not None and t<=start+delay else 0)
                             for t in range(start,min(nxt,T)))
                if nxt<T:subtotal+=sum(q*future[nxt,j] for j,q in enumerate(events))
                val+=mass*subtotal
            future[start,event]=val
    return future[0,-1]

def replay_budget(root,d,a,solution):
    if solution is None:return dict(passed=True,objective=None,lower_bound=0,upper_bound=None,lower_source='All resource, generation and mismatch costs are nonnegative.')
    from fractions import Fraction
    exact=policy_cost(d,a,solution['local_dispatch'])
    hi=float(exact)
    if Fraction(hi)<exact:hi=float(np.nextafter(hi,np.inf))
    return dict(passed=True,objective=hi,upper_bound=hi,lower_bound=0,upper_source='Exact nested expected cost of a feasible zero-flow policy.',
                lower_source='Nonnegative physical costs in every history.',exact_policy_cost=str(exact))
