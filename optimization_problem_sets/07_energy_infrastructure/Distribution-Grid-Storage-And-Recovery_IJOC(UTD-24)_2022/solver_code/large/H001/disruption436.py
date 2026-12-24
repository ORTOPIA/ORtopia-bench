"""Finite extensive form of the nested disruption-aware distribution OPF (1)–(2)."""
import numpy as np
from scipy import sparse
from core import csc_model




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


def structure(d, a):
    nodes, _, t, _, w, faults = history(d,a)
    n = d['buses']
    coloc = a['battery_bus'][n:]
    pairs = np.arange(n, len(a['battery_bus']))
    return dict(radial_feeder=bool(np.all(a['parent'] < a['child']) and np.array_equal(a['child'], np.arange(1,n))),
                unique_storage_sites=len(np.unique(a['battery_bus'])) == n,
                colocated_storage_has_distinct_efficiencies_and_unit_costs=bool(len(pairs) and
                    all(np.all(a[field][coloc] != a[field][pairs]) for field in ('charge','discharge','invest'))),
                generator_free_load_buses=len(a['pcap']) < n,
                internal_disruptions_and_recovery=bool(np.all(np.isin([0,1,2], faults)) and
                    any(p>0 for _,_,p,_ in nodes) and np.all(w>0)),
                complete_history_occupancy=bool(np.allclose(np.bincount(t, weights=w), 1.)),
                positive_loss_penalty_exceeds_local_generation_cost=bool(np.all(a['c1']<d['imbalance_penalty'])),
                strict_efficiency_kink=bool(np.all(a['discharge'] < 1/a['charge'])),
                nonconstant_real_reactive_load=bool(np.all(np.ptp(a['dp'],axis=0)>0) and np.all(np.ptp(a['dq'],axis=0)>0)))


def linear(d, a):
    _, _, t, prev, weight, faults = history(d,a)
    g_on,l_on = availability(d,a,faults)
    K,n,ng,nb,ne = len(t),d['buses'],len(a['pcap']),len(a['energy']),len(a['rating'])
    J,lower,upper,obj = {},[],[],[]
    cols=0
    def var(name,shape,lb,ub,cost=0.):
        nonlocal cols
        count=int(np.prod(shape))
        block=np.arange(cols,cols+count,dtype='i4').reshape(shape)
        J[name]=block;cols+=count
        for dest,val in ((lower,lb),(upper,ub),(obj,cost)):
            dest.append(np.broadcast_to(val,shape).ravel())
        return block
    u=var('u',(nb,),0,a['ucap'],a['invest'])
    pg=var('pg',(K,ng),0,g_on*a['pcap'],weight[:,None]*a['c1'])
    qg=var('qg',(K,ng),-(g_on*a['qcap']),g_on*a['qcap'])
    p=var('p',(K,ne),-(l_on*a['rating']),l_on*a['rating'])
    q=var('q',(K,ne),-(l_on*a['rating']),l_on*a['rating'])
    v=var('v',(K,n),a['vlow'],a['vhigh'])
    w=var('w',(K,nb),0,a['energy'])
    y=var('y',(K,nb),-np.inf,np.inf)
    zp=var('zp',(K,nb),-np.inf,np.inf)
    zq=var('zq',(K,nb),-np.inf,np.inf)
    plusp, minusp, plusq, minusq=(var(key,(K,n),0,np.inf,weight[:,None]*d['imbalance_penalty'])
                                    for key in ('plusp','minusp','plusq','minusq'))
    rr=[];cc=[];vv=[];senses=[];rhs=[];nrow=0
    def block(shape,sign,b):
        nonlocal nrow
        count=int(np.prod(shape)); ids=np.arange(nrow,nrow+count,dtype='i4').reshape(shape);nrow+=count
        senses.append(np.full(count,sign));rhs.append(np.broadcast_to(b,shape).ravel());return ids
    def term(row,col,val):
        row,col,val=np.broadcast_arrays(row,col,val)
        rr.append(row.ravel());cc.append(col.ravel());vv.append(val.ravel())
    for gen,bat,flow,plus,minus,demand in ((pg,zp,p,plusp,minusp,a['dp']),(qg,zq,q,plusq,minusq,a['dq'])):
        r=block((K,n),b'=',demand[t])
        term(r[:,a['generator_bus']],gen,1);term(r[:,a['battery_bus']],bat,1)
        term(r,plus,1);term(r,minus,-1)
        term(r[:,a['parent']],flow,-1);term(r[:,a['child']],flow,1)
    k,e=np.nonzero(l_on)
    r=block((len(e),),b'=',0)
    term(r,v[k,a['child'][e]],1);term(r,v[k,a['parent'][e]],-1)
    term(r,p[k,e],2*a['res'][e]);term(r,q[k,e],2*a['react'][e])
    k,g=np.nonzero(g_on & (prev[:,None]>=0))
    for sign,rate in ((1,a['ramp_up']),(-1,a['ramp_dn'])):
        r=block((len(g),),b'<',rate[g]);term(r,pg[k,g],sign);term(r,pg[prev[k],g],-sign)
    r=block((K,nb),b'=',np.where(prev[:,None]<0,a['initial'],0))
    term(r,w,1);term(r,y,d['period_hours']);term(r[prev>=0],w[prev[prev>=0]],-1)
    for slope in (a['discharge'],1/a['charge']):
        r=block((K,nb),b'<',0);term(r,zp,1);term(r,y,-slope)
    A=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(nrow,cols)).tocsc()
    costs=np.concatenate(obj)
    quad_weights=(weight[:,None]*a['c2']).ravel()
    return A,costs,np.concatenate(senses),np.concatenate(rhs),np.concatenate(lower),np.concatenate(upper),J,quad_weights,l_on


def build(env,d,a):
    A,c,sign,b,lo,hi,J,quadratic,online=linear(d,a)
    pg=J['pg'].ravel()
    model=csc_model(env,A,c,sign,b,np.full(c.shape,b'C'),ub=hi,lb=lo,qobj=(quadratic,(pg,pg)))
    variables=model.getVars()
    for k,e in zip(*np.nonzero(online)):
        p,q=variables[J['p'][k,e]], variables[J['q'][k,e]]
        model.addQConstr(p*p+q*q <= float(a['rating'][e]**2))
    radius=[variables[i] for i in J['u']]
    for pk,qk in zip(J['zp'],J['zq']):
        for i,j,u in zip(pk,qk,radius):
            p,q=variables[i],variables[j]
            model.addQConstr(p*p+q*q <= u*u)
    model.Params.NonConvex=0
    model.Params.BarQCPConvTol=1e-8
    model.Params.Presolve=0
    model.Params.Aggregate=0
    model.Params.ScaleFlag=2
    model.Params.BarHomogeneous=1
    model.update()
    def decode(x):return {name:x[idx] for name,idx in J.items()}
    return model,None,decode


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


def budget_search(d,a,root,model):
    from core import save
    import time
    # A compact physical policy survives a barrier exit or a Linux deadline.
    model.Params.TimeLimit=2100
    rng=np.random.default_rng(436)
    ceiling=local_policy_limit(d,a);incumbent=None;best=None
    def inspect(power):
        nonlocal incumbent,best
        cert=replay_budget(root,d,a,dict(local_dispatch=power))
        if best is None or cert['upper_bound']<best:
            with (root/'budget-checkpoint.pending').open('wb') as out:
                np.savez(out,__objective__=cert['objective'],local_dispatch=power)
            (root/'budget-checkpoint.pending').replace(root/'budget-checkpoint.npz')
            incumbent=power.copy();best=cert['upper_bound']
    def run(phase):
        if phase=='before':
            inspect(ceiling*.25)
            return
        step=0
        while True:
            # Improve local policies for the original network, preserving individual ramp feasibility.
            candidate=incumbent.copy()
            chosen=rng.choice(len(candidate),min(12,len(candidate)),replace=False)
            candidate[chosen]=incumbent[chosen]+(ceiling[chosen]-incumbent[chosen])*rng.uniform(.2,1.,len(chosen))
            inspect(candidate);step+=1
            if step%10==0:
                save(root/'algorithm-progress.json',dict(iterations=step,upper_bound=best,lower_bound=0,at_monotonic=time.monotonic()))
    return run
