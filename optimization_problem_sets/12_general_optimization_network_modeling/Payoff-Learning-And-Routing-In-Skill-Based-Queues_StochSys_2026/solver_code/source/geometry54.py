"""Integer primal/dual basis enumeration for the source's augmented network matrix."""
from functools import lru_cache
from itertools import combinations, islice
from fractions import Fraction
import math
import numpy as np


@lru_cache(maxsize=4)
def geometry(n):
    m, k = 2*n, n*n+n
    A = np.zeros((m, k), dtype=np.int64)
    for i in range(n):
        for j in range(n):
            A[i, i*n+j] = A[n+j, i*n+j] = 1
    for j in range(n):
        A[n+j, n*n+j] = 1
    it = combinations(range(k), m)
    bases, inverses = [], []
    while batch := list(islice(it, 1800)):
        cols = np.asarray(batch, dtype=np.int64)
        mats = A.T[cols].transpose(0,2,1)
        # The signed incidence matrix is totally unimodular. Classify every
        # selected minor exactly by a tree test as well as numerical inversion.
        edge_ends = [(i,n+j) for i in range(n) for j in range(n)]+[(2*n,n+j) for j in range(n)]
        def tree(row):
            parent = list(range(m+1))
            def find(x):
                while parent[x]!=x:
                    x=parent[x]
                return x
            for edge in row:
                a,b=edge_ends[edge]; a,b=find(a),find(b)
                if a==b: return False
                parent[a]=b
            return True
        ok=np.fromiter(map(tree,batch),dtype=bool)
        if not ok.any(): continue
        inv = np.rint(np.linalg.inv(mats[ok])).astype(np.int64)
        assert np.all(mats[ok]@inv == np.eye(m,dtype=np.int64))
        bases.append(cols[ok]); inverses.append(inv)
    bases, inv = np.concatenate(bases), np.concatenate(inverses)
    assert len(bases)==n**n*(n+1)**(n-1)
    return A,bases,inv


def calculate(d):
    n = d["I"]
    assert n==d["J"] and n in (2,3,4)
    l=n*n; eps=d["epsilon"]; arrivals=np.array(d["lambda"],dtype=np.int64)
    mu=np.array(d["mu"],dtype=np.int64); cap=mu-eps
    assert len(arrivals)==len(mu)==n and min(arrivals)>0 and min(mu-arrivals)>eps>0
    assert sum(cap)>sum(arrivals)>sum(cap)-min(cap)
    assert d["payoff_family"]=="independent Bernoulli" and d["compatibility"]=="complete bipartite"
    w=np.array(d["theta_numerator"]+[0]*n,dtype=np.int64); den=d["theta_denominator"]
    assert len(w)==l+n and min(w[:l])>0 and max(w[:l])<den
    A,bases, inv=geometry(n)
    rhs=np.r_[arrivals,cap]
    basic=inv@rhs
    feasible=(basic>=0).all(axis=1)
    assert (basic[feasible]>0).all()
    basic0=inv@np.r_[arrivals,mu]
    assert (basic0[(basic0>=0).all(axis=1)]>0).all()
    full=np.zeros((feasible.sum(),l+n),dtype=np.int64)
    np.put_along_axis(full,bases[feasible],basic[feasible],axis=1)
    assert np.all(full@A.T==rhs)
    dual=(w[bases][:,None,:]@inv)[:,0,:]
    reduced=dual@A-w
    df=(reduced>=0).all(axis=1)
    assert df.any() and ((reduced[df]==0).sum(axis=1)==2*n).all()
    score=full@w
    winner=int(np.argmax(score)); optimum=int(score[winner]); opt=full[winner]
    assert (score==optimum).sum()==1
    y=dual[df][np.argmin(dual[df]@rhs)]
    assert int(y@rhs)==optimum and min(y@A-w)>=0
    X=full[:,:l]
    loads=X.reshape((-1,n,n)).sum(axis=1)
    least=int(X[X>0].min())
    assert loads.min()>0 and (loads<mu).all()
    # An exact conservative upper bound: -log(r/mu)>=1-r/mu;
    # sqrt(g^2+9rm log^2)<=g+3 sqrt(rm)|log| and sqrt(rm)<=mu.
    # Thus (35) <= [3(r+mu)+6mu]/(2g^2)+1/(g |log|) <= 7mu/g^2.
    bound=max(Fraction(7*int(mu[j]),int(mu[j]-v)**2) for j in range(n) for v in set(loads[:,j]))
    assert d["alpha"]>=max(1,bound) and d["beta"]>1 and d["H0"]>=max(Fraction(4,least),1)
    assert np.all(X.sum(axis=0)>0)
    return A,X,{"candidate_subsets":math.comb(l+n,2*n),"bases":len(bases),"actions":len(X),
        "dual_basic_feasible":int(df.sum()),"all_primal_and_dual_bfs_nondegenerate":True,
        "nonsingular_feasible_bases_at_epsilon_zero":int(((basic0>=0).all(axis=1)).sum()),
        "optimal_action_index_zero_based":winner, "optimal_flow":opt[:l].tolist(),"optimal_slack":opt[l:].tolist(),
        "dual_numerator":y.tolist(), "dual_denominator":den, "objective_rate":str(Fraction(optimum,den)),
        "runner_up_gap":str(Fraction(optimum-int(np.partition(score,-2)[-2]),den)),"x_min":least,
        "min_server_rates_across_actions":loads.min(axis=0).tolist(),"max_server_rates_across_actions":loads.max(axis=0).tolist(),
        "sufficient_upper_bound_eq35":str(bound), "sufficient_lower_bound_printed_eq12_all_bases":int(min(mu-arrivals)),
        "rhs_eq37":str(Fraction(int(((y@A-w)[:l]*np.tile(cap,n)).sum()+y[n:]@cap)*len(X),den)),
        "demands":arrivals.tolist(),"caps":cap.tolist()}



from fractions import Fraction as F

def star_inputs(d):
    import numpy as np
    j=d['J']; p=d['server_profile']
    if (d['I']!=1 or type(j) is not int or not 3<=j<2**30 or p['encoding']!='one_class_capacity_v1'
            or d['compatibility']!='complete bipartite' or d['payoff_family']!='independent Bernoulli'):
        raise ValueError('Invalid single-class network')
    unit=p['rate_denominator'];large=p['hub_units'];base=p['ordinary_units'];r=p['reward_rotation'];slack=p['unused_units']
    if not (type(unit) is int and unit>0 and type(base) is int and type(slack) is int and 0<slack<base
            and len(large)<j and all(type(v) is int and v>=base for v in large) and 0<=r<j):
        raise ValueError('Invalid capacities')
    caps=np.full(j,base,dtype='<u4')
    caps[:len(large)]=large
    total=int(caps.sum(dtype=np.int64))
    if total*(j+1)>=2**52:raise ValueError('Scale exceeds the exactly verifiable native objective')
    lam=F(total-slack,unit);eps=F(d['epsilon'])
    if list(map(F,d['lambda']))!=[lam] or not 0<eps*j<F(base-slack,unit):raise ValueError('Invalid queue slack')
    mu_max=F(int(caps.max()),unit)+eps
    if not (F(d['alpha'])>=max(1,7*mu_max/eps**2) and d['beta']>1 and F(d['H0'])>=max(1,F(4*unit,base-slack))):
        raise ValueError('Invalid episode bounds')
    ranks=(np.arange(j,dtype=np.int64)+r)%j+1
    return caps,ranks,unit,slack,lam,eps

def packed_flows(units,denominator):
    import zlib,base64
    return dict(encoding='u32le_zlib',length=len(units),denominator=denominator,
                numerators=base64.b64encode(zlib.compress(units.astype('<u4',copy=False).tobytes())).decode('ascii'))

def read_flows(v,cnt,den):
    import numpy as np,zlib,base64
    if (not isinstance(v,dict) or set(v)!={'encoding','length','denominator','numerators'} or v['encoding']!='u32le_zlib'
            or type(v['length']) is not int or type(v['denominator']) is not int or v['length']!=cnt or v['denominator']!=den):
        raise ValueError('Invalid routed flow encoding')
    decoder=zlib.decompressobj()
    raw=decoder.decompress(base64.b64decode(v['numerators'],validate=True),cnt*4+1)
    if not decoder.eof or decoder.unused_data or len(raw)!=4*cnt:raise ValueError('Incomplete routing vector')
    return np.frombuffer(raw,dtype='<u4')

def star_trace(d,caps,ranks,unit,unused,lam,eps,mode):
    """Exact lazy routing on the first source UCB episode and adaptive FCFS."""
    import bisect,heapq,math,random
    from collections import Counter,defaultdict,deque
    import numpy as np
    j=len(caps);den=int(caps.sum());cum=np.cumsum(caps,dtype=np.int64)
    # All BFS contain every line plus a single server slack. Sorted basis
    # order starts with slack at server zero. Up to time 40 the original
    # episode cannot end (checked below); all its initial UCB scores tie.
    initial=0; cutoff=40.
    if float(d['alpha'])*math.log(2*j)**d['beta']<=cutoff:raise ValueError('First episode too short')
    if mode=='original':
        from source_policy54 import stream
        rng={k:stream(d['seed'],0,k) for k in ('arrival','service','route','reward')}
    else:
        rng={k:random.Random(f"{d['seed']}:{k}") for k in ('arrival','service','route','reward')}
    def exponential(tag,rate):
        if mode=='adaptive':return rng[tag].expovariate(float(rate))
        u=rng[tag].random()
        while not u:u=rng[tag].random()
        return -math.log1p(-u)/float(rate)
    def server(u,slack_index):
        # Integer cumulative thresholds for exploitation and exploration.
        pos=int(cum[slack_index])-unused if slack_index is not None else den
        if slack_index is not None and u>=pos:u+=unused
        return int(np.searchsorted(cum,u,side='right'))
    assigned=Counter();done=Counter();reward=Counter();queued=Counter();total_arrived=0
    events=[(exponential('arrival',lam),0,-1)]
    while events and events[0][0]<=cutoff:
        t,kind,k=heapq.heappop(events)
        if kind==0:
            total_arrived+=1
            if mode=='adaptive':
                explore=rng['route'].random()<1/(1+t)
                size=den if explore else den-unused
                index=server(int(rng['route'].random()*size),None if explore else initial)
            else:index=server(rng['route'].randrange(den-unused),initial)
            assigned[index]+=1;queued[index]+=1
            if queued[index]==1:
                heapq.heappush(events,(t+exponential('service',F(int(caps[index]),unit)+eps),1,index))
            heapq.heappush(events,(t+exponential('arrival',lam),0,-1))
        else:
            queued[k]-=1;done[k]+=1
            pr=F(int(ranks[k]),j+1)
            if mode=='original':win=rng['reward'].randrange(pr.denominator)<pr.numerator
            else:win=rng['reward'].randrange(j+1)<int(ranks[k])
            reward[k]+=int(win)
            if queued[k]:heapq.heappush(events,(t+exponential('service',F(int(caps[k]),unit)+eps),1,k))
        # No completion on at least one line implies the adaptive learner is
        # still at level zero. Never read the reward parameters for routing.
        if len(done)==j:raise ValueError('Need full level update for this sampled horizon')
    compact=lambda a:{str(k):v for k,v in sorted(a.items()) if v}
    return dict(time=40,arrivals=total_arrived,first_assignments=compact(assigned),
                completions=compact(done),payoff=compact(reward),in_system=compact(queued),episode_or_level=1 if mode=='original' else 0)

def solve_star(d,limit):
    import time,math
    import numpy as np
    import gurobipy as gp
    from gurobipy import GRB
    started=time.monotonic()
    caps,ranks,unit,unused,lam,eps=star_inputs(d);j=len(caps)
    worst=int(np.argmin(ranks));rhs=int(caps.sum())-unused
    # Original auxiliary LP, in exact common units. Every routing rate has a
    # distinct objective weight and competes for the same arriving demand.
    ind=np.empty(2*j,dtype=np.int32);ind[::2]=0;ind[1::2]=np.arange(1,j+1,dtype=np.int32)
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=j,numconstrs=j+1,modelsense=GRB.MAXIMIZE,obj=ranks.astype(float),
                rhs=np.r_[rhs,caps].astype(float),sense=np.asarray([b'=']+[b'<']*j,dtype='S1'),
                constr_csc=(np.ones(2*j),ind,np.arange(0,2*j+1,2,dtype=np.int32))) as model:
            # All rate columns and exactly one capacity slack form the
            # nondegenerate basis for the worst-reward slack allocation.
            cb=np.full(j+1,-1,dtype=np.int32);cb[worst+1]=0
            model.setAttr('VBasis',np.zeros(j,dtype=np.int32));model.setAttr('CBasis',cb)
            model.Params.Method=0;model.Params.Presolve=0
            model.Params.TimeLimit=max(.001,limit-(time.monotonic()-started));model.optimize()
            assert model.Status==GRB.OPTIMAL and model.SolCount
            raw=np.array(model.getAttr('X'),dtype=float)
            flow=np.rint(raw).astype('<u4')
            assert np.max(abs(raw-flow))<=1e-6 and np.all(flow<=caps) and int(flow.sum())==rhs
            numer=int(flow.astype(np.int64)@ranks)
            bound=int(caps.astype(np.int64)@ranks)-unused*int(ranks.min())
            assert numer==bound and abs(model.ObjVal-numer)<1e-3
            stats=dict(variables=model.NumVars,constraints=model.NumConstrs,nonzeros=model.NumNZs,
                       raw_status=model.Status,native_runtime=model.Runtime,iterations=model.IterCount)
    exact=F(numer,unit*(j+1))
    backlog=F(int(caps.sum())-int(caps[worst]),unit)/eps+F(int(caps[worst])-unused,unit)/(eps+F(unused,unit))
    return dict(instance_id=d['instance_id'],size=d['size'],status='optimal_long_run_rate',objective_value=float(exact),
           exact_long_run_expected_reward_rate=str(exact),runtime_seconds=time.monotonic()-started,
           original_algorithm_1=dict(long_run_expected_rate=str(exact),time_40_sample=star_trace(d,caps,ranks,unit,unused,lam,eps,'original'),
              uniform_queue_exponential_moment=True,literal_7_and_all_time_8='not certified for UCB with reallocation'),
           attaining_admissible_online_policy=dict(name='adaptive FCFS with fixed initial assignments and vanishing exploration',
              true_payoffs_hidden_from_policy=True,time_40_sample=star_trace(d,caps,ranks,unit,unused,lam,eps,'adaptive'),
              limiting_routing_probabilities=packed_flows(flow,rhs),constraint_7_limit_by_type=[str(backlog)],
              constraint_8='all real t>=0 via the predictable assignment intensity cap',
              rule='Explore capacity-proportional routes with probability 1/(1+t); otherwise use the empirical best basis. A basis allocates the single residual slack to its corresponding server; ties use the first eligible basis.'),
           auxiliary_lp=dict(optimal_flow=packed_flows(flow,unit),optimal_slack_server=worst,objective_rate=str(exact),optimizer_model=stats),
           native_optimize_calls=1)


