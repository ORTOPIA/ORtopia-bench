"""Complete finite-law stochastic fleet policy: transitions and Markov consistency."""
import math
from group_04_21_common import Rows, decisions, failure, number, require, solver
SOURCE_PATH = None


def fleet_parameters(d):
    import hashlib
    import numpy as np
    m=d['customer_count'];seed=d['metadata']['seed']
    if not isinstance(m,int) or m<2 or d['horizon']!=2 or d['location_count']!=2 or d['vehicle_type_count']!=2:raise ValueError('malformed fleet dimensions')
    if d['travel_time']!=[[1,2],[2,1]] or d['initial_state']!=[[[1,0],[1,0]],[[1,0],[1,0]]]:raise ValueError('unexpected initial resources or arrival times')
    if d['arrival_support']!={'encoding':'independent_all_zero_or_one_unit_per_OD_customer','probabilities':['1/2','1/2']} or d['payoffs']!={'encoding':'integer_dispatch_rewards_v1','seed':seed}:raise ValueError('incomplete demand support or payoffs')
    rng=hashlib.shake_256(('two-stage-fleet/'+str(seed)).encode()).digest(16+32*m)
    empty=1+np.frombuffer(rng[:16],dtype=np.uint8).reshape(2,2,2,2)%5
    loaded=1+np.frombuffer(rng[16:],dtype='<u2').reshape(2,2,2,2,m).astype(np.int32)%4000
    # Long outbound loads can dominate an immediate empty move but forfeit the next sale.
    for t in range(2):
        for i in range(2):loaded[t,i,1-i]+=3200 if t==0 else 400
    return empty.astype(np.int32),loaded


def decide_fleet(d):
    import itertools
    import numpy as np
    from functools import lru_cache
    empty,loaded=fleet_parameters(d);m=d['customer_count']
    @lru_cache(None)
    def choices(t,i,k,high):
        choices=[(j,-1,-int(empty[t,i,j,k])) for j in range(2)]
        if high:
            for j in range(2):
                # At most two trucks are present per origin. The best two customers
                # for each truck suffice after the other truck has used at most one.
                row=loaded[t,i,j,k];best=np.argsort(-row,kind='stable')[:2]
                choices.extend((j,int(b),int(row[b])) for b in best)
        return choices
    @lru_cache(None)
    def depot(t,i,high,types):
        best=-float('inf');action=()
        for actions in itertools.product(*(choices(t,i,k,high) for k in types)):
            jobs=[(j,b) for j,b,_ in actions if b>=0]
            if len(jobs)!=len(set(jobs)):continue
            value=sum(profit for j,b,profit in actions)
            if t==0:
                available=tuple(k for k,(j,b,p) in zip(types,actions) if i==j)
                value+=sum(depot(1,i,bit,available)[0] for bit in (0,1))/2
            if value>best:best=value;action=tuple((k,j,b) for k,(j,b,_) in zip(types,actions))
        return best,action
    E=np.zeros((6,2,2,2));L=np.zeros((6,2,2,2,m));R=np.zeros((6,2,2,2));initial=np.array(d['initial_state']);upper=0.
    for h in range(6):
        day=int(h>=2);parent=(h-2)//2;bit=h%2
        current=initial if day==0 else R[parent]
        R[h,:,:,0]=current[:,:,1]
        for i in range(2):
            active=tuple(k for k in range(2) if current[i,k,0]);val,actions=depot(day,i,bit,active)
            if day==0:upper+=val/2
            for k,j,b in actions:
                if b<0:E[h,i,j,k]=1
                else:L[h,i,j,k,b]=1
                R[h,j,k,int(i!=j)]+=1
    return E,L,R,upper


def check_customer_fleet(d,res):
    import base64,zlib,math
    import numpy as np
    empty,profit=fleet_parameters(d);m=d['customer_count'];sub=res['variables']
    if 'instance_id' in res:require(res['instance_id']==d['metadata']['instance_id'],'instance identity')
    require(sub['encoding']=='freight_history_source_column_binary64' and sub['columns']==['empty','loaded','next_state','comparison_minus_zero_plus','complete_state_equality'],'source families and indexing')
    values=np.frombuffer(zlib.decompress(base64.b64decode(sub['values'],validate=True)),dtype='<f8');tol=1e-6
    require(len(values)==48*m+146 and np.isfinite(values).all() and (values>=-tol).all() and (values<=2+tol).all() and (abs(values-np.rint(values))<tol).all(),'integer movement and arrival decision domains')
    off=0
    def consume(*shape):
        nonlocal off
        lo=off;off+=math.prod(shape);return values[lo:off].reshape(shape)
    E=consume(6,2,2,2);L=consume(6,2,2,2,m);R=consume(6,2,2,2);tag=consume(2,8,3);eq=consume(2);obj=0.;initial=np.array(d['initial_state'])
    require((tag<=1+tol).all() and (eq<=1+tol).all(),'binary domains')
    for h in range(6):
        day=int(h>=2);state=R[(h-2)//2] if day else initial
        moves=E[h]+L[h].sum(axis=3)
        require((abs(moves.sum(axis=1)-state[:,:,0])<tol).all(),'outgoing fleets')
        require((L[h].sum(axis=2)<=h%2+tol).all(),'customer-specific load limits')
        nxt=np.zeros((2,2,2));nxt[:,:,0]=state[:,:,1]
        for i in range(2):
            for j in range(2):nxt[j,:,int(i!=j)]+=moves[i,j]
        require((abs(nxt-R[h])<tol).all(),'every travel-time resource transition')
        obj+=(float((L[h]*profit[day]).sum())-float((E[h]*empty[day]).sum()))/(4 if day else 2)
    for j in range(2):
        difference=np.rint(R[0]-R[1]).ravel();expected=np.stack([difference<0,difference==0,difference>0],axis=-1)
        equal=bool(np.equal(difference,0).all());require((abs(tag[j]-expected)<tol).all() and abs(eq[j]-equal)<tol,'state-comparison indicators and AND')
        if equal:require((abs(E[2+j]-E[4+j])<tol).all() and (abs(L[2+j]-L[4+j])<tol).all(),'same observed state and demand must induce identical dispatches')
    if 'objective_value' in res:require(math.isfinite(float(res['objective_value'])) and abs(obj-float(res['objective_value']))<tol,'probability-weighted return')
    if res.get('status')=='OPTIMAL':require(abs(obj-decide_fleet(d)[3])<tol,'upper bound from resource-state enumeration')
    return {'passed':True,'objective':obj,'evidence':{'histories':6,'markov_pairs':2,'source_variables':off}}


def check(data,result,source_path=None):
    try:
        if data.get('metadata',{}).get('layout')=='shared_twoperiod_fleet':return check_customer_fleet(data,result)
        source=solver(__file__,source_path or SOURCE_PATH,pure=True)
        c=source.validate_instance(data)
        n,q,m,L=(c[k] for k in ('n','q','m','L'))
        x=decisions(result);require(isinstance(x,dict),'Expected flat decision map')
        x={k:number(v) for k,v in x.items()};expected=set();rows=Rows();blocks={};objective=[]
        def var(name,high):
            require(name in x,'Missing decision '+name);expected.add(name)
            return rows.domain(name,x[name],0,high,integer=True)
        for h in c['nodes']:
            label,period=h['label'],h['period'];signed=c['reward']['signed'][period-1]
            empty=[];loaded=[];state=[]
            for i in range(n):
                for j in range(n):
                    for k in range(q):
                        value=var(f'x_empty[{label},{i},{j},{k}]',c['fleet'][k]);empty.append(value)
                        objective.append(float(h['probability'])*float(signed[source.e_index(c,i,j,k)])*value)
            for i in range(n):
                for j in range(n):
                    for k in range(q):
                        for d in range(m):
                            value=var(f'x_loaded[{label},{i},{j},{k},{d}]',c['fleet'][k]);loaded.append(value)
                            objective.append(float(h['probability'])*float(signed[c['E']+source.l_index(c,i,j,k,d)])*value)
            for j in range(n):
                for k in range(q):
                    for offset in range(L):state.append(var(f'R_next[{label},{j},{k},{period+1+offset}]',c['fleet'][k]))
            blocks[h['id']]={'empty':empty,'loaded':loaded,'state':state}
        def current(h):return c['initial'] if h['parent']==c['root'] else blocks[h['parent']]['state']
        for h in c['nodes']:
            label=h['label'];block=blocks[h['id']];cur=current(h);observed=h['prefix'][-1]
            empty,loaded,nxt=(block[k] for k in ('empty','loaded','state'))
            for i in range(n):
                for k in range(q):
                    assigned=sum(empty[source.e_index(c,i,j,k)] for j in range(n))+sum(loaded[source.l_index(c,i,j,k,d)] for j in range(n) for d in range(m))
                    rows.eq(f'available_resource_assignment[{label},{i},{k}]',assigned,cur[source.r_index(c,i,k,0)])
            for i in range(n):
                for j in range(n):
                    for d in range(m):rows.le(f'demand[{label},{i},{j},{d}]',sum(loaded[source.l_index(c,i,j,k,d)] for k in range(q)),observed[(i*n+j)*m+d])
            for j in range(n):
                for k in range(q):
                    for offset in range(L):
                        carry=cur[source.r_index(c,j,k,offset+1)] if offset+1<L else 0
                        arrivals=sum(empty[source.e_index(c,i,j,k)]+sum(loaded[source.l_index(c,i,j,k,d)] for d in range(m)) for i in range(n) if c['tau'][i][j]==offset+1)
                        rows.eq(f'transition[{label},{j},{k},{offset}]',nxt[source.r_index(c,j,k,offset)],carry+arrivals)
        for pair_index,pair in enumerate(c['pairs']):
            label=f'p{pair_index}';left=c['by_id'][pair['left_id']];right=c['by_id'][pair['right_id']]
            lc,rc=current(left),current(right);zeros=[]
            for i in range(n):
                for k in range(q):
                    for offset in range(L):
                        tag=f"{label},{i},{k},{pair['period']+offset}"
                        minus,zero,plus=(var(f'{name}[{tag}]',1) for name in ('z_minus','z_zero','z_plus'))
                        rows.eq('state trichotomy '+tag,minus+zero+plus,1)
                        idx=source.r_index(c,i,k,offset);difference=lc[idx]-rc[idx]
                        if round(minus):rows.le('state negative '+tag,difference,-1)
                        if round(zero):rows.eq('state equal '+tag,difference,0)
                        if round(plus):rows.le('state positive '+tag,1,difference)
                        zeros.append(round(zero))
            equal=var(f'equal_complete_state[{label}]',1)
            rows.eq('complete state AND '+label,equal,int(all(zeros)))
            if round(equal):
                for family in ('empty','loaded'):
                    for idx,(a,b) in enumerate(zip(blocks[left['id']][family],blocks[right['id']][family])):rows.eq(f'Markov {family} [{label},{idx}]',a,b)
        require(set(x)==expected,'Unknown decision coordinates outside complete history/Markov index sets')
        require(len(expected)==c['counts']['variables'],'Complete variable count mismatch')
        return rows.finish(math.fsum(objective),result,formulation='full finite_joint law, all history transitions and state-dependent Markov policy equalities',variable_count=len(expected),history_nodes=len(c['nodes']),markov_pairs=len(c['pairs']))
    except Exception as exc:
        return failure(exc)
