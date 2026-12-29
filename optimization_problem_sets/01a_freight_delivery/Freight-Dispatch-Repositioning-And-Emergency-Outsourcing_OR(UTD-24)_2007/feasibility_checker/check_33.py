"""Pure mathematical solution checks. No optimizer, reference answer, or trusted result flags.
Selected validation/residual functions retained from the reviewed solver.
Source SHA256: 465c50fb40e3caf053c34c85661804c5a657c40d47ce9ff221c21e8e05cea196
"""
import math
import itertools
import json
import sys
from decimal import Decimal, localcontext
from fractions import Fraction
from types import SimpleNamespace
def field(data, path):
    value = data
    for key in path.split('.'):
        if not isinstance(value, dict) or key not in value:
            raise ValueError('Missing required field: ' + path)
        value = value[key]
    return value

def integer(value, path, minimum=None):
    if type(value) is not int or (minimum is not None and value < minimum):
        raise ValueError('%s must be a JSON integer%s' %
                         (path, '' if minimum is None else ' >= ' + str(minimum)))
    return value

def finite(value, path):
    if type(value) not in (int, float):
        raise ValueError(path + ' must be a finite JSON number')
    try:
        valid = math.isfinite(value)
    except OverflowError:
        valid = False
    if not valid:
        raise ValueError(path + ' must be finite and representable by Gurobi')
    return value

def tensor(value, shape, path, leaf):
    if not shape:
        leaf(value, path)
        return
    if not isinstance(value, list) or len(value) != shape[0]:
        raise ValueError('%s must be an array of length %d' % (path, shape[0]))
    for k, item in enumerate(value):
        tensor(item, shape[1:], '%s[%d]' % (path, k), leaf)

def validate(data):
    if not isinstance(data, dict):
        raise ValueError('Instance must be a JSON object')
    for name in ('instance_id', 'size', 'generator'):
        if not isinstance(field(data, 'metadata.' + name), str):
            raise ValueError('metadata.' + name + ' must be a string')
    if field(data, 'metadata.size') not in ('small', 'medium', 'large'):
        raise ValueError('metadata.size must be small, medium, or large')
    integer(field(data, 'metadata.scale'), 'metadata.scale', 1)
    integer(field(data, 'metadata.seed'), 'metadata.seed')
    T = integer(field(data, 'horizon'), 'horizon', 1)
    L = integer(field(data, 'load_type_count'), 'load_type_count', 0)
    R = integer(field(data, 'fleet_size'), 'fleet_size', 0)
    loc = field(data, 'locations')
    if not isinstance(loc, list) or not loc or any(type(s) is not str or not s for s in loc):
        raise ValueError('locations must be a nonempty array of nonempty strings')
    if len(set(loc)) != len(loc):
        raise ValueError('locations contains duplicate identifiers')
    n = len(loc)
    state = field(data, 'initial_state')
    tensor(state, [n], 'initial_state', lambda v, p: integer(v, p, 0))
    if sum(state) != R:
        raise ValueError('initial_state must sum exactly to fleet_size')
    if 'runtime' in data:
        if not isinstance(data['runtime'], dict):
            raise ValueError('runtime must be an object')
        if 'current_state' in data['runtime']:
            supplied = field(data, 'runtime.current_state')
            tensor(supplied, [n], 'runtime.current_state', lambda v, p: integer(v, p, 0))
            if supplied != state:
                raise ValueError('External runtime.current_state, if supplied, must equal initial_state; it cannot override the sequential recursion')
    c = field(data, 'dispatch_costs')
    d = field(data, 'load_realizations')

    def cost(v, p):
        if v != '+infinity':
            finite(v, p)

    def demand(v, p):
        if v != '+infinity':
            integer(v, p, 0)

    tensor(c, [T, n, n, L + 1], 'dispatch_costs', cost)
    tensor(d, [T, n, n, L + 1], 'load_realizations', demand)
    incompatible = []
    for l in range(L + 1):
        markers = 0
        for t in range(T):
            for i in range(n):
                for j in range(n):
                    if c[t][i][j][l] == '+infinity':
                        markers += 1
                    if l == 0 and d[t][i][j][l] != '+infinity':
                        raise ValueError('load_realizations[%d][%d][%d][0] must be "+infinity"' % (t, i, j))
                    if l > 0 and d[t][i][j][l] == '+infinity':
                        raise ValueError('Loaded-mode availability must be a nonnegative integer')
        if markers:
            if l == 0:
                raise ValueError('Empty-mode dispatch costs must be finite')
            if markers != T * n * n:
                raise ValueError('Incompatibility must cover every period and ordered pair of mode %d' % l)
            incompatible.append(l)
    slopes = field(data, 'policy.continuation_slopes')
    terminal = field(data, 'policy.terminal_slopes')
    tensor(slopes, [T - 1, n, R], 'policy.continuation_slopes', finite)
    tensor(terminal, [n, R], 'policy.terminal_slopes', finite)
    blocks = slopes + [terminal]
    for t, block in enumerate(blocks):
        for j, row in enumerate(block):
            if any(row[q] > row[q + 1] for q in range(R - 1)):
                raise ValueError('Continuation slopes must be nondecreasing: stage %d, location %d' % (t + 1, j))
            prefix = 0
            for v in row:
                prefix += v
                finite(prefix, 'Continuation prefix sum at stage %d location %d' % (t + 1, j))
    if incompatible:
        raise ValueError('Unsupported extended-cost branch: dispatch_costs uses +infinity for modes %s. The source does not specify zero-times-infinity evaluation. No infinite coefficient, big-M substitution, variable deletion, or x=0 repair is permitted.' % incompatible)
    return T, n, L, R, loc, state, c, d, blocks

def integer_solution(values, label):
    result = []
    for value in values:
        rounded = round(value)
        if abs(value - rounded) > 1e-6 or rounded < 0:
            raise ValueError('Cannot propagate nonintegral or negative incumbent: ' + label)
        result.append(int(rounded))
    return result

def rational_objective(dims, t, xi, zi):
    T, n, L, R, loc, state, costs, loads, slopes = dims
    total = Fraction(0)
    for i in range(n):
        for j in range(n):
            for l in range(L + 1):
                total += Fraction(str(costs[t][i][j][l])) * xi[i][j][l]
    for j in range(n):
        for q in range(R):
            total += Fraction(str(slopes[t][j][q])) * zi[j][q]
    return total

def verify_solution(dims, t, current, solution, optimal):
    T, n, L, R, loc, initial, costs, loads, slopes = dims
    xi = [[integer_solution(solution['x'][i][j], 'x') for j in range(n)] for i in range(n)]
    ri = integer_solution(solution['r_next'], 'r_next')
    zi = [integer_solution(row, 'z') for row in solution['z']]
    for i in range(n):
        if sum(sum(row) for row in xi[i]) != current[i]:
            raise ValueError('Independent check failed: eq12')
    for j in range(n):
        if sum(xi[i][j][l] for i in range(n) for l in range(L + 1)) != ri[j]:
            raise ValueError('Independent check failed: eq13')
        if sum(zi[j]) != ri[j] or any(v > 1 for v in zi[j]):
            raise ValueError('Independent check failed: eq14/eq16')
    for i in range(n):
        for j in range(n):
            for l in range(1, L + 1):
                if xi[i][j][l] > loads[t][i][j][l]:
                    raise ValueError('Independent check failed: eq15')
    if sum(ri) != R:
        raise ValueError('Independent check failed: fleet conservation')
    embedded = sum(Fraction(str(slopes[t][j][q])) * zi[j][q] for j in range(n) for q in range(R))
    prefix = sum(Fraction(str(v)) for j in range(n) for v in slopes[t][j][:ri[j]])
    tolerance = 1e-7 * max(1.0, abs(solution['stage_objective']))
    residual = float(embedded - prefix)
    if optimal and abs(residual) > tolerance:
        raise ValueError('Optimal incumbent fails continuation prefix-sum identity')
    exact_obj = rational_objective(dims, t, xi, zi)
    if abs(float(exact_obj) - solution['stage_objective']) > tolerance:
        raise ValueError('Independent stage objective check failed')
    return ri, xi, zi, {'integer_rows_checked': True, 'fleet_conserved': True,
                       'continuation_identity_residual': residual,
                       'continuation_identity_exact': embedded == prefix,
                       'objective_comparison_tolerance': tolerance,
                       'exact_decimal_objective': str(exact_obj)}

def _need(condition, message):
    if not condition: raise ValueError(message)

def _number(value):
    _need(type(value) in (int,float,Decimal) and math.isfinite(value), 'expected finite number')
    return float(value)

def _equal(left,right,label,atol=1e-6,rtol=1e-9):
    a,b=_number(left),_number(right)
    _need(abs(a-b)<=atol+rtol*max(1.,abs(a),abs(b)),label+' mismatch')

def _decimalize(value):
    if isinstance(value,dict):return {k:_decimalize(v) for k,v in value.items()}
    if isinstance(value,list):return [_decimalize(v) for v in value]
    if isinstance(value,float):
        _need(math.isfinite(value),'nonfinite input');return Decimal(str(value))
    return value

class _StageImprovement(ValueError):
    pass

def check(data,result,source_path=None):
    try:
        _need(isinstance(data,dict) and isinstance(result,dict),'expected JSON objects')
        _need(result.get('instance_id')==data.get('metadata',{}).get('instance_id'),'instance_id mismatch')
        answer=_check(data,result)
        return {'passed':True,'objective':answer.pop('objective'),'evidence':answer}
    except _StageImprovement as exc:
        return dict(passed=False,objective=None,feasibility_passed=False,category='constraint_violation',
                    reason='Submitted dispatch violates stage optimality',evidence=exc.args[0])
    except (ValueError,TypeError,KeyError,IndexError,RuntimeError,OverflowError,ArithmeticError) as exc:
        return {'passed':False,'objective':None,'evidence':{'error':str(exc)}}

def _dense_ring_stages(data,v):
    """Certify a supplied primal by residual-network difference constraints.

    Node labels provide a dual certificate only. No flows are optimized,
    rounded, or filled in. The usual stage checker verifies the dual bound.
    """
    n=len(data['locations']);R=data['fleet_size'];T=data['horizon'];a=data['dispatch_costs']
    x,r,z=v['x'],v['r'],v['z']
    _need(len(r)==T+1 and len(x)==len(z)==T and r[0]==data['initial_state'],'Dense horizon')
    _need(all(len(row)==n and all(type(q) is int and 0<=q<=R for q in row) for row in r),'State shape')
    stages=[]
    for t,s in enumerate(a['stages']):
        _need(len(x[t])==len(z[t])==n,'Dense origin and segment axes')
        arcs=[];positive=[];dispatch=0;cont=0;terminal=2*n
        used=[0]*n;arrivals=[0]*n
        for i,row in enumerate(x[t]):
            _need(len(row)==n,'Dense destinations')
            for j,pair in enumerate(row):
                _need(len(pair)==2 and all(type(u) is int and 0<=u<=R for u in pair),'Dense integer flow')
                base=a['remote_cost'];mod=a['remote_cost_modulus']
                empty=s['idle_cost'][i] if i==j else base+(17*i+31*j+7*t)%mod
                if j in ((i-1)%n,(i+1)%n):
                    k=0 if j==(i-1)%n else 1
                    loaded=s['local_loaded_cost'][i][k];cap=s['local_loaded_limit'][i][k]
                else:
                    loaded=base+(17*i+31*j+7*t+11)%mod;cap=a['remote_load_limit']
                for l,cost in enumerate((empty,loaded)):
                    value=pair[l];dispatch+=value*cost
                    _need(not l or value<=cap,'Loaded lane capacity')
                    used[i]+=value;arrivals[j]+=value
                    if not l or value<cap:arcs.append((i,n+j,cost))
                    if value:
                        arcs.append((n+j,i,-cost))
                        positive.append([i,j,l,value])
        _need(used==r[t] and arrivals==r[t+1],'Origin and destination balance')
        for j,qty in enumerate(r[t+1]):
            _need(s['marginal_increment'][j]>0,'Nonconvex marginal cost')
            _need(len(z[t][j])==R and all(type(u) is int and u==int(k<qty)
                        for k,u in enumerate(z[t][j])),'Supplied continuation prefixes')
            start=s['marginal_intercept'][j];step=s['marginal_increment'][j]
            cont+=qty*start+step*qty*(qty-1)//2
            if qty<R:arcs.append((n+j,terminal,start+step*qty))
            if qty:arcs.append((terminal,n+j,-start-step*(qty-1)))
        potential=[0]*(terminal+1);predecessor=[None]*(terminal+1)
        for iteration in range(terminal+1):
            changed=False
            for i,j,cost in arcs:
                if potential[j]>potential[i]+cost:
                    potential[j]=potential[i]+cost;changed=True
                    predecessor[j]=(i,j,cost);last=j
            if not changed:break
        else:
            # A strictly negative residual cycle permits a one-unit
            # circulation at this stage, preserving all node balances.
            for _ in range(terminal+1):last=predecessor[last][0]
            j=last;cycle=[]
            for _ in range(terminal+1):
                edge=predecessor[j];cycle.append(edge);j=edge[0]
                if j==last:break
            delta=sum(edge[2] for edge in cycle)
            _need(j==last and delta<0 and all(edge in arcs for edge in cycle),'No dual label certificate')
            raise _StageImprovement(dict(period=t+1,residual_cycle=cycle[::-1],
                                    one_unit_stage_cost_change=delta,stage_cost=dispatch+cont))
        stages.append(dict(period=t+1,current_state=r[t],r_next=r[t+1],
            dual_origin=[potential[terminal]-w for w in potential[:n]],
            dual_destination=[w-potential[terminal] for w in potential[n:terminal]],
            x=dict(encoding='positive_origin_destination_mode_flows',values=positive),
            z=dict(encoding='unit_prefix_by_destination',counts=r[t+1]),
            dispatch_cost=dispatch,continuation_value=cont,stage_objective=dispatch+cont))
    return dict(locations=data['locations'],initial_state=r[0],complete_horizon=True,stages=stages)

def ring_check(data,result):
    n=len(data['locations']);R=data['fleet_size'];a=data['dispatch_costs']
    v=result['variables'];state=data['initial_state'];periods=data['horizon']
    if set(v)=={'x','r','z'}:v=_dense_ring_stages(data,v)
    _need(v['locations']==data['locations']==list(range(n)) and v['initial_state']==state and sum(state)==R,'Initial state')
    _need(v['complete_horizon'] is True and len(v['stages'])==len(a['stages'])==periods,'Complete trajectory')
    _need(a['remote_cost_rule']=='base+(17*i+31*j+7*t+11*mode)%modulus' and a['remote_cost_modulus']>0 and a['remote_load_limit']==1,'Distant lanes')
    _need(data['policy']=={'continuation_encoding':'arithmetic_in_slot_number','terminal_block_supplied':True},'Continuation policy')
    total=0;checked=[]
    for t,(s,stage) in enumerate(zip(a['stages'],v['stages'])):
        _need(stage['period']==t+1 and stage['current_state']==state,'Sequential current state')
        left=stage['dual_origin'];right=stage['dual_destination']
        _need(len(left)==len(right)==n and all(type(x) is int for x in left+right),'Dual dimensions')
        _need(stage['x']['encoding']=='positive_origin_destination_mode_flows','Sparse x encoding')
        positive={}
        for i,j,l,amount in stage['x']['values']:
            _need(all(type(z) is int for z in (i,j,l,amount)) and 0<=i<n and 0<=j<n and l in (0,1) and amount>0 and (i,j,l) not in positive,'Sparse x coordinate')
            positive[i,j,l]=amount
        used=[0]*n;arrivals=[0]*n;cost=0
        lower=sum(y*r for y,r in zip(left,state));base=a['remote_cost'];mod=a['remote_cost_modulus']
        for i in range(n):
            prior=(i-1)%n;following=(i+1)%n
            for j in range(n):
                empty=s['idle_cost'][i] if i==j else base+(17*i+31*j+7*t)%mod
                if j==prior:loaded=s['local_loaded_cost'][i][0];available=s['local_loaded_limit'][i][0]
                elif j==following:loaded=s['local_loaded_cost'][i][1];available=s['local_loaded_limit'][i][1]
                else:loaded=base+(17*i+31*j+7*t+11)%mod;available=a['remote_load_limit']
                e=positive.get((i,j,0),0);l=positive.get((i,j,1),0)
                _need(l<=available,'Loaded lane limit (15)')
                used[i]+=e+l;arrivals[j]+=e+l;cost+=e*empty+l*loaded
                # Taking the infimum of the Lagrangian over all admissible
                # coordinates gives this lower bound, including omitted lanes.
                potential=left[i]+right[j]
                _need(empty>=potential,'Unbounded empty arc violates the dual')
                lower+=available*min(0,loaded-potential)
        _need(used==state and arrivals==stage['r_next'] and sum(arrivals)==R,'Origin and destination equations')
        _need(stage['z']=={'encoding':'unit_prefix_by_destination','counts':arrivals},'Continuation segment coordinates')
        cont=0
        for j,qty in enumerate(arrivals):
            start=s['marginal_intercept'][j];step=s['marginal_increment'][j]
            _need(step>0,'Convex continuation segments')
            cont+=qty*start+step*qty*(qty-1)//2
            # Every omitted suffix is nonnegative in this ordered reduced-cost
            # sum. The arithmetic-series total includes all R unit segments.
            first=start+right[j]
            negative=min(R,max(0,(-first+step-1)//step))
            lower+=negative*first+step*negative*(negative-1)//2
        _need(lower==cost+cont==stage['stage_objective'] and cost==stage['dispatch_cost'] and cont==stage['continuation_value'],'Exact primal and full-stage dual values')
        checked.append({'period':t+1,'lower_bound':lower,'loaded_rows_checked':n*n,'all_destination_segments_in_dual':n*R})
        total+=cost;state=arrivals
    _need(result['objective_value']==total,'Realized dispatch cost only')
    return {'objective':total,'stages':checked,'one_stage_original_variables':2*n*n+n+n*R,'one_stage_original_constraints':n*n+3*n}


def verify_stage_minimum(dims, t, x, z):
    """Integral convex-cost flow is optimal iff the residual graph has no negative cycle."""
    _, n, L, R, _, _, costs, loads, slopes = dims
    sink = 2*n
    arcs = []
    def add(u, v, flow, capacity, unit_cost):
        price = Fraction(str(unit_cost))
        if flow < capacity:
            arcs.append((u, v, price))
        if flow > 0:
            arcs.append((v, u, -price))
    for i in range(n):
        for j in range(n):
            for mode in range(L+1):
                cap = loads[t][i][j][mode] if mode else R
                add(i, n+j, x[i][j][mode], cap, costs[t][i][j][mode])
        for q in range(R):
            add(n+i, sink, z[i][q], 1, slopes[t][i][q])
    # Zero-cost super-source to all nodes, including disconnected components.
    dist = [Fraction(0)]*(sink+1)
    for _ in range(sink+1):
        changed = False
        for u,v,c in arcs:
            if dist[v] > dist[u]+c:
                dist[v] = dist[u]+c
                changed = True
        if not changed:
            return
    raise _StageImprovement({"period":t+1, "reason":"negative residual cycle"})


def _check(data,result):
    if isinstance(data.get('dispatch_costs'),dict):return ring_check(data,result)
    dims=validate(data);T,n,L,R,loc,state,costs,loads,slopes=dims
    variables=result['variables'];stages=variables['stages']
    _need(variables['locations']==loc and variables['initial_state']==state,'initial state/location mismatch')
    _need(isinstance(stages,list) and len(stages)==T,'incomplete sequential horizon')
    current=list(state);total=Fraction(0);evidence=[]
    for t,stage in enumerate(stages):
        _need(stage.get('period')==t+1,'missing, duplicate or reordered period')
        tensor(stage['x'],[n,n,L+1],'stage.x',finite)
        tensor(stage['r_next'],[n],'stage.r_next',finite)
        tensor(stage['z'],[n,R],'stage.z',finite)
        _number(stage['stage_objective'])
        next_state,xi,zi,record=verify_solution(dims,t,current,stage,True)
        verify_stage_minimum(dims, t, xi, zi)
        record["stage_minimum_verified"] = True
        dispatch=sum((Fraction(str(costs[t][i][j][l]))*xi[i][j][l]
                      for i in range(n) for j in range(n) for l in range(L+1)),Fraction(0))
        continuation=sum((Fraction(str(slopes[t][j][q]))*zi[j][q]
                          for j in range(n) for q in range(R)),Fraction(0))
        _equal(stage['dispatch_cost'],float(dispatch),'dispatch objective',atol=1e-7)
        _equal(stage['continuation_cost'],float(continuation),'continuation objective',atol=1e-7)
        _equal(stage['stage_objective'],float(dispatch+continuation),'stage objective',atol=1e-7)
        total+=dispatch;current=next_state
        evidence.append({'period':t+1,'dispatch_exact':str(dispatch),
                         'continuation_exact':str(continuation),'constraints':record})
    _equal(result['objective_value'],float(total),'actual total dispatch cost',atol=1e-7)
    return {'objective':float(total),'exact_total_dispatch_cost':str(total),
            'scope':'sequential stage minima and realized dispatch costs',
            'periods':evidence,'used_reference_solution':False,'used_result_pass_flags':False}
