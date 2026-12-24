import argparse
import json
from decimal import Decimal
from fractions import Fraction


ZERO = Fraction(0)
ONE = Fraction(1)


class Unsupported(ValueError):
    pass


def reject_constant(token):
    raise ValueError('Nonfinite JSON number ' + token)


def number(value):
    if type(value) is int or (type(value) is Decimal and value.is_finite()):
        return Fraction(value)
    raise ValueError('Expected a finite JSON number')


def law(data):
    if not isinstance(data, dict) or set(data) != {'kind', 'support', 'probabilities'}:
        raise ValueError('Demand law requires kind, support and probabilities')
    if data['kind'] != 'finite_support':
        raise Unsupported('Only an exact finite-support marginal is encoded')
    support = data['support']
    masses = data['probabilities']
    if type(support) is not list or type(masses) is not list:
        raise ValueError('Support and probabilities must be arrays')
    if len(support) < 2 or len(masses) != len(support):
        raise ValueError('A nondegenerate law requires matching arrays of length at least two')
    demands = tuple(number(x) for x in support)
    probabilities = tuple(number(p) for p in masses)
    if demands[0] < 0 or any(x >= y for x, y in zip(demands, demands[1:])):
        raise ValueError('Demand support must be nonnegative and strictly increasing')
    if min(probabilities) <= 0 or sum(probabilities, ZERO) != ONE:
        raise ValueError('Demand probabilities must be positive and sum exactly to one')
    return demands, probabilities


def index_arrays(T, L):
    H = T + L
    return {
        'operating': list(range(1, H + 1)),
        'ordering': list(range(1, T + 1)),
        'charged': list(range(L + 1, H + 1)),
        'zero_order': list(range(T + 1, H + 1)),
        'operating_states': list(range(1, H + 2)),
        'printed_initial': [0],
        'pipeline': list(range(1, L + 1)),
        'shift': list(range(1, L)),
    }


def check_cache(cache, marginal, H, indices):
    if type(cache) is not dict or set(cache) - {'D', 'D_t', 'indices'}:
        raise ValueError('Invalid derived-data cache')
    if 'D' in cache and law(cache['D']) != marginal:
        raise ValueError('Derived D disagrees with the input marginal')
    if 'D_t' in cache:
        process = cache['D_t']
        if type(process) is not dict or set(process) != {'periods', 'independent', 'marginal'}:
            raise ValueError('Invalid demand-process cache')
        if type(process['periods']) is not int or process['periods'] != H:
            raise ValueError('Demand-process length disagrees with the horizon')
        if process['independent'] is not True or law(process['marginal']) != marginal:
            raise ValueError('Demand-process cache disagrees with the i.i.d. law')
    if 'indices' in cache:
        actual = cache['indices']
        if type(actual) is not dict or set(actual) != set(indices):
            raise ValueError('Invalid index-array keys')
        for key, expected in indices.items():
            items = actual[key]
            if type(items) is not list or any(type(i) is not int for i in items) or items != expected:
                raise ValueError('Invalid index array ' + key)


def parse_case(case):
    if type(case) is not dict or type(case.get('instance_id')) is not str or not case['instance_id']:
        raise ValueError('A nonempty string instance_id is required')
    T, L = case['T'], case['L']
    if type(T) is not int or type(L) is not int or not T > L > 0:
        raise ValueError('Period counts must be integers with T > L > 0')
    h, c = number(case['h']), number(case['c'])
    if min(h, c) <= 0:
        raise ValueError('Holding cost and lost-sales penalty must be positive')
    x0 = case['x_0']
    if type(x0) is not list or len(x0) != L or any(number(x) != 0 for x in x0):
        raise ValueError('Printed x_0 must be an L-dimensional zero vector')
    if number(case['I_0']) != 0:
        raise ValueError('Printed I_0 must be zero')
    marginal = law(case['demand_distribution'])
    demands, probabilities = marginal
    if L != 1:
        raise Unsupported('The opening-state proof and order-deferral construction here require L=1')
    if demands[0] != 0:
        raise Unsupported('The operating-root derivation requires positive probability at zero')
    if len(demands) != 2:
        raise Unsupported('The binary-action lower certificate here uses demand support {0,b}')
    if T not in (2, 3, 4, 17):
        raise Unsupported('This complete-tree implementation covers ordering horizons 2, 3, 4 and 17')
    indices = index_arrays(T, L)
    check_cache(case.get('derived', {}), marginal, T + L, indices)
    return T, L, h, c, demands, probabilities, indices


def period(stock, demand, h, c):
    balance = stock - demand
    inventory = max(ZERO, balance)
    loss = max(ZERO, -balance)
    return inventory, loss, h * inventory + c * loss


def choices(t, T, b):
    return (ZERO, b) if t <= T else (ZERO,)


def bellman(T, L, h, c, demands, probabilities):
    H = T + L
    b = demands[1]
    # Each list position represents one full history of orders and demands.
    # Equal states have separate positions, including at the terminal depth.
    layers = [[(ZERO, ZERO)]]
    for t in range(1, H + 1):
        children = []
        for inventory, receipt in layers[-1]:
            stock = inventory + receipt
            for action in choices(t, T, b):
                for demand in demands:
                    children.append((max(ZERO, stock - demand), action))
        layers.append(children)

    values = [ZERO] * len(layers[H])
    rules = [{} for _ in range(H + 1)]
    trace = [{'t': H + 1, 'terminal_occurrences': len(values), 'terminal_value': 0}]
    for t in range(H, 0, -1):
        actions = choices(t, T, b)
        child_index = 0
        current = []
        candidate_count = 0
        tie_occurrences = 0
        for state in layers[t - 1]:
            inventory, receipt = state
            action_values = []
            for action in actions:
                expected = ZERO
                for demand, p in zip(demands, probabilities):
                    after, _, charge = period(inventory + receipt, demand, h, c)
                    if layers[t][child_index] != (after, action):
                        raise ArithmeticError('Pre-demand tree child mismatch')
                    stage = charge if t > L else ZERO
                    expected += p * (stage + values[child_index])
                    child_index += 1
                action_values.append(expected)
                candidate_count += 1
            minimum = min(action_values)
            chosen = actions[action_values.index(minimum)]
            tie_occurrences += int(action_values.count(minimum) > 1)
            entry = (chosen, minimum, tuple(action_values))
            if rules[t].setdefault(state, entry) != entry:
                raise ArithmeticError('Conflicting Bellman values at an identical state')
            current.append(minimum)
        if child_index != len(values):
            raise ArithmeticError('Incomplete backward iteration')
        trace.append({
            't': t, 'pre_demand_occurrences': len(current),
            'distinct_states': len(rules[t]), 'order_candidates_evaluated': candidate_count,
            'demand_children_evaluated': child_index, 'ties_at_occurrences': tie_occurrences,
            'minimum_state_value': min(current), 'maximum_state_value': max(current),
        })
        values = current
    return values[0], rules, trace, [len(layer) for layer in layers]


def bellman_by_state(T, L, h, c, demands, probabilities):
    """Use one Bellman evaluation for identical inventory and outstanding order."""
    from collections import Counter
    H = T + L
    layers = [Counter({(ZERO, ZERO): 1})]
    for t in range(1, H + 1):
        following = Counter()
        for (inventory, receipt), multiplicity in layers[-1].items():
            for order in choices(t, T, demands[1]):
                for demand in demands:
                    following[max(ZERO, inventory + receipt - demand), order] += multiplicity
        layers.append(following)
    widths = [sum(layer.values()) for layer in layers]
    continuation = dict.fromkeys(layers[-1], ZERO)
    rules = [{} for _ in range(H + 1)]
    trace = [dict(t=H+1, terminal_occurrences=widths[-1], terminal_value=0)]
    for t in range(H, 0, -1):
        actions = choices(t, T, demands[1])
        ties = 0
        for (inventory, receipt), multiplicity in layers[t-1].items():
            values = []
            for action in actions:
                expected = ZERO
                for demand, probability in zip(demands, probabilities):
                    after, _, charge = period(inventory + receipt, demand, h, c)
                    expected += probability * ((charge if t > L else ZERO) + continuation[after, action])
                values.append(expected)
            best = min(values)
            rules[t][inventory, receipt] = actions[values.index(best)], best, tuple(values)
            ties += multiplicity * (values.count(best) > 1)
        continuation = {state: entry[1] for state, entry in rules[t].items()}
        trace.append(dict(t=t, pre_demand_occurrences=widths[t-1], distinct_states=len(continuation),
                          order_candidates_evaluated=widths[t-1]*len(actions), demand_children_evaluated=widths[t],
                          ties_at_occurrences=ties, minimum_state_value=min(continuation.values()),
                          maximum_state_value=max(continuation.values())))
    return continuation[ZERO, ZERO], rules, trace, widths


def replay_packed(T, h, c, demands, probabilities, rules):
    """Emit every edge of the binary demand tree in breadth-first order."""
    import base64
    import struct
    if any(v.denominator != 1 for v in (*demands, h, c)) or probabilities != (Fraction(1,2), Fraction(1,2)):
        raise Unsupported("The packed trajectory representation uses integral costs and fair binary demand")
    holding, penalty, size = int(h), int(c), int(demands[1])
    states = [(0, 0, 0)]
    levels, trace = [], []
    objective = ZERO
    for t in range(1, T + 2):
        action_at = {(int(i), int(r)): int(entry[0]) for (i,r),entry in rules[t].items()}
        following, packed = [], bytearray()
        period_sum = 0
        for stock, receipt, previous_cost in states:
            action = action_at[stock,receipt]
            for demand in (0, size):
                balance = stock + receipt - demand
                inventory, loss = max(0,balance), max(0,-balance)
                cost = holding*inventory + penalty*loss
                packed.extend(struct.pack("<BBBH",inventory,action,loss,cost))
                following.append((inventory,action,previous_cost + (cost if t>1 else 0)))
                period_sum += cost
        mean = Fraction(period_sum,len(following))
        charged = mean if t>1 else ZERO
        objective += charged
        levels.append(base64.b64encode(packed).decode("ascii"))
        trace.append(dict(t=t, parents=len(states),children=len(following),expected_period_cost=mean,
                          expected_charged_cost=charged,cumulative_objective=objective))
        states=following
    leaf_sum=Fraction(sum(cost for _,_,cost in states),len(states))
    if leaf_sum != objective:
        raise ArithmeticError("Terminal and edge sums differ")
    return dict(encoding="breadth-first little-endian uint8 inventory, pipeline, loss; uint16 period cost",
                levels=levels),trace,objective,leaf_sum



def replay(T, L, h, c, demands, probabilities, rules):
    H = T + L
    nodes = [{'id': 0, 't': 1, 'I': ZERO, 'x': [ZERO], 'pipeline_from_order_node': None,
              'mass': ONE, 'charged_path_cost': ZERO}]
    edges = []
    frontier = [0]
    trace = []
    total = ZERO
    ordering_nodes = 0
    for t in range(1, H + 1):
        following = []
        expected_cost = ZERO
        weighted_charge = ZERO
        for parent in frontier:
            node = nodes[parent]
            inventory, receipt = node['I'], node['x'][0]
            action, value, _ = rules[t][inventory, receipt]
            node['order'] = action
            node['bellman_value'] = value
            ordering_nodes += int(t <= T)
            if t > T and action != ZERO:
                raise ArithmeticError('Nonzero post-horizon order')
            origin = node['pipeline_from_order_node']
            if origin is not None and nodes[origin]['order'] != receipt:
                raise ArithmeticError('Receipt disagrees with the previous order')
            child_mass = ZERO
            for j, (demand, p) in enumerate(zip(demands, probabilities)):
                stock = inventory + receipt
                after, loss, cost = period(stock, demand, h, c)
                if after - loss != stock - demand or after * loss != 0:
                    raise ArithmeticError('Inventory and loss disagree with the physical transition')
                mass = node['mass'] * p
                child_mass += mass
                charged = cost if t > L else ZERO
                child = len(nodes)
                nodes.append({'id': child, 't': t + 1, 'I': after, 'x': [action],
                              'pipeline_from_order_node': parent, 'mass': mass,
                              'charged_path_cost': node['charged_path_cost'] + charged})
                edges.append({'parent': parent, 'child': child, 't': t, 'support_index': j,
                              'D': demand, 'pre_demand_stock': stock, 'N': loss, 'C': cost,
                              'charged_period': t > L, 'mass_times_charged_cost': mass * charged})
                following.append(child)
                expected_cost += mass * cost
                weighted_charge += mass * charged
            if child_mass != node['mass']:
                raise ArithmeticError('Child probability sum disagrees with parent mass')
        total += weighted_charge
        trace.append({'t': t, 'parents': len(frontier), 'children': len(following),
                      'expected_period_cost': expected_cost, 'expected_charged_cost': weighted_charge,
                      'cumulative_objective': total})
        frontier = following
    leaf_mass = sum((nodes[i]['mass'] for i in frontier), ZERO)
    leaf_value = sum((nodes[i]['mass'] * nodes[i]['charged_path_cost'] for i in frontier), ZERO)
    if leaf_mass != ONE or leaf_value != total:
        raise ArithmeticError('Terminal path sum disagrees with edge sum')
    return nodes, edges, frontier, trace, ordering_nodes, total, leaf_value


def triangle_certificate(b, h, c, lower, nodes, leaves):
    corners = [
        {'orders': [0, 0], 'cost': b * c},
        {'orders': [0, b], 'cost': b * (h + c) / 2},
        {'orders': [b, 0], 'cost': b * (3 * h + c) / 4},
        {'orders': [b, b], 'cost': b * 3 * h / 2},
    ]
    if min(row['cost'] for row in corners) != lower:
        raise ArithmeticError('Two-triangle minimum disagrees with Bellman value')
    totals = [nodes[i]['charged_path_cost'] for i in leaves]
    strict_pulse = h < c < 3 * h
    if strict_pulse:
        predicted = [2 * h * b, h * b, ZERO, c * b] * 2
        if totals != predicted or nodes[0]['order'] != b:
            raise ArithmeticError('Two-period pulse path certificate failed')
        if any(n['order'] != 0 for n in nodes if n['t'] == 2):
            raise ArithmeticError('Second order disagrees with the strict pulse optimum')
    return {
        'reason': 'The period-2 state is (0,u) for either first demand. After deferral, u,v lie in [0,b]. With f(s)=E[h(s-D)^+ + c(D-s)^+], the cost f(u)+(f(u+v)+f(v))/2 is affine on each of the two triangles cut by u+v=b. Their vertices give the four costs.',
        'corners': corners, 'strict_pulse_condition': strict_pulse,
        'charged_path_totals_in_lexicographic_demand_order': totals,
    }


"""Exact binary-demand Bellman recursion over physical states rather than repeated histories."""
def grid_input(case):
    from fractions import Fraction as F
    T=case['T'];law=case['demand_distribution']
    if type(T) is not int or not 2<=T<=4000 or case['L']!=1 or case['I_0']!=0 or case['x_0']!=[0]:raise ValueError('single-stage lead-time state grid')
    if law['kind']!='finite_support' or law['probabilities']!=[.5,.5] or law['support'][0]!=0:raise ValueError('fair finite binary demand required')
    b=law['support'][1];h=case['h'];c=case['c']
    if any(type(x) is not int or x<=0 for x in (b,h,c)):raise ValueError('positive integral capacities and charges required')
    return T,b,h,c

def binary_state_solve(case):
    from fractions import Fraction as F
    import zlib,base64
    T,b,h,c=grid_input(case);levels=[None]*T
    # n stock units each have physical size b and the pipeline holds 0 or b.
    # At time t the state set is (i,r), 0<=i<=t-2, r in {0,1} after
    # the singleton initial state. Each is reachable under a feasible policy.
    post=[[0,0] for _ in range(T+1)];den=1
    for t in range(T+1,0,-1):
        length=max(1,t-1);av=[];pol=[]
        for inventory_plus_receipt in range(1 if t==1 else length+1):
            z=inventory_plus_receipt;down=max(0,z-1)
            current=b*(h*(z+down)+c*(1 if z==0 else 0))*den if t>1 else 0
            v0=current+post[z][0]+post[down][0]
            v1=current+post[z][1]+post[down][1] if t<=T else v0
            pol.append(int(v1<v0));av.append(min(v0,v1))
        post=([[av[0],0]] if t==1 else [[av[i],av[i+1]] for i in range(length)])
        if t<=T:
            word=bytearray([pol[0]]) if t==1 else bytearray(v for i in range(length) for v in (pol[i],pol[i+1]))
            levels[t-1]=base64.b64encode(zlib.compress(word)).decode('ascii')
        den*=2
    obj=F(post[0][0],den);n=1+T*(T-1)
    return dict(instance_id=case['instance_id'],status='optimal',objective=float(obj),objective_exact=str(obj),policy_domain='binary order by (time, on-hand lots, pipeline lots); all other states defer and use the source extension',policy_encoding='zlib unsigned-byte order lots; rows by inventory, then pipe, one initial row',actions_by_time=levels,direct_state_orders=n,
      optimality_certificate={'order_bound':b,'proof':'The original one-step deferral and common-random-offset rounding give a globally valid binary-order lower bound. The statewise Bellman minimizers attain it on the original law.','history_weight':'at each state, counts of all positive-mass demand histories are propagated together'})

def binary_state_check(case,sol):
    from fractions import Fraction as F
    import base64,zlib
    from collections import Counter
    T,b,h,c=grid_input(case)
    if sol['instance_id']!=case['instance_id'] or sol['policy_encoding']!='zlib unsigned-byte order lots; rows by inventory, then pipe, one initial row' or sol['direct_state_orders']!=1+T*(T-1) or len(sol['actions_by_time'])!=T:raise ValueError('conditional order policy schema')
    policies=[]
    for t,payload in enumerate(sol['actions_by_time'],1):
        width=1 if t==1 else 2*(t-1);stream=zlib.decompressobj();raw=stream.decompress(base64.b64decode(payload,validate=True),width+1)
        if len(raw)!=width or not stream.eof or stream.unconsumed_tail or stream.unused_data or any(x>1 for x in raw):raise ValueError('invalid number or domain of state orders')
        policies.append(raw)
    # Independent forward occupancy of the submitted policy, including both demand outcomes.
    at={(0,0):1};value=F(0)
    for t in range(1,T+2):
        after=Counter();stage=0
        for (stock,pipe),weight in at.items():
            order=0 if t>T else policies[t-1][0 if t==1 else 2*stock+pipe]
            for demand in (0,1):
                diff=stock+pipe-demand;stage+=weight*b*(h*max(0,diff)+c*max(0,-diff));after[max(0,diff),order]+=weight
        if t>1:value+=F(stage,1<<t)
        if sum(after.values())!=1<<t:raise ValueError('incomplete product law')
        at=after
    if F(sol['objective_exact'])!=value or abs(float(value)-float(sol['objective']))>1e-9:raise ValueError('submitted return and reachable-state policy disagree')
    # Backward Bellman inequalities on the whole finite support, including states
    # not reached by the incumbent but reachable under alternative actions.
    future=[0]*(2*(T+1));den=1
    for t in range(T+1,0,-1):
        n=1 if t==1 else 2*(t-1);curr=[]
        for k in range(n):
            stock,pipe=divmod(k,2);v=stock+pipe;w=max(v-1,0)
            immediate=(h*(v+w)+c*(v==0))*b*den if t>1 else 0
            candidates=[immediate+future[2*v+j]+future[2*w+j] for j in ((0,1) if t<=T else (0,))]
            chosen=policies[t-1][k] if t<=T else 0
            if sol['status']=='optimal' and candidates[chosen]!=min(candidates):raise ValueError('suboptimal state order')
            curr.append(min(candidates))
        future=curr;den*=2
    if sol['status'] not in ('optimal','feasible') or sol['status']=='optimal' and value!=F(future[0],den):raise ValueError('optimality claim')
    return dict(passed=True,checked_controllable_states=1+T*(T-1),global_lower_bound=str(F(future[0],den)),actual_expected_cost=str(value),physical_history_probability_checked=True)


def solve(case):
    if case.get('policy_layout') == 'binary_demand_inventory_grid_v1' or case.get('T', 0) >= 1000:
        return binary_state_solve(case)
    T, L, h, c, demands, probabilities, indices = parse_case(case)
    H = T + L
    b = demands[1]
    algorithm = bellman_by_state if T == 17 else bellman
    lower, rules, backward, layer_widths = algorithm(T, L, h, c, demands, probabilities)
    if T == 17:
        tree, forward, upper, leaf_sum = replay_packed(T, h, c, demands, probabilities, rules)
        node_count = 2**(H+1)-1
        leaf_count = 2**H
        ordering_nodes = 2**T-1
        E = node_count-1
        scalar_records = 2*node_count+2*E
    else:
        nodes, edges, leaves, forward, ordering_nodes, upper, leaf_sum = replay(T, L, h, c, demands, probabilities, rules)
        node_count, leaf_count, E = len(nodes), len(leaves), len(edges)
        scalar_records = sum(1 + len(node['x']) for node in nodes) + 2*E
        tree = dict(nodes=nodes, edges=edges, terminal_ids=leaves)
    mean = sum((p * d for p, d in zip(probabilities, demands)), ZERO)
    third = sum((p * d ** 3 for p, d in zip(probabilities, demands)), ZERO)
    zero_bound = c * T * mean
    if upper != lower or upper > zero_bound:
        raise ArithmeticError('Feasible policy and lower certificate failed to agree or exceeded zero-policy cost')

    table = []
    for t in range(1, H + 1):
        actions = choices(t, T, b)
        for (inventory, receipt), (action, value, qs) in sorted(rules[t].items()):
            table.append({'t': t, 'I': inventory, 'x': [receipt], 'order': action, 'V': value,
                          'candidates': [{'order': a, 'expected_stage_plus_continuation': q}
                                         for a, q in zip(actions, qs)]})
    objective = lower
    try:
        numeric = float(lower)
        if Fraction(numeric) == lower:
            objective = numeric
    except OverflowError:
        pass
    result = {
        'instance_id': case['instance_id'], 'status': 'optimal', 'objective': objective,
        'objective_exact': lower, 'exact_encoding': 'Exact quantities are integers or reduced numerator/denominator strings. The objective also uses a JSON number when exactly representable.',
        'inputs': {'T': T, 'L': L, 'h': h, 'c': c, 'support': demands, 'probabilities': probabilities},
        'indices': indices,
        'demand_process': {'periods': H, 'independent': True, 'common_support': demands,
                           'common_probabilities': probabilities, 'mean': mean, 'third_moment': third},
        'printed_initial': {'index': 0, 'I_0': 0, 'x_0': [0]},
        'operating_root': {'index': 1, 'I': 0, 'x': [0],
                           'derivation': 'For the zero-rate policy the stationary supremum is zero, hence I_3=0. Independence and P(D=0)>0 give P(I_next>0)>=P(D=0)P(I+x_1>0). Applied twice this implies empty opening stock for that policy. Policy-independent first-L cost at L=1 then gives C_1=cD_1 for every policy. On D_1=0 this forces h(I_1+x_1,1)=0, and independence and nonnegativity force both opening components to vanish almost surely.'},
        'optimality_certificate': {
            'continuous_lower_bound': lower, 'policy_edge_sum_upper_bound': upper,
            'policy_leaf_sum_upper_bound': leaf_sum, 'gap': upper - lower,
            'zero_order_policy_cost': zero_bound,
            'deferral': 'In a pre-demand history plan move each excess over b at t to the next order, processing times in increasing order. Receipt b covers the maximum demand, so this removes exactly the excess from ending stock at t+1 and restores availability at t+2. Discard final excess. Holding cost can only decrease.',
            'rounding': 'In units b round every cumulative placement by floor(z+theta) with one common uniform theta. Successive increments are binary after deferral. Cumulative receipts P and cumulative sales S round by the same map because S_t=min(P_t,S_prev+d_t) and d_t is integer. Expected rounded inventory P_t-S_t and loss d_t-S_t+S_prev equal the original amounts path by path. Thus the binary history minimum bounds all real plans below.',
            'bellman': 'Use V_(H+1)=0 and minimize, over one common action for all current demand outcomes, the probability-weighted sum of the charged stage cost and successor V. Every order and demand child is included. Randomizing a pre-demand choice averages continuation costs and cannot improve the minimum.',
            'attainment': 'Equal time-state occurrences give identical candidate values. The table selects the smallest minimizing quantity. Replaying this deterministic state rule on the full product law gives the upper certificate.',
        },
        'state_policy_and_bellman_table': table, 'off_table_order': 0,
        'dimensions': {
            'demand_tree_level_widths': [1] + [row['children'] for row in forward],
            'demand_tree_nodes': node_count, 'demand_tree_edges': E,
            'ordering_history_nodes': ordering_nodes, 'terminal_demand_histories': leaf_count,
            'state_loss_cost_scalar_records': scalar_records,
            'physical_local_identities_count': (L + 2) * E,
            'expanded_order_demand_level_widths': layer_widths,
            'expanded_order_demand_occurrences': sum(layer_widths),
            'bellman_candidates_evaluated': sum(row.get('order_candidates_evaluated', 0) for row in backward),
            'state_rule_rows': len(table),
            'equivalent_indicator_formulation_counts_only': {
                'continuous_variables': ordering_nodes + 2 * E, 'binary_variables': E,
                'balance_rows': E, 'indicators': 2 * E},
        },
        'backward_iteration_trace': backward, 'forward_replay_trace': forward,
        'policy_tree': tree,
        'scope': 'L=1, T in {2,3,4,17}, exact binary demand {0,b}, positive masses, empty root derived using the zero atom, and nonnegative real order amounts. The general index-zero bridge and a formal quantity-domain declaration remain open.',
    }
    if T == 2 and probabilities == (Fraction(1, 2), Fraction(1, 2)):
        result['two_period_certificate'] = triangle_certificate(b, h, c, lower, nodes, leaves)
    return result


def exact_json(value):
    if isinstance(value, Fraction):
        return value.numerator if value.denominator == 1 else str(value)
    raise TypeError('Cannot encode ' + type(value).__name__)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    args = parser.parse_args()
    identifier = None
    try:
        with open(args.instance, encoding='utf-8') as source:
            case = json.load(source, parse_float=Decimal, parse_constant=reject_constant)
        if isinstance(case, dict) and isinstance(case.get('instance_id'), str):
            identifier = case['instance_id']
        result = solve(case)
    except Unsupported as error:
        result = {'instance_id': identifier, 'status': 'unsupported', 'reason': str(error)}
    except (ValueError, KeyError, TypeError, OSError) as error:
        result = {'instance_id': identifier, 'status': 'invalid_input', 'reason': str(error)}
    except ArithmeticError as error:
        result = {'instance_id': identifier, 'status': 'certificate_error', 'reason': str(error)}
    with open(args.output, 'w', encoding='utf-8') as output:
        json.dump(result, output, default=exact_json, allow_nan=False, indent=2)
        output.write('\n')


if __name__ == '__main__':
    main()
