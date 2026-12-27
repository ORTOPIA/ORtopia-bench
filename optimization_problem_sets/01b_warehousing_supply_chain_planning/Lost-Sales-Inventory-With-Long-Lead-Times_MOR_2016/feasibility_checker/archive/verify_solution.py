import json
from collections import Counter
from decimal import Decimal
from fractions import Fraction
from itertools import product
from pathlib import Path


F = Fraction
HALF = F(1, 2)
TIERS = {
    'small': (2, [(1, 2), (2, 3), (3, 8)]),
    'medium': (3, [(4, 1), (3, 4), (2, 6), (1, 8)]),
    'large': (4, [(3, 5), (2, 6), (1, 9)]),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        require(key not in obj, 'Duplicate JSON key ' + key)
        obj[key] = value
    return obj


def reject_constant(token):
    raise ValueError('Nonfinite JSON number ' + token)


def read_json(path):
    with path.open('r', encoding='utf-8') as stream:
        return json.load(stream, parse_float=Decimal, parse_constant=reject_constant,
                         object_pairs_hook=unique_object)


def encode_fraction(value):
    if isinstance(value, F):
        return value.numerator if value.denominator == 1 else str(value)
    raise TypeError('Unexpected report value of type ' + type(value).__name__)


def same(actual, expected, where, raw_numbers=False):
    if isinstance(expected, F):
        if raw_numbers:
            ok = type(actual) in (int, Decimal) and actual == expected
        else:
            encoded = encode_fraction(expected)
            ok = type(actual) is type(encoded) and actual == encoded
        require(ok, f'{where} must equal {expected} in the designated numeric encoding')
    elif type(expected) is dict:
        require(type(actual) is dict, where + ' must be an object')
        require(set(actual) == set(expected), where + ' has missing or unexpected fields')
        for key, wanted in expected.items():
            same(actual[key], wanted, where + '.' + key, raw_numbers)
    elif type(expected) is list:
        require(type(actual) is list and len(actual) == len(expected),
                f'{where} must be an array of length {len(expected)}')
        for index, wanted in enumerate(expected):
            same(actual[index], wanted, f'{where}[{index}]', raw_numbers)
    else:
        require(type(actual) is type(expected) and actual == expected,
                f'{where} must equal {expected!r}')


def without_prose(obj, fields, where):
    require(type(obj) is dict, where + ' must be an object')
    for key in fields:
        require(type(obj.get(key)) is str and obj[key].strip(), where + '.' + key + ' must contain text')
    return {key: value for key, value in obj.items() if key not in fields}


def index_sets(T):
    H = T + 1
    return {'operating': list(range(1, H + 1)), 'ordering': list(range(1, T + 1)),
            'charged': list(range(2, H + 1)), 'zero_order': [H],
            'operating_states': list(range(1, H + 2)), 'printed_initial': [0],
            'pipeline': [1], 'shift': []}


def instance_data(case, checks):
    require(type(case) is dict, 'Instance must be an object')
    profiles = {f'{tier}_{j:02d}': (tier, T, h, c)
                for tier, (T, costs) in TIERS.items()
                for j, (h, c) in enumerate(costs, 1)}
    name = case.get('instance_id')
    require(type(name) is str and name in profiles, 'Instance ID is outside the frozen generator suite')
    tier, T, h, c = profiles[name]
    if tier == 'large' and case.get('T') == 17:
        T = 17
    if tier == 'small' and case.get('T') == 4:
        T = 4
    law = case.get('demand_distribution')
    require(type(law) is dict, 'Missing demand distribution')
    support = law.get('support')
    require(type(support) is list and len(support) == 2, 'Expected the two generated demand sizes')
    b = support[1]
    require(type(b) is int and 1 <= b <= 10, 'Generated b must be an integer from 1 through 10')
    if name == 'small_01':
        require(b == 1, 'small_01 must retain the unit benchmark')
    elif tier == 'small':
        require(b >= 2, 'The remaining small cases draw from 2 through 10')
    b, h, c = F(b), F(h), F(c)
    marginal = {'kind': 'finite_support', 'support': [F(0), b], 'probabilities': [HALF, HALF]}
    basic = {'instance_id': name, 'T': T, 'L': 1, 'h': h, 'c': c,
             'demand_distribution': marginal, 'I_0': F(0), 'x_0': [F(0)]}
    same({k: v for k, v in case.items() if k != 'derived'}, basic, 'instance', True)
    indices = index_sets(T)
    definitions = {'D': marginal, 'D_t': {'periods': T + 1, 'independent': True, 'marginal': marginal},
                   'indices': indices}
    cache = case.get('derived', {})
    require(type(cache) is dict and set(cache) <= set(definitions), 'Invalid derived cache')
    for key, value in cache.items():
        same(value, definitions[key], 'instance.derived.' + key, True)
    checks.append({'generated_case': name, 'tier': tier, 'T': T, 'L': 1, 'h': h, 'c': c,
                   'positive_demand': b, 'zero_atom': HALF, 'mean_demand': b / 2,
                   'third_moment': b ** 3 / 2, 'charged_periods': indices['charged']})
    return name, T, b, h, c, indices


class StockBound:
    # Stock and actions are in units of b. Costs are in the original units.
    # rows[n] holds integer stock points strictly below the affine tail.
    def __init__(self, T, b, h, c):
        self.holding = b * h
        self.penalty = b * c
        self.rows = [[]]
        self.tested_vertices = 0
        for n in range(1, T + 1):
            # For a >= n-1 both successor stocks are in the next affine tail,
            # whose slope is nonnegative. For n=1 the prescribed order is zero.
            row = [min(self.candidate(n, s, a) for a in range(n)) for s in range(n)]
            self.rows.append(row)
            for s in range(n + 2):
                actions = range(n + 1) if n > 1 else (0,)
                slacks = [self.candidate(n, s, a) - self.value(n, s) for a in actions]
                require(min(slacks) == 0, f'Bellman vertex inequality or attainment failed at {(n, s)}')
                self.tested_vertices += len(slacks)

    def value(self, n, s):
        if s >= n:
            # No lost sales in the remaining n periods under zero orders.
            # Expected total ending stock is n*s minus sum(k/2, k=1,...,n).
            return self.holding * (n * s - F(n * (n + 1), 4))
        return self.rows[n][s]

    def candidate(self, n, s, a):
        after_high_demand = max(0, s - 1)
        stage = (self.holding * (s + after_high_demand) + self.penalty * max(0, 1 - s)) / 2
        future = (self.value(n - 1, s + a) + self.value(n - 1, after_high_demand + a)) / 2
        return stage + future

    def opening_bound(self, T):
        # Extend each charged-period row linearly between consecutive integers.
        # On [k,k+1] x [j,j+1], the Bellman slack is affine on both triangles
        # cut by s+a=k+j+1: successor stocks are s+a and max(0,s-1)+a.
        # For s<1 the second successor is simply a. The stored vertex inequalities
        # thus hold for every real stock and action. Beyond the enumerated vertices
        # the affine tail applies (large s), or increasing a cannot help (large a).
        # In the last period only the line a=0 is needed. At the empty root the
        # uncharged first period leaves successor stock a for either demand.
        return min(self.value(T, a) for a in range(T + 1))


def check_rule(solution, T, b, bound, lower, checks):
    H = T + 1
    occurrences = Counter({(0, 0): 1})
    widths = [1]
    rule = {}
    expected_rows = []
    trace = []
    for t in range(1, H + 1):
        actions = (0, 1) if t <= T else (0,)
        children = Counter()
        ties = 0
        values = []
        for (inventory, receipt), count in sorted(occurrences.items()):
            stock = inventory + receipt
            if t == 1:
                qs = [bound.value(T, a) for a in actions]
                value = lower
            else:
                n = H - t + 1
                qs = [bound.candidate(n, stock, a) for a in actions]
                value = bound.value(n, stock)
            require(min(qs) == value, f'Binary attainment failed at state {(t, inventory, receipt)}')
            chosen = actions[qs.index(value)]
            if solution.get('status')=='feasible':
                # The value column certifies the Bellman lower bound; the
                # action column is replayed independently at its own cost.
                row=solution['state_policy_and_bellman_table'][len(expected_rows)]
                chosen=next((a for a in actions if row['order']==encode_fraction(b*a)),None)
                require(chosen is not None,'Order outside the binary action domain')
            rule[t, inventory, receipt] = (chosen, value)
            ties += count * int(qs.count(value) > 1)
            values.append(value)
            candidates = [{'order': b * a, 'expected_stage_plus_continuation': q}
                          for a, q in zip(actions, qs)]
            expected_rows.append({'t': t, 'I': b * inventory, 'x': [b * receipt],
                                  'order': b * chosen, 'V': value, 'candidates': candidates})
            for a in actions:
                for d in (0, 1):
                    children[max(0, stock - d), a] += count
        width = sum(occurrences.values())
        next_width = sum(children.values())
        trace.append({'t': t, 'pre_demand_occurrences': width, 'distinct_states': len(occurrences),
                      'order_candidates_evaluated': width * len(actions),
                      'demand_children_evaluated': next_width, 'ties_at_occurrences': ties,
                      'minimum_state_value': min(values), 'maximum_state_value': max(values)})
        widths.append(next_width)
        occurrences = children
    same(solution['state_policy_and_bellman_table'], expected_rows, 'state_policy_and_bellman_table')
    same(solution['off_table_order'], 0, 'off_table_order')
    terminal = {'t': H + 1, 'terminal_occurrences': widths[-1], 'terminal_value': 0}
    if 'backward_iteration_trace' in solution: same(solution['backward_iteration_trace'], [terminal] + trace[::-1], 'backward_iteration_trace')
    candidate_count = sum(row['order_candidates_evaluated'] for row in trace)
    checks.append({'real_action_opening_lower_bound': lower,
                   'integer_bellman_vertices_checked': bound.tested_vertices,
                   'state_rows_checked': len(rule), 'candidate_evaluations_with_multiplicity': candidate_count,
                   'expanded_order_demand_widths': widths, 'backward_operating_passes': H})
    return rule, widths, candidate_count


def check_packed_paths(solution, T, b, h, c, rule, checks):
    """Independently evaluate each history from its parent's submitted state."""
    import base64
    import struct
    H = T + 1
    tree = solution['policy_tree']
    require(set(tree) == {'encoding','levels'} and
            tree['encoding'] == 'breadth-first little-endian uint8 inventory, pipeline, loss; uint16 period cost',
            'Unknown policy-tree representation')
    require(type(tree['levels']) is list and len(tree['levels']) == H, 'Wrong tree depth')
    amounts = int(b)
    previous = [(0,0,0)]
    forward, edge_sum = [], F(0)
    for t, encoded in enumerate(tree['levels'], 1):
        width = 1 << t
        require(type(encoded) is str and len(encoded) == 4*((5*width+2)//3), 'Wrong edge tape length')
        raw = base64.b64decode(encoded,validate=True)
        require(len(raw) == 5*width, 'Wrong edge count')
        next_level, cost_total = [], 0
        for j,(inventory,order,loss,cost) in enumerate(struct.iter_unpack('<BBBH',raw)):
            initial,receipt,prior_cost = previous[j//2]
            demand = amounts*(j%2)
            chosen,_ = rule[t,initial//amounts,receipt//amounts]
            require(order == chosen*amounts and (t <= T or order == 0), 'Order violates decision or terminal rule')
            require(inventory-loss == initial+receipt-demand and inventory*loss == 0, 'Inventory balance or loss complementarity fails')
            require(cost == int(h)*inventory+int(c)*loss, 'Incorrect edge cost')
            cost_total += cost
            next_level.append((inventory,order,prior_cost + (cost if t>1 else 0)))
        mean=F(cost_total,width)
        charged=mean if t>1 else F(0)
        edge_sum+=charged
        forward.append(dict(t=t,parents=width//2,children=width,expected_period_cost=mean,
                            expected_charged_cost=charged,cumulative_objective=edge_sum))
        previous=next_level
    if 'forward_replay_trace' in solution: same(solution['forward_replay_trace'],forward,'forward_replay_trace')
    leaves=len(previous)
    leaf_sum=F(sum(cost for _,_,cost in previous),leaves)
    require(leaf_sum==edge_sum,'Leaf and edge objectives differ')
    checks.append(dict(demand_paths_replayed=leaves,physical_edges_checked=2*leaves-2,
                       charged_edge_sum=edge_sum,charged_leaf_sum=leaf_sum))
    return edge_sum, leaf_sum, c*T*b/2


def replay_paths(solution, T, b, h, c, rule, checks):
    H = T + 1
    leaf_mass = F(1, 2 ** H)
    period_cost = [F(0) for _ in range(H + 1)]
    nodes = {}
    incoming_edges = {}
    leaf_ids = []
    path_totals = []
    zero_policy = F(0)
    for history in product((0, 1), repeat=H):
        inventory = receipt = node_id = 0
        origin = None
        path_cost = F(0)
        for t, d in enumerate(history, 1):
            action, value = rule[t, inventory, receipt]
            parent_mass = F(1, 2 ** (t - 1))
            nodes[node_id] = {'id': node_id, 't': t, 'I': b * inventory, 'x': [b * receipt],
                              'pipeline_from_order_node': origin, 'mass': parent_mass,
                              'charged_path_cost': path_cost, 'order': b * action, 'bellman_value': value}
            # The action is common to the two outcomes. Only the previous order
            # enters today's available stock. Each child receives today's order.
            stock = inventory + receipt
            after = max(0, stock - d)
            lost = max(0, d - stock)
            cost = b * (h * after + c * lost)
            charged = cost if t >= 2 else F(0)
            child = 2 * node_id + 1 + d
            incoming_edges[child] = {'parent': node_id, 'child': child, 't': t, 'support_index': d,
                                     'D': b * d, 'pre_demand_stock': b * stock, 'N': b * lost,
                                     'C': cost, 'charged_period': t >= 2,
                                     'mass_times_charged_cost': parent_mass * HALF * charged}
            period_cost[t] += leaf_mass * cost
            path_cost += charged
            origin, node_id = node_id, child
            inventory, receipt = after, action
        nodes[node_id] = {'id': node_id, 't': H + 1, 'I': b * inventory, 'x': [b * receipt],
                          'pipeline_from_order_node': origin, 'mass': leaf_mass,
                          'charged_path_cost': path_cost}
        leaf_ids.append(node_id)
        path_totals.append(path_cost)
        zero_policy += leaf_mass * c * b * sum(history[1:])
    ordered_nodes = [nodes[k] for k in sorted(nodes)]
    edges = [incoming_edges[k] for k in sorted(incoming_edges)]
    if 'policy_tree' in solution: same(solution['policy_tree'], {'nodes': ordered_nodes, 'edges': edges, 'terminal_ids': leaf_ids}, 'policy_tree')
    edge_sum = sum((e['mass_times_charged_cost'] for e in edges), F(0))
    leaf_sum = leaf_mass * sum(path_totals, F(0))
    forward = []
    cumulative = F(0)
    for t in range(1, H + 1):
        charged = period_cost[t] if t >= 2 else F(0)
        cumulative += charged
        forward.append({'t': t, 'parents': 2 ** (t - 1), 'children': 2 ** t,
                        'expected_period_cost': period_cost[t], 'expected_charged_cost': charged,
                        'cumulative_objective': cumulative})
    if 'forward_replay_trace' in solution: same(solution['forward_replay_trace'], forward, 'forward_replay_trace')
    total_mass = len(leaf_ids) * leaf_mass
    require(total_mass == 1 and cumulative == leaf_sum == edge_sum, 'Product-law objective sums disagree')
    require(zero_policy == c * T * b / 2, 'Zero-order replay disagrees with its analytic cost')
    checks.append({'demand_paths_replayed': len(leaf_ids), 'individual_path_mass': leaf_mass,
                   'total_leaf_mass': total_mass, 'expected_uncharged_first_cost': period_cost[1],
                   'expected_cost_by_period': period_cost[1:], 'charged_edge_sum': edge_sum,
                   'charged_leaf_sum': leaf_sum, 'zero_policy_path_sum': zero_policy})
    return ordered_nodes, edges, path_totals, edge_sum, leaf_sum, zero_policy


def check_small(certificate, b, h, c, lower, totals, checks):
    # On [0,b]^2 only u+v=b can cut the two-period piecewise affine cost.
    # Corners are evaluated directly under the joint law of the charged demands.
    corners = []
    for u, v in product((0, 1), repeat=2):
        expected = F(0)
        for d2, d3 in product((0, 1), repeat=2):
            balance2 = u - d2
            balance3 = max(0, balance2) + v - d3
            for balance in (balance2, balance3):
                expected += b * (h * max(0, balance) + c * max(0, -balance)) / 4
        corners.append({'orders': [b * u, b * v], 'cost': expected})
    require(min(row['cost'] for row in corners) == lower, 'Two-triangle minimum disagrees with stock bound')
    strict = h < c < 3 * h
    if strict:
        require(totals == [2 * h * b, h * b, F(0), c * b] * 2, 'Strict pulse path costs disagree')
    expected = {'corners': corners, 'strict_pulse_condition': strict,
                'charged_path_totals_in_lexicographic_demand_order': totals}
    same(without_prose(certificate, {'reason'}, 'two_period_certificate'), expected, 'two_period_certificate')
    checks.append({'two_triangle_corner_costs': [row['cost'] for row in corners],
                   'eight_charged_path_totals': totals})


def explicit_tree(case, sol, checks):
    """Replay both outcomes from each submitted pre-demand state using rational costs."""
    T, law = case['T'], case['demand_distribution']
    require(type(T) is int and 2<=T<=17 and case['L']==1 and case['I_0']==0 and case['x_0']==[0],
            'Unsupported opening state or lead time')
    b = law['support'][1]
    h,c = case['h'],case['c']
    require(law['kind']=='finite_support' and law['support']==[0,b] and law['probabilities']==[HALF,HALF]
            and all(type(v) is int and v>0 for v in (b,h,c)), 'Unsupported demand or costs')
    require(sol['inputs']==case and sol['instance_id']==case['instance_id'], 'Input mismatch')
    require(sol['status'] in ('feasible','optimal'), 'Unexpected status')
    require(sol['off_table_order']=='max(0,b-I-x[0]) for 1<=t<=T; 0 thereafter', 'Unknown off-table order')
    H=T+1
    bound=StockBound(T,F(b),F(h),F(c))
    lower=bound.opening_bound(T)
    tree=sol['policy_tree']
    require(tree['root']==1, 'Wrong root')
    def index(rows, key):
        result={key(row):row for row in rows}
        require(len(result)==len(rows),'Repeated policy entry')
        return result
    table=index(sol['state_policy_and_bellman_table'],lambda r:(r['t'],r['I'],tuple(r['x'])))
    nodes=index(tree['nodes'],lambda r:r['id'])
    leaves=index(tree['leaves'],lambda r:r['id'])
    require(len(nodes)==2**H-1 and len(leaves)==2**H,'Incomplete binary tree')
    def step(t, stock, order, demand):
        left=max(0,stock-demand)
        lost=max(0,demand-stock)
        cost=h*left+c*lost
        return dict(D=demand, probability='1/2', I_next=left, N=lost, x_next=[order], A_next=left+order,
                    C=cost, charged_cost=cost if t>1 else 0)
    at={1:(0,0,[],0)}
    total=F(0)
    used=set()
    forward=[]
    for t in range(1,H+1):
        after={}
        subtotal=F(0)
        for i,(inv,receipt,history,past) in at.items():
            row=nodes[i]
            key=(t,inv,(receipt,))
            decision=table[key]
            used.add(key)
            stock=inv+receipt
            action=decision['a']
            require(type(action) is int and action>=0 and action%b==0 and (t<=T or action==0), 'Unsupported order domain')
            require(decision['A']==stock and all(row[k]==decision[k] for k in ('I','x','a','A','t','value_exact'))
                    and row['history']==history and F(row['probability'])==F(1,len(at)), 'Inconsistent state or order')
            expected=lower if t==1 else bound.value(H-t+1,stock//b)
            require(F(row['value_exact'])==expected, 'Incorrect state value')
            require(len(row['branches'])==2, 'Missing demand branch')
            for j,dem in enumerate((0,b)):
                branch=step(t,stock,action,dem)
                child=2*i+j
                require(row['branches'][j]==dict(branch,child=child),'Demand transition mismatch')
                after[child]=(branch['I_next'],action,history+[dem],past+branch['charged_cost'])
                subtotal+=F(branch['charged_cost'],2*len(at))
        total+=subtotal
        forward.append(dict(t=t,node_count=len(at),probability_mass=1,
                            expected_charged_cost_exact=str(subtotal),cumulative_exact=str(total)))
        at=after
    require(used==set(table),'Extra policy rows')
    for i,(inv,receipt,history,past) in at.items():
        expected=dict(id=i,t=H+1,I=inv,x=[receipt],history=history,probability=str(F(1,len(at))),
                      total_charged_cost=past)
        require(leaves[i]==expected,'Terminal path mismatch')
    leaf=F(sum(row['total_charged_cost'] for row in leaves.values()),len(leaves))
    require(leaf==total>=lower,'Independent expected costs inconsistent')
    checks.append(dict(charged_edge_sum=total,charged_leaf_sum=leaf,physical_edges_checked=2*len(nodes),
                       real_action_opening_lower_bound=lower))
    require(sol['forward_replay_trace']==forward, 'Forward cost trace mismatch')
    back=index(sol['backward_iteration_trace'],lambda r:(r['t'],r['A']))
    require(set(back)==set(product(range(1,H+1),(0,b))),'Incomplete Bellman trace')
    for (t,stock),row in back.items():
        action=row['a']
        require(action==(b-stock if t<=T else 0),'Off-table order differs from backward trace')
        value=F(0)
        require(len(row['branches'])==2,'Missing continuation')
        for j,dem in enumerate((0,b)):
            branch=step(t,stock,action,dem)
            future=bound.value(H-t,branch['A_next']//b) if t<H else F(0)
            require(row['branches'][j]==dict(branch,continuation_exact=str(future)),'Continuation mismatch')
            value+=(branch['charged_cost']+future)*HALF
        require(F(row['value_exact'])==value,'Wrong Bellman value')
    if sol.get('objective') is not None:
        same(sol['objective'],total,'objective',True)
    if 'objective_exact' in sol:
        require(F(sol['objective_exact'])==total,'Exact objective mismatch')
    if sol['status']=='optimal':
        cert=sol['optimality_certificate']
        require(F(cert['lower_bound_exact'])==lower==total==F(cert['upper_bound_exact'])
                and cert['gap']==0,'Incorrect optimality certificate')
    return total,lower


def verify(case, solution, checks):
    if isinstance(solution.get('policy_tree'),dict) and 'root' in solution['policy_tree']:
        return explicit_tree(case,solution,checks)
    name, T, b, h, c, indices = instance_data(case, checks)
    H = T + 1
    require(type(solution) is dict, 'Solution must be an object')
    same(solution.get('instance_id'), name, 'solution.instance_id')
    require(solution.get('status') in ('feasible','optimal'),'solution.status')
    fields = set('instance_id status objective objective_exact exact_encoding inputs indices demand_process printed_initial operating_root optimality_certificate state_policy_and_bellman_table off_table_order dimensions backward_iteration_trace forward_replay_trace policy_tree scope'.split())
    if T == 2:
        fields.add('two_period_certificate')
    if set(solution)=={'instance_id','status','objective','objective_exact','exact_encoding','state_policy_and_bellman_table','off_table_order'} and T!=17:
        bound=StockBound(T,b,h,c)
        lower=bound.opening_bound(T)
        rule,_,_=check_rule(solution,T,b,bound,lower,checks)
        _,_,_,edge_sum,leaf_sum,zero_policy=replay_paths(solution,T,b,h,c,rule,checks)
        require(edge_sum==leaf_sum and lower<=min(edge_sum,zero_policy), 'Policy cost is inconsistent')
        same(solution['objective'],edge_sum,'objective',True)
        require(F(solution['objective_exact'])==edge_sum,'Exact objective')
        return edge_sum,lower
    require(set(solution) == fields, 'Unexpected or missing solution fields')
    without_prose(solution, {'exact_encoding', 'scope'}, 'solution')
    same(solution['inputs'], {'T': T, 'L': 1, 'h': h, 'c': c, 'support': [F(0), b],
                              'probabilities': [HALF, HALF]}, 'inputs')
    same(solution['indices'], indices, 'indices')
    same(solution['demand_process'], {'periods': H, 'independent': True, 'common_support': [F(0), b],
                                      'common_probabilities': [HALF, HALF], 'mean': b / 2,
                                      'third_moment': b ** 3 / 2}, 'demand_process')
    same(solution['printed_initial'], {'index': 0, 'I_0': 0, 'x_0': [0]}, 'printed_initial')
    same(without_prose(solution['operating_root'], {'derivation'}, 'operating_root'),
         {'index': 1, 'I': 0, 'x': [0]}, 'operating_root')
    bound = StockBound(T, b, h, c)
    lower = bound.opening_bound(T)
    rule, widths, candidate_count = check_rule(solution, T, b, bound, lower, checks)
    if T == 17:
        edge_sum, leaf_sum, zero_policy = check_packed_paths(solution, T, b, h, c, rule, checks)
        node_widths={t:2**(t-1) for t in range(1,H+2)}
        node_count=sum(node_widths.values())
        E=node_count-1
        ordering_nodes=sum(node_widths[t] for t in range(1,T+1))
        terminal_count=node_widths[H+1]
    else:
        nodes, edges, totals, edge_sum, leaf_sum, zero_policy = replay_paths(solution, T, b, h, c, rule, checks)
        E, node_count, terminal_count=len(edges), len(nodes),len(totals)
        ordering_nodes=sum(n['t']<=T for n in nodes)
        node_widths=Counter(n['t'] for n in nodes)
    require(edge_sum == leaf_sum == lower <= zero_policy, 'Feasible rule fails optimality or zero-policy bound')
    same(solution['objective'], lower, 'objective', True)
    same(solution['objective_exact'], lower, 'objective_exact')
    proof = without_prose(solution['optimality_certificate'], {'deferral', 'rounding', 'bellman', 'attainment'},
                         'optimality_certificate')
    same(proof, {'continuous_lower_bound': lower, 'policy_edge_sum_upper_bound': edge_sum,
                 'policy_leaf_sum_upper_bound': leaf_sum, 'gap': edge_sum - lower,
                 'zero_order_policy_cost': zero_policy}, 'optimality_certificate')
    dimensions = {'demand_tree_level_widths': [node_widths[t] for t in range(1, H + 2)],
                  'demand_tree_nodes': node_count, 'demand_tree_edges': E,
                  'ordering_history_nodes': ordering_nodes, 'terminal_demand_histories': terminal_count,
                  'state_loss_cost_scalar_records': 2 * node_count + 2 * E,
                  'physical_local_identities_count': 3 * E, 'expanded_order_demand_level_widths': widths,
                  'expanded_order_demand_occurrences': sum(widths), 'bellman_candidates_evaluated': candidate_count,
                  'state_rule_rows': len(rule), 'equivalent_indicator_formulation_counts_only': {
                      'continuous_variables': ordering_nodes + 2 * E, 'binary_variables': E,
                      'balance_rows': E, 'indicators': 2 * E}}
    same(solution['dimensions'], dimensions, 'dimensions')
    checks.append({'dimensions_checked': dimensions, 'exact_optimum': lower,
                   'exact_optimum_per_unit_b': lower / b, 'optimality_gap': edge_sum - lower})
    if T == 2:
        check_small(solution['two_period_certificate'], b, h, c, lower, totals, checks)


def verify_documents(instance, solution_doc):
    report = {'instance_id': None, 'passed': False, 'checks': [], 'limitations': [
        'The verifier covers the ten named generator profiles, one instance per invocation. A seed and within-tier sampling uniqueness require batch evidence.',
        'The opening-state inference uses the supplied stationarity and first-period cost premises. The action-domain conclusion requires nonnegative amounts admitting 0 and b.',
        'The measurements concern the supplied certificate in the frozen serialization. Source attribution, descriptive prose, provenance and wall-clock time are outside these checks.'
    ]}
    try:
        case = read_json(instance)
        if type(case) is dict and type(case.get('instance_id')) is str:
            report['instance_id'] = case['instance_id']
        solution = read_json(solution_doc)
        result=verify(case, solution, report['checks'])
        if result is not None:
            cost,bound=result
            report.update(feasibility_passed=True,optimality_passed=cost==bound,
                          objective=float(cost),objective_exact=str(cost))
        report['passed'] = True
    except (OSError, ValueError, KeyError, TypeError, ArithmeticError, IndexError, RecursionError) as error:
        report['checks'].append({'error': str(error), 'error_type': type(error).__name__})
    return json.loads(json.dumps(report, default=encode_fraction, allow_nan=False))
