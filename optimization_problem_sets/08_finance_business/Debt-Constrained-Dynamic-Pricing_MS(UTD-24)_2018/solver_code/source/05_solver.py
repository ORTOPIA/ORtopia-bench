import argparse
import heapq
import json
import sys
import time
from fractions import Fraction as F
from math import comb
from pathlib import Path


ZERO = F(0)
ONE = F(1)


class Unsupported(ValueError):
    pass


def require(ok, message):
    if not ok:
        raise ValueError(message)


def ensure(ok, message):
    if not ok:
        raise ArithmeticError(message)


def unique(pairs):
    obj = {}
    for key, value in pairs:
        require(key not in obj, 'duplicate key ' + key)
        obj[key] = value
    return obj


def bad_number(token):
    raise ValueError('invalid JSON number ' + token)


def number(x):
    require(type(x) in (int, F), 'expected finite JSON number')
    return F(x)


def literal(actual, expected):
    if type(actual) is not type(expected):
        return False
    if type(expected) is dict:
        return actual.keys() == expected.keys() and all(literal(actual[k], v) for k, v in expected.items())
    if type(expected) is list:
        return len(actual) == len(expected) and all(literal(x, y) for x, y in zip(actual, expected))
    return actual == expected


class Model:
    def __init__(self, data):
        self.T, self.Y = T, Y = data['T'], data['Y']
        require(all(type(i) is int and i >= 1 for i in (T, Y)), 'T and initial Y must be positive integers')
        self.B = number(data['B'])
        price, law = data['price'], data['wtp']
        require(type(price) is dict and set(price) == {'lower', 'upper'}, 'invalid price object')
        self.l = number(price['lower'])
        top = price['upper']
        require(type(top) is dict, 'invalid upper endpoint')
        infinite = top == {'kind': 'positive_infinity'}
        require(infinite or (set(top) == {'kind', 'value'} and top['kind'] == 'finite'), 'invalid endpoint tag')
        require(type(law) is dict and type(law.get('family')) is str, 'invalid WTP object')
        if law['family'] != 'uniform':
            raise Unsupported('no survival-function backend for this WTP family')
        require(set(law) == {'family', 'lower', 'upper'}, 'invalid uniform WTP object')
        self.a, self.c = number(law['lower']), number(law['upper'])
        require(self.a < self.c, 'uniform support must have positive width')
        require(not infinite, 'bounded uniform WTP violates interior positivity on an unbounded interval')
        self.u = number(top['value'])
        require(self.l <= self.u and (self.l == self.u or self.u <= self.c), 'invalid interval or interior positivity failure')
        derived = data['derived']
        survival = derived['lambda']
        require(type(survival) is dict and set(survival) == {'family', 'lower', 'upper'} and survival['family'] == 'uniform_survival', 'invalid survival encoding')
        require(number(survival['lower']) == self.a and number(survival['upper']) == self.c, 'survival and WTP endpoints disagree')
        self.nodes = nodes = derived['history_nodes']
        active_count = sum(comb(T, k) for k in range(1, min(T, Y) + 1))
        require(type(nodes) is list and len(nodes) == 2 * active_count + 1, 'wrong full tree size')
        pending = [('', Y)]
        self.active, self.leaves, self.children = [], [], []
        self.h, self.y = [], []
        for i, (history, y) in enumerate(pending):
            t = 1 + len(history)
            left = right = None
            if t <= T and y > 0:
                self.active.append(i)
                left = len(pending)
                right = left + 1
                pending.extend(((history + '0', y), (history + '1', y - 1)))
            else:
                self.leaves.append(i)
            expected = dict(id=i, history=history, stage=t, inventory=y, no_sale_child=left, sale_child=right)
            require(literal(nodes[i], expected), 'bad history record ' + str(i))
            self.children.append((left, right))
            self.h.append(T + 1 - t)
            self.y.append(y)
        indices = dict(selling_stages=list(range(1, T + 1)), value_stages=list(range(1, T + 2)),
                       inventory_counts=list(range(Y + 1)), active_ids=self.active, leaf_ids=self.leaves)
        require(literal(derived['indices'], indices), 'inconsistent index arrays')
        self.canonical = self.l == self.a == 0 and self.u == self.c
        self.revenue, self.revenue_price = {}, {}
        if self.l >= 0:
            self.build_revenue_table()

    def q(self, p):
        return min(ONE, max(ZERO, (self.c - p) / (self.c - self.a)))

    def cap(self, i, b):
        return max(ZERO, min(self.h[i], self.y[i]) * max(ZERO, self.u) - b)

    def build_revenue_table(self):
        # Optimize q(p)(p-d) on every affine piece of the uniform survival law.
        R = self.revenue
        for y in range(self.Y + 1):
            R[0, y] = ZERO
        for h in range(1, self.T + 1):
            R[h, 0] = ZERO
            for y in range(1, self.Y + 1):
                d = R[h - 1, y] - R[h - 1, y - 1]
                candidates = {min(self.u, max(self.l, x)) for x in (self.l, self.u, self.a, self.c, (self.c + d) / 2)}
                p = max(candidates, key=lambda x: (self.q(x) * (x - d), -x))
                self.revenue_price[h, y] = p
                R[h, y] = R[h - 1, y] + self.q(p) * (p - d)


def evaluate(m, ids, b, prices):
    root = ids[0]
    debt, mass, sale_prob, value = {root: b}, {root: ONE}, {}, {}
    forward, total_mass = ZERO, ZERO
    for i in ids:
        left, right = m.children[i]
        if left is None:
            payoff = max(ZERO, -debt[i])
            value[i] = payoff
            total_mass += mass[i]
            forward += mass[i] * payoff
            continue
        p = prices[i]
        ensure(m.l <= p <= m.u, 'infeasible price')
        q = m.q(p)
        sale_prob[i] = q
        debt[left], debt[right] = debt[i], debt[i] - p
        mass[left], mass[right] = mass[i] * (1 - q), mass[i] * q
    for i in reversed(ids):
        if i in sale_prob:
            left, right = m.children[i]
            q = sale_prob[i]
            value[i] = (1 - q) * value[left] + q * value[right]
    ensure(total_mass == 1 and value[root] == forward, 'forward and backward evaluation disagree')
    return debt, mass, sale_prob, value, forward


def one_unit(m, h, b):
    if b <= 0:
        return m.revenue_price[h, 1], m.revenue[h, 1] - b
    if b >= m.c:
        return m.c, ZERO
    s = ZERO
    for j in range(1, h + 1):
        p = min(m.c, (m.c + b + s) / 2)
        s += (1 - p / m.c) * (p - b - s)
    return p, s


def analytic_solution(m):
    if not m.canonical or m.Y > 2:
        return None
    c, B = m.c, m.B
    two = {0: max(ZERO, -B)}
    selector, stages = {}, []
    if m.Y == 2:
        for h in range(1, m.T + 1):
            if B <= 0:
                two[h], selector[h] = m.revenue[h, 2] - B, m.revenue_price[h, 2]
            elif B >= min(2, h) * c:
                two[h], selector[h] = ZERO, c
            elif B >= c:
                return None
            else:
                previous = two[h - 1]
                k = m.revenue[h - 1, 1] - previous
                p = min(c, max(B, (c + B - k) / 2))
                gain = (1 - p / c) * (p - B + k)
                x = min(B, c / 2)
                upper = max(ZERO, k) * x * (1 - x / c) / B
                if upper > gain:
                    return None
                selector[h], two[h] = p, previous + gain
                stages.append(dict(remaining_periods=h, previous_two_unit_value=previous,
                                   previous_one_unit_revenue=m.revenue[h - 1, 1], gain_upper_on_0_to_B=upper,
                                   maximizing_price_on_B_to_c=p, attained_gain=gain, value=two[h]))
    prices, bounds, balances = {}, {}, {0: B}
    for i in m.active:
        b, y, h = balances[i], m.y[i], m.h[i]
        if b <= 0:
            p, v = m.revenue_price[h, y], m.revenue[h, y] - b
        elif b >= min(y, h) * c:
            p, v = c, ZERO
        elif y == 1:
            p, v = one_unit(m, h, b)
        else:
            ensure(y == 2 and b == B, 'invalid two-unit state')
            p, v = selector[h], two[h]
        prices[i], bounds[i] = p, v
        left, right = m.children[i]
        balances[left], balances[right] = b, b - p
    return prices, bounds, {'method': 'exact Bellman quadratics and convex secant dominance', 'two_unit_stages': stages}


def subtree(m, root):
    ids = [root]
    for i in ids:
        left, right = m.children[i]
        if left is not None:
            ids.extend((left, right))
    return ids


def selected_policy(m, ids, initial_debt, proposed):
    balances = {ids[0]: initial_debt}
    prices = {}
    for i in ids:
        left, right = m.children[i]
        if left is None:
            continue
        b = balances[i]
        p = proposed[i]
        if m.l >= 0 and b <= 0:
            p = m.revenue_price[m.h[i], m.y[i]]
        elif m.u >= 0 and b >= min(m.h[i], m.y[i]) * m.u:
            p = m.u
        prices[i] = p
        balances[left], balances[right] = b, b - p
    return prices


def box_upper(m, ids, free, b, low, high):
    # Only the lower endpoint of each debt interval enters the leaf upper bound.
    smallest_debt = {ids[0]: b}
    for j, i in enumerate(free):
        left, right = m.children[i]
        smallest_debt[left] = smallest_debt[i]
        smallest_debt[right] = smallest_debt[i] - high[j]
    values = {i: max(ZERO, -smallest_debt[i]) for i in ids if m.children[i][0] is None}
    for j in reversed(range(len(free))):
        i = free[j]
        left, right = m.children[i]
        delta = values[right] - values[left]
        values[i] = values[left] + max(m.q(low[j]) * delta, m.q(high[j]) * delta)
    return min(m.cap(ids[0], b), values[ids[0]])


def bound_subtree(m, root, b, inherited, deadline, split_limit):
    ids = subtree(m, root)
    free = [i for i in ids if m.children[i][0] is not None]
    best_prices = selected_policy(m, ids, b, inherited)
    best = evaluate(m, ids, b, best_prices)[-1]
    low, high = (m.l,) * len(free), (m.u,) * len(free)
    upper = box_upper(m, ids, free, b, low, high)
    eps = max(ONE, m.cap(root, b)) / 10**6
    queue = [(-upper, 1, low, high)]
    splits = []
    reason = 'bound'
    while queue and -queue[0][0] > best + eps:
        if time.monotonic() >= deadline:
            reason = 'time_budget'
            break
        if len(splits) >= split_limit or len(queue) >= 10000:
            reason = 'box_budget'
            break
        _, label, low, high = heapq.heappop(queue)
        j = max(range(len(free)), key=lambda k: high[k] - low[k])
        ensure(low[j] < high[j], 'inconsistent singleton box')
        mid = (low[j] + high[j]) / 2
        left_high = high[:j] + (mid,) + high[j + 1:]
        right_low = low[:j] + (mid,) + low[j + 1:]
        splits.append(label)
        for child, lo, hi in ((2 * label, low, left_high), (2 * label + 1, right_low, high)):
            cap = box_upper(m, ids, free, b, lo, hi)
            if cap <= best:
                continue
            middle = {i: (a + z) / 2 for i, a, z in zip(free, lo, hi)}
            candidate = selected_policy(m, ids, b, middle)
            value = evaluate(m, ids, b, candidate)[-1]
            # A convention can improve a midpoint outside this particular box.
            # It is always a feasible policy for the full subtree.
            if value > best:
                best_prices, best = candidate, value
            if cap > best:
                heapq.heappush(queue, (-cap, child, lo, hi))
    upper = max(best, -queue[0][0]) if queue else best
    return best_prices, upper, {'root': root, 'initial_debt': b, 'split_labels': splits,
                               'stop': reason, 'feasible_at_stop': best, 'upper': upper}


def general_solution(m):
    # Reoptimize each conditional problem starting with the inherited policy.
    # Ancestor decisions and hence this subtree's initial debt are already fixed.
    start = time.monotonic()
    count = len(m.active)
    prices = dict.fromkeys(m.active, (m.l + m.u) / 2)
    debt, bounds, records = {0: m.B}, {}, []
    for j, i in enumerate(m.active, 1):
        deadline = start + 600 * j / count
        candidate, bounds[i], record = bound_subtree(m, i, debt[i], prices, deadline, 200000 // count)
        prices.update(candidate)
        records.append(record)
        left, right = m.children[i]
        debt[left], debt[right] = debt[i], debt[i] - prices[i]
    return prices, bounds, {'method': 'rational full-subtree continuous interval bounds',
                            'subtrees': records, 'box_replay': 'Start label 1 on the full product. In subtree breadth-first active order, halve the first widest interval. Children 2j and 2j+1 take the low and high halves. The listed splits define the entire covering partition.',
                            'seconds_budget': 600, 'total_split_budget': 200000, 'queue_limit_per_subtree': 10000}


def debt_tree_parameters(data):
    from fractions import Fraction
    D=1<<30;T=data["T"]
    if type(T) is not int or T<=0 or data["Y"]!=2:raise ValueError("Expected two items over a positive horizon")
    c=Fraction(str(data["wtp"]["upper"]));debt=Fraction(str(data["B"]))
    if c<=0 or not 0<debt<c or data["wtp"]!={"family":"uniform","lower":0,"upper":data["wtp"]["upper"]}:raise ValueError("Invalid willingness-to-pay distribution or opening debt")
    if data["price"]!={"lower":0,"upper":{"kind":"finite","value":data["wtp"]["upper"]}}:raise ValueError("Invalid price domain")
    expected={"lambda":{"family":"uniform_survival","lower":0,"upper":data["wtp"]["upper"]},
              "history_tree":{"order":"stage, then first-sale stage; zero denotes no prior sale","active_prices":T*(T+1)//2,"branches":"no sale or one sale until stockout"}}
    if data["derived"]!=expected:raise ValueError("Inconsistent two-item sales tree")
    b=debt*D/c
    if b.denominator!=1:raise ValueError("Opening debt is off the registered grid")
    return T,c,int(b),D


def debt_policy(T,b,D):
    import numpy as np
    # Money is measured in units of c/D. Directed division rounds candidate
    # Bellman values down, giving attainable lower bounds at every horizon.
    one=two=0;single=[0];first=[0]
    for h in range(1,T+1):
        def best_price(numerator,minimum):
            return min(D,max(minimum,numerator//2))
        p=best_price(D+one,0);r=best_price(D+b-one+two,b)
        single.append(p);first.append(r)
        two=(r*two+(D-r)*(r-b+one))//D
        one=(p*one+(D-p)*p)//D
    price=np.empty(T*(T+1)//2,dtype="<u4")
    for t in range(1,T+1):
        offset=t*(t-1)//2;h=T+1-t
        price[offset]=first[h];price[offset+1:offset+t]=single[h]
    return price


def continuous_debt_upper(T,b,D):
    from fractions import Fraction as F
    one=two=0;B=F(b,D)
    # The uniform Bellman quadratic covers sales above the outstanding debt.
    # Below it, the one-unit continuation is convex in debt. Its chord runs
    # from the ordinary one-unit revenue to at most the previous two-unit value.
    x=min(B,F(1,2));chord=x*(1-x)/B
    def ceil_grid(value):return -((-value.numerator*D)//value.denominator)
    for _ in range(T):
        R,V=F(one,D),F(two,D)
        p=min(1,max(B,(1+B+V-R)/2))
        above=V+(1-p)*(p-B+R-V)
        below=V+chord*max(0,R-V)
        two=ceil_grid(max(V,above,below))
        one=ceil_grid(R+(1-R)**2/4)
    return two


def audit_debt_policy(data,prices):
    from fractions import Fraction as F
    import numpy as np
    T,c,b,D=debt_tree_parameters(data);A=T*(T+1)//2
    if len(prices)!=A or int(prices.max())>D or int(prices.min())<0:raise ValueError("Invalid history price")
    offset=np.arange(T,dtype=np.int64);offset=offset*(offset+1)//2
    first=prices[offset].astype(np.int64)
    # Evaluate the policy for every first-sale history in both directions
    # of rounding. The terminal payoff applies limited liability after stockout.
    low=np.maximum(0,first-b);high=low.copy();L=H=0
    for t in range(T,0,-1):
        p=int(first[t-1]);lo=int(low[t-1]);hi=int(high[t-1])
        L=(p*L+(D-p)*lo)//D;H=(p*H+(D-p)*hi+D-1)//D
        row=prices[offset[t-1]+1:offset[t-1]+t].astype(np.int64)
        sale=np.maximum(0,first[:t-1]+row-b)
        low[:t-1]=(row*low[:t-1]+(D-row)*sale)//D
        high[:t-1]=(row*high[:t-1]+(D-row)*sale+D-1)//D
    upper=continuous_debt_upper(T,b,D)
    if L>min(H,upper):raise ArithmeticError("Empty policy interval")
    return [str(F(v,D)*c) for v in (L,min(H,upper),upper)]


def solve_debt_tree(data):
    import base64,zlib
    from fractions import Fraction
    T,c,b,D=debt_tree_parameters(data)
    prices=debt_policy(T,b,D)
    low,high,upper=audit_debt_policy(data,prices)
    return dict(instance_id=data["instance_id"],status="feasible_policy_with_certified_equity_bounds",
                prices_in_units_of_c_over_2pow30=base64.b64encode(zlib.compress(prices.tobytes(),6)).decode(),
                feasible_equity_interval=[low,high],global_upper_bound=upper,absolute_gap_bound=str(Fraction(upper)-Fraction(low)))




def _debt_exact_policy(data,budget=3600.,warm=None,checkpoint=None,deadline=None):
    """The exact prices and value are a short arithmetic program, not rounded prices."""
    from fractions import Fraction
    import math,os,time
    start=time.monotonic()
    end=min(start+budget,float(os.getenv('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')),
            deadline if deadline is not None else math.inf)
    T,c,b,grid=debt_tree_parameters(data)
    precision=96
    denominator=1<<precision
    B=b*(denominator//grid)
    one_low=one_high=two_low=two_high=0
    minimum_margin=None
    layer_start=start
    last_layer=start
    for h in range(1,T+1):
        layer_start=time.monotonic()
        if layer_start>=end:
            raise TimeoutError('Exact debt-price proof reached its time budget')
        if 2*B>denominator:
            margin=(denominator-B)**2-B*(one_high-two_low)
            minimum_margin=margin if minimum_margin is None else min(minimum_margin,margin)
            if margin<0:
                return None
        divisor=4*denominator
        def one(x):
            return 4*denominator*x+(denominator-x)**2
        def two(v,r):
            p=min(2*denominator,max(2*B,denominator+B+v-r))
            return 2*p*v+(2*denominator-p)*(p-2*B+2*r)
        next_two_low=two(two_low,one_low)//divisor
        next_two_high=(two(two_high,one_high)+divisor-1)//divisor
        one_low=one(one_low)//divisor
        one_high=(one(one_high)+divisor-1)//divisor
        two_low,two_high=next_two_low,next_two_high
        last_layer=time.monotonic()
    low=Fraction(two_low,denominator)*c
    high=Fraction(two_high,denominator)*c
    policy=dict(encoding='exact_uniform_two_item_bellman_v1',horizon=T,
                normalized_opening_debt=str(Fraction(b,grid)),price_scale=str(c),
                active_sales_histories=T*(T+1)//2,
                base_case='R[0]=V[0]=0',remaining_periods='h=horizon+1-stage',
                one_item_price='(1+R[h-1])/2',
                first_sale_price='clip((1+B+V[h-1]-R[h-1])/2,B,1)',
                one_item_update='R[h]=R[h-1]+(1-R[h-1])^2/4',
                two_item_update='V[h]=p*V[h-1]+(1-p)*(p-B+R[h-1])',
                exact_equity='price_scale*V[horizon]')
    certificate=dict(encoding='exact_debt_dominance_induction_v1',layers_verified=T,display_precision_bits=precision,
                     positive_debt_price_dominance='convexity_chord_at_debt' if minimum_margin is None else 'convexity_chord_vs_interior_quadratic',
                     minimum_induction_margin=None if minimum_margin is None else str(Fraction(minimum_margin,denominator**2)),
                     exact_primal_and_dual_value='price_scale*V[horizon]',
                     terminal_bound_equality_proven=True)
    answer=dict(instance_id=data['instance_id'],status='optimal_exact_all_histories',exact_price_policy=policy,
                optimal_equity_display_interval=[str(low),str(high)],global_upper_bound=str(high),
                objective_value=float((low+high)/2),certified_relative_gap=0.,absolute_gap_bound='0',
                optimality_certificate=certificate,
                solver_metadata=dict(proof_scope='entire continuous-price two-item source Bellman model',
                                     global_optimality_proven=True,optimization_budget_exhausted=False,
                                     last_optimization_elapsed_seconds=last_layer-start,search_deadline_monotonic=end,
                                     search_last_stage_start_monotonic=layer_start,search_last_stage_return_monotonic=last_layer,
                                     actual_counts={'variables':T*(T+1)//2,'constraints':T*(T+1)},
                                     exact_price_histories=T*(T+1)//2,exact_value_representation='nested rational arithmetic DAG'))
    if warm and 'prices_in_units_of_c_over_2pow30' in warm:
        old_fields=('instance_id','status','prices_in_units_of_c_over_2pow30','feasible_equity_interval','global_upper_bound','absolute_gap_bound')
        answer['legacy_grid_witness']={field:warm[field] for field in old_fields}
    return answer


def solve(data, instance_id):
    if "history_tree" in data["derived"]:
        exact=_debt_exact_policy(data)
        return exact if exact is not None else solve_debt_tree(data)
    m = Model(data)
    ids = list(range(len(m.nodes)))
    witness = None
    if m.canonical:
        price = m.c / 2
        witness = evaluate(m, ids, m.B, dict.fromkeys(m.active, price))[-1]
        independent = sum(F(comb(m.T, k), 2**m.T) * max(ZERO, min(k, m.Y) * price - m.B) for k in range(m.T + 1))
        ensure(witness == independent, 'binomial witness discrepancy')
    solution = analytic_solution(m)
    analytic = solution is not None
    if not analytic:
        solution = general_solution(m)
    prices, bounds, proof = solution
    debt, mass, q, value, forward = evaluate(m, ids, m.B, prices)
    actions, leaves = [], []
    all_exact = all_within = True
    M = min(m.T, m.Y)
    for i in ids:
        ensure(m.B - M * max(ZERO, m.u) <= debt[i] <= m.B - M * min(ZERO, m.l), 'debt bound failure')
        ensure(ZERO <= value[i] <= m.cap(i, debt[i]), 'conditional equity bound failure')
        if i not in prices:
            leaves.append(dict(id=i, history=m.nodes[i]['history'], debt=debt[i], probability=mass[i], equity=value[i]))
            continue
        upper = bounds[i]
        gap = upper - value[i]
        eps = max(ONE, m.cap(i, debt[i])) / 10**6
        ensure(gap >= 0 and (not analytic or gap == 0), 'conditional certificate discrepancy')
        all_exact = all_exact and gap == 0
        all_within = all_within and gap <= eps
        actions.append(dict(id=i, history=m.nodes[i]['history'], stage=m.nodes[i]['stage'], inventory=m.y[i],
                            debt=debt[i], probability=mass[i], price=prices[i], sale_probability=q[i],
                            conditional_value=value[i], conditional_upper=upper, absolute_gap=gap, tolerance=eps))
    root_gap = bounds[0] - forward
    root_eps = max(ONE, m.cap(0, m.B)) / 10**6
    if all_exact:
        status = 'optimal_exact_all_histories'
    elif all_within:
        status = 'epsilon_optimal_all_histories'
    elif root_gap <= root_eps:
        status = 'root_within_tolerance_some_conditional_gaps_open'
    else:
        status = 'feasible_with_global_bounds_gap_open'
    proof.update(lower_bound=forward, upper_bound=bounds[0], absolute_gap=root_gap, tolerance=root_eps,
                 leaf_probability_sum=sum(mass[i] for i in m.leaves), forward_equity=forward,
                 backward_equity=value[0], constant_half_price_witness=witness,
                 active_histories=len(m.active), total_histories=len(ids), boundary_leaves=leaves)
    return dict(instance_id=instance_id, status=status, objective=forward, actions=actions, certificate=proof,
                number_format='Exact monetary amounts, probabilities and bounds are rational strings n or n/d.')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    sys.set_int_max_str_digits(0)
    instance_id = None
    try:
        with args.instance.open(encoding='utf-8') as source:
            data = json.load(source, parse_float=F, parse_constant=bad_number, object_pairs_hook=unique)
        require(type(data) is dict, 'expected instance object')
        instance_id = data.get('instance_id')
        if instance_id is None and isinstance(data.get('metadata'), dict):
            instance_id = data['metadata'].get('instance_id')
        require(type(instance_id) is str and bool(instance_id), 'missing instance_id')
        result = solve(data, instance_id)
    except Unsupported as error:
        result = dict(instance_id=instance_id, status='unsupported_input_family', actions=[], certificate={'reason': str(error)})
    except (ValueError, TypeError, KeyError, IndexError) as error:
        result = dict(instance_id=instance_id, status='invalid_input', actions=[], certificate={'reason': str(error)})
    except ArithmeticError as error:
        result = dict(instance_id=instance_id, status='internal_certificate_failure', actions=[], certificate={'reason': str(error)})
    with args.output.open('w', encoding='utf-8') as output:
        json.dump(result, output, default=str, ensure_ascii=True, allow_nan=False, separators=(',', ':'))
        output.write('\n')


if __name__ == '__main__':
    main()
