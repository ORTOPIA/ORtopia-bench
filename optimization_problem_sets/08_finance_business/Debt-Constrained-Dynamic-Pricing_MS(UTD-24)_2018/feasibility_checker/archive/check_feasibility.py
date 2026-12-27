import json
from decimal import Decimal
from fractions import Fraction as F
from math import comb
from pathlib import Path
from random import Random


ZERO = F(0)
ONE = F(1)
LOW = (26, 44)
MID = (48, 62)
HIGH = (65, 70)
# Horizon, first seed offset, case bands, and accepted (A, N, L, H, variables, constraints).
TIERS = {
    'small': (3, 0, (LOW, MID, HIGH), (6, 13, 7, 10, 57, 51)),
    'medium': (6, 3, (LOW, MID, (64, 64), HIGH), (21, 43, 22, 56, 192, 171)),
    'large': (10, 7, (LOW, MID, HIGH), (55, 111, 56, 220, 498, 443)),
}
SCOPE = 'Certification covers one supplied case of the frozen ten-case, two-unit Uniform[0,c] generator.'
ACTION_FIELDS = 'id history stage inventory debt probability price sale_probability conditional_value conditional_upper absolute_gap tolerance'
LEAF_FIELDS = 'id history debt probability equity'
STAGE_FIELDS = 'remaining_periods previous_two_unit_value previous_one_unit_revenue gain_upper_on_0_to_B maximizing_price_on_B_to_c attained_gain value'
PROOF_FIELDS = 'method two_unit_stages lower_bound upper_bound absolute_gap tolerance leaf_probability_sum forward_equity backward_equity constant_half_price_witness active_histories total_histories boundary_leaves'


def need(condition, message):
    if not condition:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, 'duplicate JSON key ' + key)
        result[key] = value
    return result


def bad_constant(token):
    raise ValueError('nonfinite JSON constant ' + token)


DECODER = dict(object_pairs_hook=unique, parse_float=Decimal,
               parse_int=lambda token: int(Decimal(token)), parse_constant=bad_constant)


def layout(obj, fields, where):
    need(type(obj) is dict and set(obj) == set(fields.split()), where + ' has incorrect fields')


def identical(actual, expected):
    if type(actual) is not type(expected):
        return False
    if isinstance(expected, dict):
        return actual.keys() == expected.keys() and all(identical(actual[k], v) for k, v in expected.items())
    if isinstance(expected, list):
        return len(actual) == len(expected) and all(identical(a, b) for a, b in zip(actual, expected))
    return actual == expected


def amount(actual, expected, where):
    need(type(actual) in (int, Decimal) and actual == expected, where + ' differs from the generated numeric input')


def rational(text, where):
    need(type(text) is str, where + ' must be an exact rational string')
    numerator, slash, denominator = text.partition('/')
    digits = numerator[1:] if numerator.startswith('-') else numerator
    need(digits.isascii() and digits.isdigit(), where + ' has an invalid numerator')
    if slash:
        need(denominator.isascii() and denominator.isdigit(), where + ' has an invalid denominator')
        divisor = int(Decimal(denominator))
        need(divisor > 0, where + ' has a zero denominator')
    else:
        divisor = 1
    # Decimal construction from digits is exact and also handles long emitted integers.
    return F(int(Decimal(numerator)), divisor)


def amounts(row, expected, where):
    for key, value in expected.items():
        label = where + '.' + key
        need(rational(row[key], label) == value, label + ' disagrees with exact reconstruction')


def index_rows(rows, key, ids, fields, where):
    need(type(rows) is list and len(rows) == len(ids), where + ' has incorrect record count')
    result = {}
    for row in rows:
        layout(row, fields, where)
        index = row[key]
        need(type(index) is int and index in ids and index not in result, where + ' has a duplicate or invalid ' + key)
        result[index] = row
    return result


def benchmark(data, byte_count, checks):
    layout(data, 'instance_id T Y B price wtp derived metadata', 'instance')
    name = data['instance_id']
    need(type(name) is str, 'instance_id must be a string')
    tier, separator, suffix = name.partition('_')
    need(separator and tier in TIERS, 'instance_id is outside the frozen tiers')
    T, first_offset, bands, accepted = TIERS[tier]
    if tier == 'small' and data['T'] == 6:
        T, accepted = 6, (21, 43, 22, 56, 192, 171)
    suffixes = [f'{j:02d}' for j in range(1, len(bands) + 1)]
    need(suffix in suffixes, 'unknown case number for tier')
    index = suffixes.index(suffix)
    need(identical(data['T'], T) and identical(data['Y'], 2), 'horizon or inventory disagrees with tier')
    meta = data['metadata']
    layout(meta, 'tier case_seed scale_definition', 'metadata')
    seed = meta['case_seed']
    need(meta['tier'] == tier and type(seed) is int, 'tier or recorded case seed is invalid')
    need(seed % 10 == first_offset + index, 'recorded case seed has the wrong serial offset')
    rng = Random(seed)
    expected_c = F(rng.randint(16, 80), 8)
    expected_ratio = F(rng.randint(*bands[index]), 128)
    price, law, derived = data['price'], data['wtp'], data['derived']
    layout(price, 'lower upper', 'price')
    layout(price['upper'], 'kind value', 'price.upper')
    layout(law, 'family lower upper', 'wtp')
    layout(derived, 'lambda history_nodes indices', 'derived')
    survival = derived['lambda']
    layout(survival, 'family lower upper', 'derived.lambda')
    need(price['upper']['kind'] == 'finite' and law['family'] == 'uniform' and survival['family'] == 'uniform_survival', 'unsupported endpoints or survival law')
    for obj, label in ((price, 'price'), (law, 'wtp'), (survival, 'derived.lambda')):
        amount(obj['lower'], ZERO, label + '.lower')
    amount(price['upper']['value'], expected_c, 'price.upper.value')
    amount(law['upper'], expected_c, 'wtp.upper')
    amount(survival['upper'], expected_c, 'derived.lambda.upper')
    amount(data['B'], expected_ratio * expected_c, 'B')
    c, B = F(law['upper']), F(data['B'])
    need(2 <= c <= 10 and F(1, 10) <= B / (2 * c) <= F(2, 5), 'historical monetary domain failed')

    histories = ['']
    nodes, active, leaves = [], [], []
    blocks = 0
    for i, history in enumerate(histories):
        y = 2 - history.count('1')
        h = T - len(history)
        left = right = None
        if h and y:
            active.append(i)
            blocks += h
            left = len(histories)
            right = left + 1
            histories.extend((history + '0', history + '1'))
        else:
            leaves.append(i)
        nodes.append(dict(id=i, history=history, inventory=y, stage=len(history) + 1,
                          no_sale_child=left, sale_child=right))
    need(identical(derived['history_nodes'], nodes), 'history records differ from the full breadth-first expansion')
    indices = dict(selling_stages=list(range(1, T + 1)), value_stages=list(range(1, T + 2)),
                   inventory_counts=[0, 1, 2], active_ids=active, leaf_ids=leaves)
    need(identical(derived['indices'], indices), 'stage ranges or history partition differ')
    A, N, L = len(active), len(nodes), len(leaves)
    variables = 4 * A + 2 * N + L
    constraints = (4 * A + 2) + A + (3 * A + 1)
    need((A, N, L, blocks, variables, constraints) == accepted, 'tree or graph counts differ from accepted tier')
    scale = f'Y=2, T={T}: A={A}, N={N}, H={blocks}; {variables} explicit variables and {constraints} explicit constraint objects'
    if tier == 'large':
        scale += '; strict tier ordering by A'
    need(meta['scale_definition'] == scale, 'scale metadata disagrees with measured structure')
    allowance = 4096 + 1024 * N
    need(byte_count <= allowance, 'instance exceeds tier serialization allowance')
    checks.append(dict(check='tier, recorded seed draws, primitive law, and complete history partition', tier=tier,
                       case_serial=first_offset + index, T=T, Y=2, c=str(c), B=str(B), theta=str(B / (2 * c)),
                       active=A, nodes=N, leaves=L, remaining_period_blocks=blocks, graph_variables=variables,
                       graph_constraints=constraints, input_bytes=byte_count, allowed_bytes=allowance))
    return T, c, B, nodes, active, leaves


def evaluate(nodes, active, leaves, c, B, prices):
    count = len(nodes)
    receipts, mass = [ZERO] * count, [ZERO] * count
    q, values = {}, [ZERO] * count
    mass[0] = ONE
    for i in active:
        p = prices[i]
        need(ZERO <= p <= c, f'price at node {i} is outside [0,c]')
        # The current price is indexed only by past events. Its probability uses a fresh uniform draw.
        q[i] = (c - p) / c
        left, right = nodes[i]['no_sale_child'], nodes[i]['sale_child']
        receipts[left], receipts[right] = receipts[i], receipts[i] + p
        mass[left], mass[right] = mass[i] * (ONE - q[i]), mass[i] * q[i]
    debt = [B - cash for cash in receipts]
    total_mass = sum((mass[i] for i in leaves), ZERO)
    forward = sum((mass[i] * max(ZERO, receipts[i] - B) for i in leaves), ZERO)
    for i in leaves:
        values[i] = max(ZERO, -debt[i])
    for i in reversed(active):
        left, right = nodes[i]['no_sale_child'], nodes[i]['sale_child']
        values[i] = values[left] + q[i] * (values[right] - values[left])
    need(total_mass == ONE, 'terminal path probabilities do not sum to one')
    need(values[0] == forward, 'forward terminal equity differs from backward conditional equity')
    return debt, mass, q, values, forward


def unit_value(h, x):
    # Money is in units of c. With one unit and x<0, the secured balance adds to revenue.
    if x < ZERO:
        return unit_value(h, ZERO) - x
    if x >= ONE:
        return ZERO
    value = ZERO
    for _ in range(h):
        # Below x a sale yields zero. Above x the best increment over waiting is
        # (1-x-value)^2/4. The vertex is feasible since value <= 1-x pathwise.
        value += (ONE - x - value) ** 2 / 4
    return value


def peak(intercept, slope, low, high):
    # Maximize (1-z)(intercept+slope*z) over this entire interval.
    candidates = [low, high]
    if slope > ZERO:
        vertex = (slope - intercept) / (2 * slope)
        if low < vertex < high:
            candidates.append(vertex)
    def gain(z):
        return (ONE - z) * (intercept + slope * z)
    price = max(candidates, key=gain)
    return price, gain(price)


def two_unit_table(T, b, c, rows, checks):
    optimum = [ZERO]
    margins = []
    for h in range(1, T + 1):
        previous = optimum[-1]
        at_debt = unit_value(h - 1, b)
        at_zero = unit_value(h - 1, ZERO)
        need(at_debt <= previous and at_debt <= at_zero, f'continuation ordering failed at horizon {h}')
        # Every fixed history policy has convex expected positive-part payoff in initial debt.
        # Its supremum is convex too. On [0,b] interpolate the exact values at BOTH
        # endpoints to bound the sale continuation at b-z. Multiplication by 1-z is safe.
        _, low_upper = peak(at_debt - previous, (at_zero - at_debt) / b, ZERO, b)
        # On [b,1] the first sale clears the debt, so the high-price formula is exact.
        price, attained = peak(at_zero - b - previous, ONE, b, ONE)
        need(low_upper <= attained, f'continuous-price upper bound remains open at horizon {h}')
        margins.append((attained - low_upper) * c)
        optimum.append(previous + attained)
        # Audit the distinct, looser low-price bound printed in the supplied certificate.
        k = at_zero - previous
        z = min(b, F(1, 2))
        printed_bound = max(ZERO, k) * z * (ONE - z) / b
        need(printed_bound <= attained, f'reported secant argument fails at horizon {h}')
        amounts(rows[h], dict(previous_two_unit_value=previous * c, previous_one_unit_revenue=at_zero * c,
                              gain_upper_on_0_to_B=printed_bound * c, maximizing_price_on_B_to_c=price * c,
                              attained_gain=attained * c, value=optimum[h] * c), f'two_unit_stages[{h}]')
    checks.append(dict(check='continuous two-unit price intervals bounded and attainable maxima verified',
                       stages=T, minimum_dominance_margin_approx=float(min(margins))))
    return optimum


def verify(solution, name, model, checks):
    T, c, B, nodes, active, leaves = model
    layout(solution, 'instance_id status objective actions certificate number_format', 'solution')
    need(solution['instance_id'] == name, 'instance and solution IDs differ')
    need(solution['status'] == 'optimal_exact_all_histories', 'generated case lacks the claimed all-history exact result')
    need(solution['number_format'] == 'Exact monetary amounts, probabilities and bounds are rational strings n or n/d.', 'unknown solution number format')
    proof = solution['certificate']
    layout(proof, PROOF_FIELDS, 'certificate')
    need(proof['method'] == 'exact Bellman quadratics and convex secant dominance', 'unexpected certificate method for generated case')
    need(identical(proof['active_histories'], len(active)) and identical(proof['total_histories'], len(nodes)), 'certificate history counts differ')
    actions = index_rows(solution['actions'], 'id', active, ACTION_FIELDS, 'actions')
    boundary = index_rows(proof['boundary_leaves'], 'id', leaves, LEAF_FIELDS, 'boundary_leaves')
    stages = index_rows(proof['two_unit_stages'], 'remaining_periods', range(1, T + 1), STAGE_FIELDS, 'two_unit_stages')
    prices = {i: rational(actions[i]['price'], f'actions[{i}].price') for i in active}
    debt, mass, q, values, forward = evaluate(nodes, active, leaves, c, B, prices)

    half = c / 2
    witness = evaluate(nodes, active, leaves, c, B, dict.fromkeys(active, half))[-1]
    binomial = sum((F(comb(T, k), 2 ** T) * max(ZERO, min(k, 2) * half - B) for k in range(T + 1)), ZERO)
    need(witness == binomial, 'constant-price witness differs from independent binomial payoff')
    need(forward >= witness, 'constant-price witness improves on the submitted policy')
    checks.append(dict(check='constant-price path accounting and binomial sales law', price=str(half), equity=str(witness)))

    optimal_two = two_unit_table(T, B / c, c, stages, checks)
    for i, node in enumerate(nodes):
        y, h = node['inventory'], T + 1 - node['stage']
        cap = max(ZERO, min(h, y) * c - debt[i])
        need(B - min(T, 2) * c <= debt[i] <= B and ZERO <= values[i] <= cap, f'debt or equity bound failed at node {i}')
        if i in boundary:
            row = boundary[i]
            need(row['history'] == node['history'], f'boundary history mismatch at node {i}')
            amounts(row, dict(debt=debt[i], probability=mass[i], equity=values[i]), f'boundary_leaves[{i}]')
            continue
        row = actions[i]
        need(all(identical(row[k], node[k]) for k in ('history', 'inventory', 'stage')), f'action information set mismatch at node {i}')
        if y == 2:
            need(debt[i] == B, f'two-unit debt changed before the first sale at node {i}')
            optimal = c * optimal_two[h]
        else:
            optimal = c * unit_value(h, debt[i] / c)
            if debt[i] <= ZERO:
                shared_price = c * (ONE + unit_value(h - 1, ZERO)) / 2
                need(prices[i] == shared_price, f'secured-debt revenue selector differs at node {i}')
        if debt[i] >= min(y, h) * c:
            need(prices[i] == c, f'zero-equity selector differs at node {i}')
        need(values[i] == optimal, f'policy fails conditional global optimality at node {i}')
        amounts(row, dict(debt=debt[i], probability=mass[i], sale_probability=q[i], conditional_value=values[i],
                          conditional_upper=optimal, absolute_gap=optimal - values[i], tolerance=max(ONE, cap) / 10**6), f'actions[{i}]')

    root_upper = optimal_two[T] * c
    root_cap = max(ZERO, min(T, 2) * c - B)
    amounts(solution, dict(objective=forward), 'solution')
    amounts(proof, dict(lower_bound=forward, upper_bound=root_upper, absolute_gap=root_upper - forward,
                        tolerance=max(ONE, root_cap) / 10**6, leaf_probability_sum=sum(mass[i] for i in leaves),
                        forward_equity=forward, backward_equity=values[0], constant_half_price_witness=witness), 'certificate')
    checks.append(dict(check='policy reconstructed from prices and compared with a global optimum at every active history',
                       conditional_optima=len(active), zero_mass_active=sum(mass[i] == 0 for i in active),
                       final_period_actions=sum(nodes[i]['stage'] == T for i in active), leaves_evaluated=len(leaves),
                       leaf_mass='1', forward_backward_difference='0', maximum_conditional_gap='0',
                       root_equity_exact=str(forward), root_global_gap='0'))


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


def verify_debt_tree(data,solution):
    import base64,zlib
    import numpy as np
    from fractions import Fraction
    T,c,b,D=debt_tree_parameters(data);count=T*(T+1)//2
    if solution.get("instance_id")!=data["instance_id"] or solution.get("status")!="feasible_policy_with_certified_equity_bounds":raise ValueError("Wrong policy identity or status")
    stream=zlib.decompressobj()
    raw=stream.decompress(base64.b64decode(solution["prices_in_units_of_c_over_2pow30"],validate=True),count*4+1)
    if len(raw)!=count*4 or not stream.eof or stream.unused_data:raise ValueError("Missing or extra prices")
    low,high,bound=audit_debt_policy(data,np.frombuffer(raw,dtype="<u4"))
    if solution["feasible_equity_interval"]!=[low,high] or solution["global_upper_bound"]!=bound or solution["absolute_gap_bound"]!=str(Fraction(bound)-Fraction(low)):raise ValueError("Incorrect equity or optimality bound")
    return dict(history_prices=count,history_debt_transitions=2*count,feasible_equity_interval=[low,high],global_upper_bound=bound)


def verify_exact_debt_tree(data,solution):
    """Re-establish every Bellman dominance inequality with exact Fractions."""
    from fractions import Fraction as F
    import math
    T,c,b,grid=debt_tree_parameters(data)
    B=F(b,grid)
    if solution.get('instance_id')!=data['instance_id'] or solution.get('status')!='optimal_exact_all_histories':
        raise ValueError('Wrong exact policy identity or status')
    expected=dict(encoding='exact_uniform_two_item_bellman_v1',horizon=T,
                  normalized_opening_debt=str(B),price_scale=str(c),active_sales_histories=T*(T+1)//2,
                  base_case='R[0]=V[0]=0',remaining_periods='h=horizon+1-stage',
                  one_item_price='(1+R[h-1])/2',
                  first_sale_price='clip((1+B+V[h-1]-R[h-1])/2,B,1)',
                  one_item_update='R[h]=R[h-1]+(1-R[h-1])^2/4',
                  two_item_update='V[h]=p*V[h-1]+(1-p)*(p-B+R[h-1])',
                  exact_equity='price_scale*V[horizon]')
    if solution.get('exact_price_policy')!=expected:
        raise ValueError('Invalid exact price action or history indexing')
    compact='optimality_certificate' not in solution
    proof=solution.get('optimality_certificate',dict(display_precision_bits=96,encoding='exact_debt_dominance_induction_v1',layers_verified=T))
    k=proof['display_precision_bits']
    if proof['encoding']!='exact_debt_dominance_induction_v1' or k!=96 or proof['layers_verified']!=T:
        raise ValueError('Missing original finite-horizon proof parameters')
    denominator=1<<k
    def outward(value,upper):
        scaled=value*denominator
        return F(math.ceil(scaled) if upper else math.floor(scaled),denominator)
    # U_h(d) for one item is convex in outstanding debt: each fixed policy
    # has terminal positive-part payoff; supremum over policies preserves it.
    # V_h(B)>=U_h(B), by using a one-item policy and never selling item two.
    # Convexity bounds the continuation after a price p<B by the chord between
    # U_h(B) and U_h(0)=R_h, so its gain over V_h is bounded by
    # p*(1-p)*(R_h-V_h)/B. If R_h<=V_h it cannot improve the no-sale option.
    # For B<=1/2 the chord gain peaks at p=B. Otherwise the above-debt
    # quadratic (at its interior maximum) dominates whenever
    # R_h-V_h <= (1-B)^2/B, checked here for every layer.
    r_low=r_high=v_low=v_high=F(0)
    margin=None
    for _ in range(T):
        if B>F(1,2):
            m=(1-B)**2-B*(r_high-v_low)
            if m<0:
                raise ValueError('Below-debt prices were not bounded at this original Bellman layer')
            margin=m if margin is None else min(margin,m)
        def update(v,r):
            p=max(B,min(F(1),(1+B+v-r)/2))
            return p*v+(1-p)*(p-B+r)
        v_low,v_high=outward(update(v_low,r_low),False),outward(update(v_high,r_high),True)
        r_low=outward(r_low+(1-r_low)**2/4,False)
        r_high=outward(r_high+(1-r_high)**2/4,True)
    equity=[str(c*v_low),str(c*v_high)]
    float_display=float(c*(v_low+v_high)/2)
    if compact:
        if float(solution['objective_value'])!=float_display: raise ValueError('Incorrect objective')
        return dict(passed=True,history_prices=T*(T+1)//2,exact_bellman_layers_checked=T,optimal_equity_display_interval=equity)
    if (proof.get('minimum_induction_margin')!=(None if margin is None else str(margin))
            or proof.get('positive_debt_price_dominance')!=('convexity_chord_at_debt' if margin is None else 'convexity_chord_vs_interior_quadratic')
            or solution.get('optimal_equity_display_interval')!=equity or solution.get('global_upper_bound')!=equity[1]
            or float(solution.get('objective_value',math.nan))!=float_display or solution.get('absolute_gap_bound')!='0'
            or proof.get('exact_primal_and_dual_value')!='price_scale*V[horizon]' or proof.get('terminal_bound_equality_proven') is not True):
        raise ValueError('Submitted exact proof differs from the independent Bellman reconstruction')
    # Every reachable history before a first sale has initial debt B. This
    # exact policy sets p>=B there, so each following one-item history has
    # debt <=0; its secured surplus is separate from future revenue R.
    return dict(passed=True,history_prices=T*(T+1)//2,history_debt_transitions=T*(T+1),
                exact_bellman_layers_checked=T,global_optimality_proven=True,optimal_equity_display_interval=equity,
                exact_root_value='price_scale*V[horizon]',minimum_induction_margin=None if margin is None else str(margin))


def verify_documents(instance, solution_doc):
    report = dict(instance_id=None, passed=False, checks=[], limitations=[SCOPE])
    try:
        with instance.open('rb') as source:
            raw = source.read(117761)
        need(len(raw) <= 117760, 'instance exceeds the largest accepted serialization allowance')
        data = json.loads(raw.decode('utf-8'), **DECODER)
        if type(data) is dict and type(data.get('instance_id')) is str:
            report['instance_id'] = data['instance_id']
        compact='history_tree' in data.get('derived',{})
        if not compact:model=benchmark(data,len(raw),report['checks'])
        with solution_doc.open('r', encoding='utf-8') as source:
            solution = json.load(source, **DECODER)
        if (solution.get('status') in ('feasible', 'optimal')
                and 'actions' in solution and solution.get('number_format') == 'decimal'):
            need(not (solution.keys() & {'exact_price_policy','prices_in_units_of_c_over_2pow30'}),
                 'Conflicting price policies')
            return decimal_policy(data, solution, None if compact else model, report)
        if compact and "exact_price_policy" in solution:
            report['checks'].append(verify_exact_debt_tree(data,solution))
        elif compact:report['checks'].append(verify_debt_tree(data,solution))
        else:verify(solution, report['instance_id'], model, report['checks'])
        report['passed'] = True
    except (OSError, ValueError, TypeError, ArithmeticError, KeyError, IndexError, RecursionError) as error:
        report['checks'].append(dict(error=str(error) or type(error).__name__))
        report['reason'] = str(error)[:400] or type(error).__name__
    return report


def decimal_policy(data, solution, model, report):
    # Decimal prices are monetary amounts, not integer ticks. A sale at a
    # node has probability (c-p)/c and reduces outstanding debt by p.
    need(solution.get('instance_id') == data['instance_id'], 'Wrong pricing instance')
    actions = solution['actions']
    def price(v):
        need(type(v) in (int, Decimal), 'Expected a finite decimal price')
        if type(v) is Decimal:
            need(abs(v.as_tuple().exponent) <= 128, 'Price precision is unsupported')
        return F(v)
    if model is not None:
        T, c, B, nodes, active, leaves = model
        need(type(actions) is dict and set(actions) == {str(i) for i in active},
             'Supply exactly one decimal price per active node ID')
        prices = {i: price(actions[str(i)]) for i in active}
        total = evaluate(nodes, active, leaves, c, B, prices)[-1]
    else:
        T, c, b, D = debt_tree_parameters(data)
        need(type(actions) is list and len(actions) == T*(T+1)//2,
             'Expected the triangular prices in first-sale order')
        B = F(b,D)*c
        prices = list(map(price, actions))
        need(all(ZERO <= p <= c for p in prices), 'Price outside [0,c]')
        # Backward value at (stage, first-sale stage). With one previous sale
        # its price is determined by the no-prior-sale entry of that stage.
        initial = [prices[j*(j-1)//2] for j in range(1,T+1)]
        future = [ZERO] + [max(ZERO, p-B) for p in initial]
        for t in range(T,0,-1):
            current = []
            for first in range(t):
                p = prices[t*(t-1)//2+first]
                sold = future[t] if first==0 else max(ZERO, initial[first-1]+p-B)
                current.append((p*future[first] + (c-p)*sold)/c)
            future = current
        total = future[0]
    # Keep the original proof contract separate. A numerically close price
    # table is not an exact all-history optimality certificate.
    report.update(feasibility_passed=True, objective_verified=False,
                  verification_scope='Admissible prices, history transitions and expected terminal equity',
                  history_prices=len(prices), recomputed_equity=float(total))
    for field in ('objective', 'objective_value'):
        if field in solution:
            claimed = price(solution[field])
            if abs(total-claimed) > F(1,10**11)*max(ONE,abs(total)):
                report.update(category='objective_mismatch', reason='Reported equity differs from price replay')
                return report
    report.update(objective=float(total), objective_verified=True)
    if solution['status'] == 'optimal' or solution.get('certificate') is not None:
        report.update(category='certificate_rejected', claim_verified=False,
                      reason='Admissible price table, no verified exact optimality certificate')
    else:
        report.update(passed=True)
    return report
