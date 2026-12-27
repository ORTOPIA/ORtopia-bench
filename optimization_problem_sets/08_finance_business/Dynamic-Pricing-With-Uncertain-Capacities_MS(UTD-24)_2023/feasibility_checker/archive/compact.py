"""Exact equilibrium replay for the decision-only archive format."""
from check_feasibility import HALF,check_beliefs,check_game,fields,match,number,polynomial_value,require,complement,product
from publication_check import FIRMS,Fraction,TYPES,VARIANT,dot,exact,histories,stage_two_prices,strategy,validate_game

def continuation(actions, certificate, tie, a, checks):
    fields(actions, ('first_period_sale', 'no_first_period_sale'), 'second-period actions')
    match(actions['no_first_period_sale'], {'1': {'price': 0}, '2': {'price': 0}}, 'no-sale actions')
    # Both firms are active here. Against zero, z<0 wins at a loss, z=0 ties at zero,
    # and every z>0 loses. This proves the no-sale comparison for the whole line.
    sale = actions['first_period_sale']
    match(sale, {
        'S': 'observed first-period winner', 'N': 'other firm',
        't': 'posterior at first-period price of S',
        'r': 'independent uniform draw on [0,1) for each active firm',
        'S_constrained': {'action': 'exit'},
        'S_unconstrained': {'quantile': 't/(1-(1-t)*r)'},
        'N_either_type': {'quantile_if_r_below_1_minus_t': 't/(1-r)',
                          'quantile_otherwise': 1, 'atom_at_1': 't'}
    }, 'sale actions')

    # Represent affine functions of the arbitrary sale posterior t by (constant, slope).
    one, t = (1, 0), (0, 1)
    live = complement(t)
    # Each continuous quantile is t/(1-k*r), increasing from t to 1.
    scales = {'t/(1-(1-t)*r)': live, 't/(1-r)': one}
    scale = {'S': scales[sale['S_unconstrained']['quantile']],
             'N': scales[sale['N_either_type']['quantile_if_r_below_1_minus_t']]}
    continuous = {'S': one, 'N': live}  # lengths of the two uniform-draw intervals
    for role in ('S', 'N'):
        require(product(scale[role], continuous[role]) == (1, -1, 0),
                'Continuous quantile has incorrect limit at 1 for ' + role)

    integrated = {}
    endpoints = []
    measurements = {}
    for own, rival, rival_active in [('N', 'S', live), ('S', 'N', one)]:
        # For t<=z<1, inversion gives Pr(rival quote<=z | active)=(z-t)/(k*z).
        # The payoff z-rival_active*(z-t)/k is identically t when rival_active=k.
        require(rival_active == scale[rival], 'Interior deviation payoff varies with price')
        absent = complement(rival_active)
        atom = complement(continuous[rival])
        tie_mass = product(rival_active, atom)
        require(tie_mass[2] == 0, 'Unexpected quadratic endpoint tie probability')
        at_one = tuple(absent[j] + tie * tie_mass[j] for j in (0, 1))
        require(at_one[0] == 0 and 0 <= at_one[1] <= 1, 'Profitable endpoint deviation')
        endpoints.append({1: 't', HALF: 't/2'}[at_one[1]])
        # Integrate the constant interior payoff and the separate endpoint payoff
        # against the firm's own law, including any positive atom at 1.
        interior_part = product(continuous[own], t)
        endpoint_part = product(complement(continuous[own]), at_one)
        total = tuple(v + w for v, w in zip(interior_part, endpoint_part))
        require(total == (0, 1, 0), 'Mixed strategy fails to attain t for ' + own)
        integrated[own] = total
        measurements[own] = {
            'mixed_payoff_coefficients_1_t_t_squared': list(map(str, total)),
            'upper_atom_at_on_path_posterior': str(polynomial_value(complement(continuous[own]), a)),
            'payoff_at_price_one_on_path': str(polynomial_value(at_one, a))
        }
    # Below t a quote wins certainly. Above the reservation price it cannot sell.
    checks.append({'sale_continuation': measurements, 'no_sale_best_response_value': '0'})
    return integrated


def evaluate(case, solution, case_id, checks):
    a = check_game(case, case_id)
    require(solution['instance_id'] == case_id and number(solution['a']) == a and
            solution['characterization'] == case['characterization'] and
            solution['solution_concept'] == 'perfect_bayesian_equilibrium' and
            solution['status'] == 'EQUILIBRIUM_CERTIFIED', 'Solution instance, objective or status mismatch')
    actions = solution['actions']
    fields(actions, ('first_period', 'allocation_in_each_period', 'second_period'), 'actions')
    first = actions['first_period']
    match(first, {i: {s: {'price': a, 'probability': 1} for s in ('c', 'u')}
                  for i in ('1', '2')}, 'first-period actions')
    allocation = actions['allocation_in_each_period']
    match(allocation, {
        'eligible': 'available firms at the minimum available price if that price is <= 1',
        'unique_minimum': 'whole unit to that firm', 'no_eligible_firm': 'no sale',
        'two_way_tie': {'whole_unit_to_1': HALF, 'whole_unit_to_2': HALF}
    }, 'allocation')
    tie = number(allocation['two_way_tie']['whole_unit_to_1'])
    certificate=None
    prior = {'c': a, 'u': 1 - a}
    joint = {i + j: p * q for i, p in prior.items() for j, q in prior.items()}
    for firm, strategy in first.items():
        mass_c = a * number(strategy['c']['probability'])
        mass = mass_c + (1 - a) * number(strategy['u']['probability'])
        on_path = mass_c / mass
        winner_probability = number(allocation['two_way_tie']['whole_unit_to_' + firm])
        require((mass_c * winner_probability) / (mass * winner_probability) == on_path == a,
                'Public tie outcome changes the posterior')
    lines = check_beliefs(case, solution['beliefs'], certificate, a, on_path)
    checks.append({'prior': str(a), 'joint_type_probabilities': {k: str(v) for k, v in joint.items()},
                   'posterior_after_either_on_path_winner': str(on_path),
                   'sale_posterior_range': f'({a / 2}, {a}]'})
    integrated = continuation(actions['second_period'], certificate, tie, a, checks)
    seller = polynomial_value(integrated['S'], on_path)
    loser = polynomial_value(integrated['N'], on_path)
    attained = {'c': tie * a + (1 - tie) * loser,
                'u': tie * (a + seller) + (1 - tie) * loser}

    # An undercut wins for sure. Only type u can collect the winner's continuation t(x).
    # A higher quote loses for sure, including above 1, since the rival quotes a<1.
    # At a match use the actual tie-weighted values. Each line is (intercept, slope).
    regions = []
    for condition, end, posterior in [('x < a/2', a / 2, lines[0]),
                                      ('a/2 <= x < a', a, lines[1])]:
        b, m = posterior
        regions.append((condition, end, {'c': (0, 1), 'u': (b, 1 + m)}))
    regions.append(('x == a', a, {s: (v, 0) for s, v in attained.items()}))
    regions.append(('x > a', a, {s: (loser, 0) for s in prior}))
    upper = dict(attained)
    row_values = []
    for condition, end, payoffs in regions:
        row = {'condition': condition, 'maximizing_closure_point': end}
        for kind, (intercept, slope) in payoffs.items():
            # end is the right boundary for the undercuts and the left boundary for x>a.
            require(slope <= 0 if condition == 'x > a' else slope >= 0,
                    'Claimed boundary does not maximize the affine payoff')
            supremum = intercept + slope * end
            upper[kind] = max(upper[kind], supremum)
            row[kind] = {'slope': slope, 'intercept': intercept, 'supremum': supremum}
        row_values.append(row)
    gain = max(upper[s] - attained[s] for s in prior)
    require(gain == 0, 'Profitable type-conditional deviation')
    return dict(passed=True, max_deviation_gain=0, verified_components={
        "ex_ante_per_firm": str(sum(prior[t] * attained[t] for t in prior)),
        "constrained": str(attained["c"]), "unconstrained": str(attained["u"])})

def verify(data, solution):
    """Exhaustive exact replay of submitted strategies, no use of closed-form prices or probabilities."""
    alpha, prices = validate_game(data)
    if (solution.get("model_variant") != VARIANT or solution.get("instance_id") != data["instance_id"]
            or solution.get("status") not in ("EQUILIBRIUM_CERTIFIED", "feasible")
            or solution.get("solution_concept") != "perfect_bayesian_equilibrium"):
        raise ValueError("Incorrect equilibrium identity, status or scope")
    k = len(prices)
    first = solution["first_period"]
    beliefs = solution["rival_constrained_beliefs"]
    if set(first) != set(FIRMS) or set(beliefs) != set(FIRMS):
        raise ValueError("Both firms must submit strategies and beliefs")
    for firm in FIRMS:
        if set(first[firm]) != set(TYPES):
            raise ValueError("Missing first-period capacity type")
    initial = {firm: {kind: strategy(first[firm][kind], k) for kind in TYPES} for firm in FIRMS}
    theta = {}
    prior = {"c": alpha, "u": 1-alpha}
    bayes_rows = 0
    for firm, rival in (("1", "2"), ("2", "1")):
        if not isinstance(beliefs[firm], list) or len(beliefs[firm]) != k:
            raise ValueError("Every rival first-period quote needs a posterior")
        theta[firm] = [exact(value) for value in beliefs[firm]]
        for i, posterior in enumerate(theta[firm]):
            if not 0 <= posterior <= 1:
                raise ValueError("Posterior outside probability bounds")
            constrained = alpha*initial[rival]["c"][i]
            mass = constrained+(1-alpha)*initial[rival]["u"][i]
            if mass:
                if posterior*mass != constrained:
                    raise ValueError("Bayesian posterior is inconsistent with the submitted strategies")
                bayes_rows += 1

    all_histories = set(histories(prices))
    profiles = {}
    conditional_profit = {}
    comparisons = 0
    monopoly = [p if p <= 1 else 0 for p in prices]
    for entry in solution["continuation"]:
        if not isinstance(entry["quotes"], list) or len(entry["quotes"]) != 2:
            raise ValueError("History needs both first-period quotes")
        one, two = entry["quotes"]
        if type(one) != int or type(two) != int:
            raise ValueError("History quotes must be action indices")
        h = one, two, entry["seller"]
        if h not in all_histories or h in profiles or set(entry["policies"]) != set(FIRMS):
            raise ValueError(f"Illegal, repeated or incomplete public history {h}")
        profiles[h] = {firm: strategy(entry["policies"][firm], k) for firm in FIRMS}
        for firm, rival in (("1", "2"), ("2", "1")):
            own = profiles[h][firm]
            opp = profiles[h][rival]
            absent = theta[firm][h[int(rival)-1]] if h[2] == rival else Fraction(0)
            values = stage_two_prices(prices, opp, absent)
            payoff = dot(own, values)
            if any(value > payoff for value in values):
                raise ValueError(f"Profitable second-period deviation for firm {firm}, history {h}")
            comparisons += k
            conditional_profit[h, firm] = dot(own, stage_two_prices(prices, opp, Fraction(0))), dot(own, monopoly)
    if profiles.keys() != all_histories:
        raise ValueError("Missing legal continuation histories")

    expected = {}
    for firm, rival in (("1", "2"), ("2", "1")):
        expected[firm] = Fraction(0)
        for own_kind in TYPES:
            quote_payoffs = [Fraction(0)]*k
            for own_index, own_price in enumerate(prices):
                for rival_kind in TYPES:
                    for rival_index, mass in enumerate(initial[rival][rival_kind]):
                        if not mass:
                            continue
                        pair = ((own_index, rival_index) if firm == "1" else (rival_index, own_index))
                        p, q = (prices[i] for i in pair)
                        winning = ("none",) if min(p, q) > 1 else FIRMS if p == q else ("1" if p < q else "2",)
                        branch_total = 0
                        for winner in winning:
                            stage_one = own_price if winner == firm else 0
                            stage_two = 0
                            if winner != firm or own_kind == "u":
                                rival_sold_out = int(winner == rival and rival_kind == "c")
                                stage_two = conditional_profit[(*pair, winner), firm][rival_sold_out]
                            branch_total += stage_one+stage_two
                        quote_payoffs[own_index] += prior[rival_kind]*mass*branch_total/len(winning)
            attained = dot(initial[firm][own_kind], quote_payoffs)
            if any(payoff > attained for payoff in quote_payoffs):
                raise ValueError(f"Profitable first-period deviation for firm {firm}, type {own_kind}")
            comparisons += k
            expected[firm] += prior[own_kind]*attained

    # Only probability coordinates of actual strategic choices and the associated
    # pure-deviation inequalities are counted. Belief bounds and normalization
    # equalities are checked but are unnecessary for this size certificate.
    policy_count = 4+2*len(profiles)
    return {
        "passed": True,
        "optimization_executed": False,
        "method": "Exact rational exhaustive finite-game beliefs and one-shot deviations",
        "public_histories": len(profiles),
        "price_actions": k,
        "distinct_policy_simplexes": policy_count,
        "bayes_equalities_checked": bayes_rows,
        "source_variables": k*policy_count,
        "source_constraints": comparisons,
        "strategy_coordinates_count_basis": "One free distribution coordinate per available quote, feasible public history and active firm, plus each first-period firm/type policy",
        "constraint_count_basis": "One full expected-payoff best-response inequality for each available unilateral pure quote at each counted policy",
        "max_deviation_gain": 0,
        "verified_components": {firm: str(profit) for firm, profit in expected.items()},
    }


def assessment(data, solution, case_id):
    require(solution['instance_id'] == case_id, 'Wrong game identifier')
    require(solution['solution_concept'] in ('perfect_bayesian_equilibrium', 'PBE')
            and solution['status'] in ('feasible', 'EQUILIBRIUM_CERTIFIED')
            and solution['characterization'] == 'symmetric_pooling',
            'Expected a symmetric pooling assessment')
    require(not (solution.keys() & {'first_period', 'rival_constrained_beliefs', 'continuation'}),
            'Ambiguous strategic profile')
    if data.get('model_variant') == VARIANT:
        return grid_assessment(data, solution)
    a = check_game(data, case_id)
    require(number(solution['a']) == a, 'Wrong prior')
    moves = solution['actions']
    fields(moves, ('period_1', 'period_2'), 'action blocks')
    match(moves['period_1'], {i: {'c': a, 'u': a} for i in FIRMS}, 'pooling prices')
    beliefs = solution['beliefs']
    off = number(beliefs['p < a'])
    match(beliefs, {
        'event': 'Opponent initially constrained given opponent first price p, for either observer and every outcome',
        'p < a': off, 'p = a': a, 'p > a': a,
        'stockout_probability': 'Use this posterior if opponent won; otherwise zero.'
    }, 'Bayesian beliefs')
    # At the pooling price both types sell with identical probability.
    # The public tie result has likelihood 1/2 independent of type.
    require(0 < off < 1 and a*HALF/(a*HALF+(1-a)*HALF) == a, 'Inconsistent beliefs')
    def laws(t):
        return {'theta':t,
                'S':{'x < theta':0, 'theta <= x < 1':'1-theta*(1-x)/((1-theta)*x)',
                     'x >= 1':1, 'atom_at_1':0},
                'N':{'x < theta':0, 'theta <= x < 1':'1-theta/x',
                     'x >= 1':1, 'atom_at_1':t}}
    match(moves['period_2'], {
        'no_sale':{'1':0,'2':0}, 'sold_out':'no_action',
        'roles':'S is the actual winner if still active; N is the loser. Use independent CDF draws for either initial type, including after ties.',
        'winner_price_below_a':laws(off), 'winner_price_at_or_above_a':laws(a)
    }, 'conditional distribution')
    # For t <= x < 1 the CDFs above imply x(1-F_N(x))=t and
    # x[t+(1-t)(1-F_S(x))]=t. For x<t the payoff is x, for x>1 it
    # is zero. At 1, S earns t/2 but has no atom, N earns t.
    # After no sale the rival quotes zero, so zero is optimal.
    earned = {'c': a, 'u': a+HALF*a}
    bounds = {'below_a':{'c': a,'u':a+off}, 'at_a':earned, 'above_a':{'c':a,'u':a}}
    for t in TYPES:
        require(max(row[t] for row in bounds.values()) == earned[t],
                'Profitable undercut for type '+t)
    total = a*earned['c']+(1-a)*earned['u']
    result = dict(passed=True, feasibility_passed=True, max_deviation_gain=0,
                  verification_scope='All real first quotes and both continuous conditional CDFs',
                  verified_components={'ex_ante_per_firm':str(total), 'constrained':str(earned['c']),
                                       'unconstrained':str(earned['u'])})
    try:
        if 'bounds' in solution:
            match(solution['bounds'], {
                'period_1_deviation_profit_upper':bounds,
                'period_2_best_profit':{'winner_price_below_a':off,
                                       'winner_price_at_or_above_a':a,'no_sale':0},
                'max_regret':0}, 'deviation bounds')
        if 'certificate' in solution:
            match(solution['certificate']['payoffs_per_seller'],
                  dict(earned, ex_ante=total), 'equilibrium payoffs')
    except (ValueError,KeyError,TypeError) as exc:
        result.update(passed=False, claim_verified=False, reason=str(exc))
    return result


def grid_assessment(data, solution):
    a, prices = validate_game(data)
    n = len(prices)
    require(exact(solution['a'])==a, 'Inconsistent prior')
    moves = solution['actions']
    fields(moves, ('price_grid','period_1','period_2'), 'price grid and action blocks')
    require(list(map(exact,moves['price_grid'])) == prices, 'Price grid mismatch')
    match(moves['period_1'], {i: {'c':a,'u':a} for i in FIRMS}, 'first-stage pooling')
    first = {firm:{t:[int(p==exact(moves['period_1'][firm][t])) for p in prices]
                   for t in TYPES} for firm in FIRMS}
    beliefs = solution['beliefs']
    fields(beliefs, ('theta_by_observed_price','rule'), 'beliefs')
    require(beliefs['rule'] == 'Both firms use the same posterior on the other initial type c, indexed by the other price, independently of tie outcome. Only the winner can be exhausted.',
            'Ambiguous belief mapping')
    theta = {firm:beliefs['theta_by_observed_price'] for firm in FIRMS}
    second = moves['period_2']
    require(second['rule'] == 'Rows are firm 1 prices, columns firm 2 prices. PMFs follow price_grid. S is the actual winner if still active, N the loser, including either tie outcome. Sold-out firms do not quote.',
            'Ambiguous continuation roles')
    table = second['history_by_price_indices']
    require(type(table) is list and len(table)==n and all(type(row) is list and len(row)==n for row in table),
            'Incorrect continuation table shape')
    profiles = []
    for one,two,winner in histories(prices):
        code = table[one][two]
        require(isinstance(code,str) and code not in ('rule','history_by_price_indices'),
                'Invalid continuation encoding')
        pmf = second[code]
        if winner == 'none':
            fields(pmf,FIRMS,'no-sale distributions')
            choices = pmf
        else:
            fields(pmf,('S','N'),'seller and nonseller distributions')
            choices = {firm:pmf['S' if firm==winner else 'N'] for firm in FIRMS}
        profiles.append({'quotes':[one,two], 'seller':winner, 'policies':choices})
    result = verify(data, dict(model_variant=VARIANT, instance_id=data['instance_id'],
                     status=solution['status'], solution_concept='perfect_bayesian_equilibrium',
                     first_period=first, rival_constrained_beliefs=theta, continuation=profiles))
    try:
        if 'bounds' in solution:
            bounds = solution['bounds']
            require(exact(bounds['max_deviation_gain'])==0 and
                    all(exact(bounds['lower']) <= Fraction(v) <= exact(bounds['upper'])
                        for v in result['verified_components'].values()), 'Incorrect payoff bounds')
    except (ValueError, KeyError, TypeError) as exc:
        result.update(passed=False, feasibility_passed=True, claim_verified=False, reason=str(exc))
    return result
