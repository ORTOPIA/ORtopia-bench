import argparse
import hashlib
import heapq
import json
import math
import random
import statistics
from collections import deque
from decimal import Decimal
from fractions import Fraction as F
from itertools import combinations


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(value, name):
    require(type(value) is int, name + ' must be an integer')
    return value


def number(value):
    require(type(value) in (int, Decimal) and (type(value) is int or value.is_finite()), 'expected a finite JSON number')
    return F(value)


def vector(obj, key, n):
    values = obj[key]
    require(isinstance(values, list) and len(values) == n, 'invalid length for ' + key)
    return tuple(number(value) for value in values)


def strings(seq):
    return [str(x) for x in seq]


def dot(a, b):
    return sum((x*y for x, y in zip(a, b)), F(0))


def linear(rows, rhs):
    n = len(rhs)
    aug = [list(row) + [v] for row, v in zip(rows, rhs)]
    for j in range(n):
        pivot = next((k for k in range(j, n) if aug[k][j]), None)
        if pivot is None:
            return None
        aug[j], aug[pivot] = aug[pivot], aug[j]
        divisor = aug[j][j]
        aug[j] = [x/divisor for x in aug[j]]
        for k in range(n):
            if k != j and aug[k][j]:
                factor = aug[k][j]
                aug[k] = [x-factor*y for x, y in zip(aug[k], aug[j])]
    return tuple(row[-1] for row in aug)


class Network:
    def __init__(self, obj):
        self.I = I = integer(obj['I'], 'I')
        self.J = J = integer(obj['J'], 'J')
        require(I >= 2 and J >= 2, 'complete graph requires IJ>I+J-1')
        self.L = L = I*J
        self.lam = vector(obj, 'lambda', I)
        self.mu = vector(obj, 'mu', J)
        self.theta = vector(obj, 'theta', L)
        self.eps = number(obj['epsilon'])
        require(min(self.lam+self.mu) > 0 and self.eps >= 0, 'invalid rates or epsilon')
        require(all(0 <= p <= 1 for p in self.theta), 'invalid Bernoulli mean')
        self.rhs = self.lam + tuple(u-self.eps for u in self.mu)
        self.cost = self.theta + (F(0),)*J
        self.cols = []
        for ell in range(L+J):
            nodes = (ell//J, I+ell%J) if ell < L else (I+ell-L,)
            self.cols.append(tuple(F(h in nodes) for h in range(I+J)))


def catalog(net):
    m = net.I + net.J
    n = len(net.cols)
    actions, prices = [], {}
    bases = 0
    primal_degenerate = False
    for basis in combinations(range(n), m):
        active = [net.cols[h] for h in basis]
        basic = linear(zip(*active), net.rhs)
        if basic is None:
            continue
        bases += 1
        if min(basic) >= 0:
            primal_degenerate |= min(basic) == 0
            y = [F(0)]*n
            for h, z in zip(basis, basic):
                y[h] = z
            require(all(dot(row, y) == rhs for row, rhs in zip(zip(*net.cols), net.rhs)), 'basis residual')
            actions.append((basis, tuple(y[:net.L]), tuple(y[net.L:])))
        p = linear(active, [net.cost[h] for h in basis])
        if p not in prices:
            margins = [dot(col, p)-c for col, c in zip(net.cols, net.cost)]
            if min(margins) >= 0:
                prices[p] = margins.count(0)
    require(bases == net.J**net.I * (net.I+1)**(net.J-1), 'nonsingular basis count mismatch')
    require(actions, 'static LP infeasible')
    require(prices, 'missing feasible dual vertex')
    rewards = [dot(x, net.theta) for _, x, _ in actions]
    best = max(rewards)
    optimal = [i+1 for i, r in enumerate(rewards) if r == best]
    dual = min(prices, key=lambda p: dot(net.rhs, p))
    dual_value = dot(net.rhs, dual)
    require(best == dual_value, 'static primal-dual gap')
    records = []
    for a, (basis, x, slack) in enumerate(actions):
        records.append({'id': a+1, 'lines': [[h//net.J+1,h%net.J+1] for h in basis if h < net.L], 'server_slacks': [h-net.L+1 for h in basis if h >= net.L], 'x': strings(x), 'slack': strings(slack), 'reward': str(rewards[a]), 'gap': str(best-rewards[a])})
    result = {'nonsingular_bases': bases, 'actions': records, 'optimal_ids': optimal, 'value': str(best), 'v': strings(dual[:net.I]), 'w': strings(dual[net.I:]), 'dual_value': str(dual_value), 'primal_degenerate': primal_degenerate, 'dual_degenerate': any(tight > m for tight in prices.values())}
    return actions, result


def witness_bound(net, witness, actions):
    I, J, L = net.I, net.J, net.L
    require(J <= I, 'undefined_source_index in (12)')
    require(isinstance(witness, dict) and set(witness) == {'lines','server_slacks'}, 'invalid slack_basis fields')
    edges, roots = witness['lines'], witness['server_slacks']
    require(isinstance(edges, list) and isinstance(roots, list), 'invalid witness arrays')
    adj = [[] for _ in range(I+J)]
    basis = []
    for pair in edges:
        require(isinstance(pair, list) and len(pair) == 2, 'invalid witness edge')
        i, j = [integer(h, 'witness label')-1 for h in pair]
        require(0 <= i < I and 0 <= j < J, 'witness edge out of range')
        adj[i].append(I+j)
        adj[I+j].append(i)
        basis.append(i*J+j)
    for label in roots:
        require(1 <= integer(label, 'server_slack') <= J, 'invalid slack label')
        basis.append(L+label-1)
    require(len(basis) == I+J and basis == sorted(set(basis)), 'invalid basis order or size')
    basic0 = linear(zip(*(net.cols[h] for h in basis)), net.lam+net.mu)
    require(basic0 is not None and min(basic0) > 0, 'slack witness fails at zero')
    parent = {}
    order = []
    for label in roots:
        root = I+label-1
        require(root not in parent, 'two roots in component')
        parent[root] = None
        stack = [root]
        while stack:
            v = stack.pop()
            order.append(v)
            for u in adj[v]:
                if u == parent[v]:
                    continue
                require(u not in parent, 'cycle in witness')
                parent[u] = v
                stack.append(u)
    require(len(order) == I+J, 'unrooted component')
    count = [0]*I+[1]*J
    diff = [F(0)]*I+[net.mu[j]-net.lam[j] for j in range(J)]
    for v in reversed(order):
        p = parent[v]
        if p is not None:
            count[p] += count[v]
            diff[p] += diff[v]
    bound = min(diff[v]/count[v] for v in range(I,I+J))
    require(0 < net.eps < bound, 'printed slack bound fails')
    require(any(B == tuple(basis) and all((x+s)[h] > 0 for h in B) for B,x,s in actions), 'slack witness fails at epsilon')
    return bound


def positive_float(x):
    v = float(x)
    require(v > 0 and math.isfinite(v), 'outside positive floating-point range')
    return v


def schedule_inputs(obj, net, actions, oracle):
    alphabet = obj['payoff_alphabet']
    require(alphabet == [0,1] and all(type(h) is int for h in alphabet), 'invalid payoff alphabet')
    require(obj['coupling'] == 'independent_arrivals_and_services', 'select the arrival/service coupling explicitly')
    require(sum(net.lam) < sum(net.mu), 'nonempty cut fails')
    require(not (max(net.theta) == 1 and min(net.theta) < 1), 'ordered Bernoulli KL is infinite')
    slack_bound = witness_bound(net, obj['slack_basis'], actions)
    require(not oracle['primal_degenerate'], 'degenerate feasible primal basis')
    require(not oracle['dual_degenerate'], 'degenerate feasible dual vertex')
    require(len(oracle['optimal_ids']) == 1, 'nonunique oracle')
    alpha, beta, H0 = (number(obj[h]) for h in ('alpha','beta','H0'))
    xmin = min(z for _,x,_ in actions for z in x if z > 0)
    require(beta > 1 and alpha >= 1 and H0 >= max(1,4/xmin), 'invalid episode parameters (36)')
    bound = 1.0
    for _,x,_ in actions:
        for j,m in enumerate(net.mu):
            r = sum(x[j::net.J])
            require(0 < r < m, 'load outside (34), undefined schedule')
            d = positive_float(m-r)
            h = -math.log1p(-positive_float((m-r)/m)) if 2*r > m else -math.log(positive_float(r/m))
            # Divide in stages to avoid forming d squared.
            term = (1.5*(positive_float(r+m)/d) + math.hypot(1/h, 3*math.sqrt(positive_float(r/m))*positive_float(m)/d))/d
            require(math.isfinite(term), 'unrepresentable alpha bound')
            bound = max(bound,term)
    require(positive_float(alpha) >= bound, 'alpha below (35)')
    return (positive_float(alpha),positive_float(beta),positive_float(H0)), {'x_min': str(xmin), 'slack_bound': str(slack_bound), 'alpha_bound_numeric': bound}


def stream(seed, replica, purpose):
    key = ('%d/%d/%s' % (seed, replica, purpose)).encode('ascii')
    return random.Random(int.from_bytes(hashlib.sha256(key).digest(),'big'))


def thresholds(x, lam, J):
    rows = []
    for i, rate in enumerate(lam):
        probs = [z/rate for z in x[i*J:(i+1)*J]]
        scale = 1
        for p in probs:
            scale = scale*p.denominator//math.gcd(scale,p.denominator)
        total = 0
        cumulative = []
        for p in probs:
            total += int(scale*p)
            cumulative.append(total)
        require(total == scale, 'routing balance error')
        rows.append(cumulative)
    return rows


def update(k, counts, sums, supports):
    line = [s/n+math.sqrt(math.log(k)/n) if n else math.inf for n,s in zip(counts,sums)]
    score = []
    for support in supports:
        if any(counts[h] == 0 for h,_ in support):
            score.append(math.inf)
        else:
            value = math.fsum(weight*line[h] for h,weight in support)
            require(math.isfinite(value), 'unrepresentable finite UCB')
            score.append(value)
    return line, score


def encode_indices(seq):
    return [{'positive_infinity': True} if x == math.inf else x for x in seq]


def later(t, dt):
    end = t+dt
    require(math.isfinite(end) and end > t, 'event or boundary outside clock resolution')
    return end


class QueueSystem:
    def __init__(self, net, tables, seed, replica):
        self.J = net.J
        self.arrival_rates = [positive_float(x) for x in net.lam]
        self.service_rates = [positive_float(x) for x in net.mu]
        self.theta = net.theta
        self.tables = tables
        self.action = None
        self.route_rng = stream(seed,replica,'route')
        self.arrival_rng = stream(seed,replica,'arrival')
        self.service_rng = stream(seed,replica,'service')
        self.reward_rng = stream(seed,replica,'reward')
        self.events = []
        self.waiting = [deque() for _ in net.mu]
        self.busy = [None]*net.J
        self.arrived = [0]*net.I
        self.serial = 0
        self.T = [0]*net.L
        self.S = [0]*net.L
        for i,rate in enumerate(self.arrival_rates):
            self.schedule(0.0,1,i,rate,self.arrival_rng)

    def schedule(self, t, kind, index, rate, rng):
        u = rng.random()
        while u == 0:
            u = rng.random()
        dt = -math.log1p(-u)/rate
        heapq.heappush(self.events,(later(t,dt),kind,index))

    def enqueue(self, job):
        i = job[2]
        row = self.tables[self.action][i]
        draw = self.route_rng.randrange(row[-1])
        j = next(j for j,upper in enumerate(row) if draw < upper)
        self.waiting[j].append(job)
        return j

    def start(self, j, t):
        if self.busy[j] is None and self.waiting[j]:
            self.busy[j] = self.waiting[j].popleft()
            self.schedule(t,0,j,self.service_rates[j],self.service_rng)

    def select(self, action, t):
        old = self.action
        self.action = action
        if old is None or old == action:
            return 0
        pending = sorted(job for q in self.waiting for job in q)
        for q in self.waiting:
            q.clear()
        for job in pending:
            self.enqueue(job)
        for j in range(self.J):
            self.start(j,t)
        return len(pending)

    def advance(self, end):
        while self.events and self.events[0][0] <= end:
            t,kind,index = heapq.heappop(self.events)
            if kind == 1:
                i = index
                self.arrived[i] += 1
                self.serial += 1
                j = self.enqueue((t,self.serial,i))
                self.start(j,t)
                self.schedule(t,1,i,self.arrival_rates[i],self.arrival_rng)
            else:
                j = index
                i = self.busy[j][2]
                h = i*self.J+j
                p = self.theta[h]
                self.T[h] += 1
                self.S[h] += int(self.reward_rng.randrange(p.denominator) < p.numerator)
                self.busy[j] = None
                self.start(j,t)


def simulate(net, tables, supports, tuning, horizon, seed, replica):
    env = QueueSystem(net,tables,seed,replica)
    alpha,beta,H0 = tuning
    start, k = 0.0, 1
    scores = [math.inf]*len(supports)
    trace = []
    while start < horizon:
        a = max(range(len(scores)), key=scores.__getitem__)
        moved = env.select(a,start)
        warm_end = later(start,alpha*math.log(2*net.J*k)**beta)
        end = later(warm_end,H0)
        before = env.T.copy()
        env.advance(min(horizon,warm_end))
        warm = [n-b for n,b in zip(env.T,before)]
        if horizon > warm_end:
            env.advance(min(horizon,end))
        complete = end <= horizon
        if complete:
            lines,scores = update(k,env.T,env.S,supports)
        if replica == 0:
            row = {'k': k, 'start': start, 'warm_end': warm_end, 'scheduled_end': end, 'through': min(end,horizon), 'complete': complete, 'action_id': a+1, 'waiting_reallocated': moved, 'warm_departures': warm, 'episode_departures': [n-b for n,b in zip(env.T,before)], 'T_through': env.T.copy(), 'S_through': env.S.copy()}
            if complete:
                row.update(line_ucb=encode_indices(lines),action_ucb=encode_indices(scores))
            trace.append(row)
        start = min(horizon,end)
        k += 1
    jobs = [0]*net.I
    for q in env.waiting:
        for job in q:
            jobs[job[2]] += 1
    for job in env.busy:
        if job is not None:
            jobs[job[2]] += 1
    for i,n in enumerate(jobs):
        require(env.arrived[i]-sum(env.T[i*net.J:(i+1)*net.J]) == n, 'type conservation failure')
    return {'D': env.T, 'S': env.S, 'arrivals': env.arrived, 'occupancy_by_type': jobs}, trace


def estimate(values):
    return {'mean': statistics.mean(values), 'mc_se': statistics.stdev(values)/math.sqrt(len(values))}


def evaluate(obj, net, actions, oracle):
    tuning, params = schedule_inputs(obj,net,actions,oracle)
    t = positive_float(number(obj['evaluation_time']))
    seed = integer(obj['seed'],'seed')
    R = integer(obj['replications'],'replications')
    require(R >= 2, 'need at least two independent replications')
    supports = [[(h,positive_float(z)) for h,z in enumerate(x) if z] for _,x,_ in actions]
    tables = [thresholds(x,net.lam,net.J) for _,x,_ in actions]
    samples = []
    trace = []
    for rep in range(R):
        sample, log = simulate(net,tables,supports,tuning,t,seed,rep)
        samples.append(sample)
        if rep == 0:
            trace = log
    Z = [float(dot(net.theta,row['D'])) for row in samples]
    benchmark = t*float(F(oracle['value']))
    stats = {'expected_departures': [estimate([row['D'][h] for row in samples]) for h in range(net.L)], 'expected_payoff_eq9': estimate(Z), 'observed_payoff_total': estimate([sum(row['S']) for row in samples]), 'reward_rate_eq1': estimate([z/t for z in Z]), 'regret_eq13': estimate([benchmark-z for z in Z])}
    stats['type_occupancy'] = [estimate([row['occupancy_by_type'][i] for row in samples]) for i in range(net.I)]
    stats['eq7_at_t'] = [estimate([t*float(net.lam[i])-sum(row['D'][i*net.J:(i+1)*net.J]) for row in samples]) for i in range(net.I)]
    stats['eq8_at_t'] = [estimate([t*float(net.mu[j]-net.eps)-sum(row['D'][j::net.J]) for row in samples]) for j in range(net.J)]
    return {'time': t, 'coupling': obj['coupling'], 'replications': R, 'seed': seed, 'schedule_checks': params, 'estimates': stats, 'samples': samples, 'first_replication_trace': trace}


def run(obj, oracle_only):
    fields = 'I J lambda mu theta epsilon payoff_alphabet slack_basis alpha beta H0 evaluation_time seed replications coupling'.split()
    require(isinstance(obj,dict) and set(obj) <= set(fields), 'expected compact primary-parameter object')
    net = Network(obj)
    actions, oracle = catalog(net)
    out = {'status': 'oracle_only', 'oracle': oracle}
    if not oracle_only:
        try:
            evaluation = evaluate(obj,net,actions,oracle)
            out.update(status='policy_evaluation',evaluation=evaluation)
        except (KeyError,TypeError,ValueError,ArithmeticError) as error:
            out.update(status='evaluation_blocked',reason=str(error))
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance',required=True)
    parser.add_argument('--output',required=True)
    parser.add_argument('--oracle-only',action='store_true')
    args = parser.parse_args()
    try:
        with open(args.instance,encoding='utf-8') as f:
            obj = json.load(f,parse_float=Decimal)
        out = run(obj,args.oracle_only)
        payload = json.dumps(out,allow_nan=False)
    except (KeyError,TypeError,ValueError,ArithmeticError) as error:
        payload = json.dumps({'status':'invalid_or_unsupported','reason':str(error)})
    with open(args.output,'w',encoding='utf-8') as f:
        f.write(payload+'\n')


if __name__ == '__main__':
    main()
