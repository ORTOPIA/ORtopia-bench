"""solver.py: sequential EC.22--EC.29 and exact-ABS EC.37--EC.39.

Supplied complete facets and source-valid M coefficients are used verbatim.
Their mathematical provenance is an external instance proof obligation, not
something certified by numeric/dimensional validation. No projection samples,
price bounds, angle reference, or real-time capacity constraints are added.
Validation constructs the exact first-stage model. The second-stage builder is
invoked only after a certified first-stage optimum supplies its fixed inputs;
validation never fabricates a day-ahead handoff.
"""
import argparse
import json
import math
import time
import traceback
import gurobipy as gp
from gurobipy import GRB

def require(ok, message):
    if not ok:
        raise ValueError(message)

def path(data, name):
    cur = data
    for key in name.split('.'):
        require(isinstance(cur, dict) and key in cur, 'Missing required field: ' + name)
        cur = cur[key]
    return cur

def finite(x):
    return type(x) in (int, float) and math.isfinite(x)

def keys(obj, expected, name):
    require(isinstance(obj, dict), name + ' must be an object')
    require(set(obj) == set(expected), name + ': expected exactly keys ' + repr(list(expected)))

def identifiers(obj, name):
    require(isinstance(obj, list) and all((isinstance(x, str) for x in obj)), name + ' must be an array of strings')
    require(len(obj) == len(set(obj)), name + ' contains duplicate identifiers')
    return obj

def numbers(data, name, indices):
    obj = path(data, name)
    keys(obj, indices, name)
    require(all((finite(v) for v in obj.values())), name + ' requires finite numeric values (not booleans)')
    return obj

def validate(data):
    md = path(data, 'metadata')
    for f in ('instance_id', 'size', 'scale', 'seed', 'generator'):
        path(data, 'metadata.' + f)
    require(isinstance(md['instance_id'], str) and isinstance(md['generator'], str), 'metadata instance_id and generator must be strings')
    require(md['size'] in ('small', 'medium', 'large'), 'Invalid metadata.size')
    require(type(md['scale']) is int and md['scale'] >= 1, 'metadata.scale must be a positive integer')
    require(type(md['seed']) is int, 'metadata.seed must be an integer')
    s = path(data, 'sets')
    require(set(('N','Z','C','R','G','G_SLOW','G_FAST','L')) <= set(s), 'Missing sets')
    for k in s:
        identifiers(s[k], 'sets.' + k)
    require(not set(s['G_SLOW']) & set(s['G_FAST']) and set(s['G_SLOW']) | set(s['G_FAST']) == set(s['G']), 'Invalid generator partition')
    
    bids = path(data, 'bids_by_generator')
    keys(bids, s['G'], 'bids_by_generator')
    owner = {}
    for g in s['G']:
        for i in identifiers(bids[g], 'bids_by_generator[' + g + ']'):
            require(i not in owner, 'Bid belongs to multiple generators: ' + i)
            owner[i] = g
    require(bool(owner), 'The bid set I must be nonempty')
    for name, src, dst in [('generator_node', 'G', 'N'), ('generator_zone', 'G', 'Z'), ('consumer_node', 'C', 'N'), ('consumer_zone', 'C', 'Z'), ('generator_reserve_area', 'G', 'R'), ('node_zone', 'N', 'Z'), ('line_from', 'L', 'N'), ('line_to', 'L', 'N')]:
        obj = path(data, name)
        keys(obj, s[src], name)
        require(all((isinstance(x, str) and x in s[dst] for x in obj.values())), name + ': invalid reference')
    for kind, idx in [('generator', 'G'), ('consumer', 'C')]:
        for a in s[idx]:
            require(data[kind + '_zone'][a] == data['node_zone'][data[kind + '_node'][a]], kind + ' node/zone mismatch: ' + a)
    for name in ('K_g', 'Q_g_L', 'M_g'):
        numbers(data, name, s['G_SLOW'])
    for name in ('Q_g_R', 'Q_g_U', 'projection.Q_g'):
        numbers(data, name, s['G'])
    for name in ('P_i', 'Q_i'):
        numbers(data, name, owner)
    for name in ('P_c', 'Q_c'):
        numbers(data, name, s['C'])
    for name in ('P_r', 'Q_r'):
        numbers(data, name, s['R'])
    for name in ('F_l', 'B_l'):
        numbers(data, name, s['L'])
    require(all((x >= 0 for x in data['F_l'].values())), 'F_l must be nonnegative')
    numbers(data, 'projection.Q_n', s['N'])
    facets = identifiers(path(data, 'derived.facets'), 'derived.facets')
    V = path(data, 'derived.V')
    keys(V, facets, 'derived.V')
    for f in facets:
        keys(V[f], s['Z'], 'derived.V row ' + f)
        require(all((finite(x) for x in V[f].values())), 'Nonfinite/nonnumeric derived.V entry')
    numbers(data, 'derived.W', facets)
    ph = path(data, 'derived.P_hat')
    require(finite(ph) and ph == max(data['P_i'].values()), 'derived.P_hat must equal max(P_i) exactly')
    if 'u_bar_DA' in data['derived']:
        ub = numbers(data, 'derived.u_bar_DA', s['G_SLOW'])
        require(all((type(v) is int and v in (0, 1) for v in ub.values())), 'derived.u_bar_DA requires integer 0/1 values')
    if 'p_bar_DA' in data['derived']:
        numbers(data, 'derived.p_bar_DA', s['Z'])
    return (s, bids, owner)

class Builder:

    def __init__(self, data, s, bids, owner):
        self.data, self.s, self.bids, self.owner = (data, s, bids, owner)

    def build(self, rt=False, handoff=None):
        D, S, bids, owner = (self.data, self.s, self.bids, self.owner)
        N, Z, C, R, G, H, T, L = [S[k] for k in ('N', 'Z', 'C', 'R', 'G', 'G_SLOW', 'G_FAST', 'L')]
        I = list(owner)
        F, V, W = [D['derived'][k] for k in ('facets', 'V', 'W')]
        gn, gz, cn, cz, gr = [D[k] for k in ('generator_node', 'generator_zone', 'consumer_node', 'consumer_zone', 'generator_reserve_area')]
        q, ql = (D['Q_i'], D['Q_g_L'])
        qr, qu, pc, qc, pr, rr, pi, K, M = [D[k] for k in ('Q_g_R', 'Q_g_U', 'P_c', 'Q_c', 'P_r', 'Q_r', 'P_i', 'K_g', 'M_g')]
        m = gp.Model('day_ahead_complete_facets')
        m.Params.LogToConsole = 0
        vs = {}

        def var(name, idx, lb=0, ub=GRB.INFINITY, vtype=GRB.CONTINUOUS):
            out = {}
            for j, k in enumerate(idx):
                out[k] = m.addVar(lb=lb[k] if isinstance(lb, dict) else lb, ub=ub[k] if isinstance(ub, dict) else ub, vtype=vtype, name=name + '[' + str(j) + ']')
            vs[name] = out
            return out

        def row(name, index, expr):
            m.addConstr(expr, name=name + '[' + str(index) + ']')

        def injection(a, gm, cm, u, v, x):
            return gp.quicksum((ql[g] * u[g] for g in H if gm[g] == a)) + gp.quicksum((q[i] * v[i] for i in I if gm[owner[i]] == a)) - gp.quicksum((qc[c] * (1 - x[c]) for c in C if cm[c] == a))
        u = var('u', H, ub=1, vtype=GRB.BINARY)
        v = var('v', I, ub={i: GRB.INFINITY if owner[i] in H else 1 for i in I})
        w = var('w', G, ub={g: GRB.INFINITY if g in H else 1 for g in G})
        x = var('x', C, ub=1)
        y = var('y', R, ub=1)
        p = var('p', Z, lb=-GRB.INFINITY)
        sg = var('sigma_g', H)
        si = var('varsigma', I)
        tau = var('tau', G)
        nu = var('nu', G)
        sc = var('sigma_c', C)
        sr = var('sigma_r', R)
        rho = var('rho', Z, lb=-GRB.INFINITY)
        price = var('pi', R)
        phi = var('phi', ['scalar'], lb=-GRB.INFINITY)['scalar']
        gamma = var('gamma', F)
        cost = gp.quicksum((K[g] * u[g] for g in H)) + gp.quicksum((pi[i] * q[i] * v[i] for i in I)) + gp.quicksum((pc[c] * qc[c] * x[c] for c in C)) + gp.quicksum((pr[r] * rr[r] * y[r] for r in R))
        m.setObjective(cost, GRB.MINIMIZE)
        for j, g in enumerate(H):
            for k, i in enumerate(bids[g]):
                row('da_slow_production_commitment_link', str(j) + ',' + str(k), v[i] <= u[g])
            row('da_slow_reserve_commitment_link', j, w[g] <= u[g])
            row('da_slow_capacity', j, ql[g] * u[g] + gp.quicksum((q[i] * v[i] for i in bids[g])) + qr[g] * w[g] <= qu[g])
            row('da_slow_linked_family_surplus', j, sg[g] >= ql[g] * rho[gz[g]] + gp.quicksum((si[i] for i in bids[g])) + tau[g] - ql[g] * nu[g] - K[g] - M[g] * (1 - u[g]))
        for j, g in enumerate(G):
            for k, i in enumerate(bids[g]):
                row('da_production_surplus', str(j) + ',' + str(k), si[i] >= q[i] * (rho[gz[g]] - nu[g] - pi[i]))
            row('da_generator_reserve_surplus', j, tau[g] >= qr[g] * (price[gr[g]] - nu[g]))
        for j, g in enumerate(T):
            row('da_fast_capacity', j, gp.quicksum((q[i] * v[i] for i in bids[g])) + qr[g] * w[g] <= qu[g])
        for j, c in enumerate(C):
            row('da_consumer_surplus', j, sc[c] >= qc[c] * (rho[cz[c]] - pc[c]))
        for j, r in enumerate(R):
            row('da_reserve_balance', j, gp.quicksum((qr[g] * w[g] for g in G if gr[g] == r)) >= rr[r] * (1 - y[r]))
            row('da_reserve_response_surplus', j, sr[r] >= rr[r] * (price[r] - pr[r]))
        for j, z in enumerate(Z):
            row('da_zonal_net_position', j, p[z] == injection(z, gz, cz, u, v, x))
            row('da_zonal_price_support', j, rho[z] + phi + gp.quicksum((V[f][z] * gamma[f] for f in F)) == 0)
        m.addConstr(gp.quicksum((p[z] for z in Z)) == 0, name='da_system_balance')
        for j, f in enumerate(F):
            row('da_exact_projected_domain', j, gp.quicksum((V[f][z] * p[z] for z in Z)) <= W[f])
        parentheses = gp.quicksum((sg[g] for g in H)) - gp.quicksum((gp.quicksum((si[i] for i in bids[g])) + tau[g] for g in T)) + gp.quicksum((qu[g] * nu[g] for g in G)) + gp.quicksum((sc[c] for c in C)) + gp.quicksum((sr[r] for r in R)) + gp.quicksum((W[f] * gamma[f] for f in F))
        revenue = gp.quicksum((rho[z] * sum((qc[c] for c in C if cz[c] == z)) for z in Z)) + gp.quicksum((rr[r] * price[r] for r in R))
        m.addConstr(cost <= revenue - parentheses, name='da_european_pricing_support')
        m.update()
        return (m, vs)
STATUS_NAMES = ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED', 'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT')
STATUS = {getattr(GRB, k): k for k in STATUS_NAMES if hasattr(GRB, k)}

def status(code):
    return STATUS.get(code, 'STATUS_' + str(code))