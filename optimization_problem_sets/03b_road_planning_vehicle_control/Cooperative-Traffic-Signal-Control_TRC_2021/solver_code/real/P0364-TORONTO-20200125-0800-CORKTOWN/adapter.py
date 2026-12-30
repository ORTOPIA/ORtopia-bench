"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0364-TORONTO-20200125-0800-CORKTOWN') != 'P0364-TORONTO-20200125-0800-CORKTOWN':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = check_P0364(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Invalid) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'Deterministic regional policies on the registered three evaluation trajectories', 'optimality_checked': False, 'value': score}
import hashlib
from collections import defaultdict, deque
from fractions import Fraction
import random, hashlib
import numpy as np

class Invalid(Exception):
    pass

def require(c, label):
    if not c:
        raise Invalid(label)

def known(c, label):
    if not c:
        raise Unknown(label)

def evaluate(d, policy):
    i = d['experimental_scenarios'][0]
    edges = i['completed_network']['edges']
    nn = len(i['completed_network']['coordinates'])
    m = len(edges)
    cp = i['control_parameters']
    par = i['traffic_flow']
    H = par['simulation_duration']
    step = cp['control_interval']
    groups = [x['intersections'] for x in i['agent_configuration']['agent_regions']]
    assert len(groups) == 2
    zone = {v: j for j, reg in enumerate(groups) for v in reg}
    inbound = [[k for k, e in enumerate(edges) if e['to'] == v] for v in range(nn)]
    routes = {}
    for org in range(nn):

        def visit(node, seq, history, lens):
            if node != org and (org, node) not in routes or (node != org and lens < routes[org, node][0]):
                routes[org, node] = (lens, tuple(seq))
            for n, e in enumerate(edges):
                if e['from'] == node and e['to'] not in history:
                    visit(e['to'], seq + [n], history | {e['to']}, lens + e['length_m'])
        visit(org, [], {org}, 0.0)

    def demand(seed):
        rng = np.random.default_rng(seed)
        t = np.arange(H)[:, None]
        o = np.arange(nn)[None, :]
        waves = 1 + 0.23 * np.sin(2 * np.pi * t / H + 0.27 * o) + 0.13 * np.sin(4 * np.pi * t / H + 0.6)
        waves /= waves.mean(axis=0)
        counts = rng.poisson(par['entry_rate_per_lane_per_second'] * np.array(par['origin_rate_multipliers'])[None, :] * waves)
        arrivals = [[] for _ in range(H)]
        for t, org in zip(*np.nonzero(counts)):
            for r in range(int(counts[t, org])):
                idx = int(rng.integers(nn - 1))
                dest = idx + int(idx >= org)
                arrivals[t].append(routes[int(org), dest][1])
        return arrivals
    lev = lambda q: 0 if q <= 5 else 1 if q <= 10 else 2

    def replay(arrivals, Hsearch, ep=None, forced=None):
        q = [deque() for e in edges]
        ext = [deque() for e in edges]
        trav = {}
        scheduled = defaultdict(list)
        phase = [v % 4 for v in range(nn)]
        start = [0] * nn
        green_at = [-1] * nn
        nextp = [0] * nn
        want = phase.copy()
        occ = [0] * m
        active = []
        completed = 0
        history=[]
        sampled = 0
        prev = [0] * len(groups)
        netwait = extwait = 0
        digest = hashlib.sha256()
        if ep:
            rng = random.Random(ep['policy_seed'])

        def highest(ks):
            return min(ks, key=lambda k: (-occ[k] / (edges[k]['length_m'] * edges[k]['lanes']), k))
        for t in range(Hsearch):
            if t % step == 0:
                if forced is None:
                    lens = [sum((len(q[k]) for k in inbound[v])) for v in range(nn)]
                    obs = []
                    for n, grp in enumerate(groups):
                        a, b = sorted(grp, key=lambda v: (-lens[v], v))[:2]
                        obs.append([lev(sum((lens[v] for v in grp))), a, lev(lens[a]), b, lev(lens[b]), prev[n]])
                    both=tuple(map(tuple,obs))
                    modes=[policy(i,both[i],both[1-i],tuple(history))for i in (0,1)]
                    if any(type(a) is not int or a not in (0,1) for a in modes):raise ValueError('phase')
                    history.append(tuple(modes))
                    assert len(modes) == 2 and set(modes) <= {0, 1}
                prev = list(modes)
                for n in range(nn):
                    if not modes[zone[n]]:
                        want[n] = edges[highest(inbound[n])]['phase_at_destination']
            for route in arrivals[t]:
                idx = len(active)
                active.append([route, 0])
                ext[route[0]].append(idx)

            def enter(idx, k):
                due = t + edges[k]['free_flow_seconds']
                occ[k] += 1
                trav[idx] = (k, due)
                scheduled[due].append((idx, k))
            for k, e in enumerate(edges):
                while ext[k] and occ[k] < e['storage_vehicles']:
                    enter(ext[k].popleft(), k)
            for idx, k in scheduled.pop(t, []):
                assert trav.pop(idx) == (k, t)
                q[k].append(idx)
            for n in range(nn):
                if green_at[n] >= 0:
                    if green_at[n] > t:
                        continue
                    assert green_at[n] == t
                    phase[n] = nextp[n]
                    start[n] = t
                    green_at[n] = -1
                age = t - start[n]
                target = phase[n]
                if age == cp['phase_max_duration']:
                    target = edges[highest([k for k in inbound[n] if edges[k]['phase_at_destination'] != phase[n]])]['phase_at_destination']
                elif age >= cp['phase_min_duration']:
                    if modes[zone[n]] == 0:
                        target = want[n]
                    elif age >= i['completed_periodic_green_seconds']:
                        target = (phase[n] + 1) % 4
                if target != phase[n]:
                    assert cp['phase_min_duration'] <= age <= cp['phase_max_duration']
                    nextp[n] = target
                    green_at[n] = t + cp['yellow_duration'] + cp['all_red_duration']
            if not t % 2:
                for n in [(t + h) % nn for h in range(nn)]:
                    if green_at[n] >= 0:
                        continue
                    for k in inbound[n]:
                        if edges[k]['phase_at_destination'] != phase[n]:
                            continue
                        for lane in range(edges[k]['lanes']):
                            if not q[k]:
                                break
                            idx = q[k][0]
                            route, pos = active[idx]
                            assert route[pos] == k
                            nxt = route[pos + 1] if pos + 1 < len(route) else None
                            if nxt is not None and occ[nxt] >= edges[nxt]['storage_vehicles']:
                                break
                            q[k].popleft()
                            occ[k] -= 1
                            if nxt is not None:
                                active[idx][1] = pos + 1
                                enter(idx, nxt)
                            else:
                                completed += 1
            onroad = sum(map(len, q))
            off = sum(map(len, ext))
            netwait += onroad
            extwait += off
            assert len(active) == off + sum(occ) + completed and sum(occ) == len(trav) + onroad
            assert all((0 <= o <= e['storage_vehicles'] for o, e in zip(occ, edges)))
            if (t + 1) % step == 0:
                sampled += onroad
        return sampled
    seeds = [50364, 50365, 50366]
    return Fraction(sum((replay(demand(seed), H) for seed in seeds)), len(groups) * len(seeds) * (H // step))

class Unknown(Exception):
    pass

def check_P0364(x, d):
    s, = d['scenarios']
    p = s['policy']
    pol = p.get('type', '')
    if pol == 'deterministic_observation_table':
        require(len(p['agents']) == 2 and p.get('initial_previous_actions', [0, 0]) == [0, 0], 'regional controller initialization')
        records = []
        tables = []
        defaults = []
        for j, m in enumerate(p['agents']):
            require(m['agent_id'] == j and m['default_action'] in [0, 1] and all((a in [0, 1] for a in m['action_table'])), 'regional policy')
            records.append({tuple(v): i for i, v in enumerate(m['observation_states'])})
            tables.append({tuple(v): a for v, a in zip(m['feature_rows'], m['action_table'], strict=True)})
            require(len(tables[-1]) == len(m['action_table']) and len(records[-1]) == len(m['observation_states']), 'duplicate observation or feature')
            defaults.append(m['default_action'])

        def policy(obs, prev):
            actions = []
            for i, (lev, a, la, b, lb, _) in enumerate(obs):
                k = records[i].get((lev, a, b, la, lb))
                actions.append(tables[i].get((k, prev[i], prev[1 - i], obs[1 - i][0]), defaults[i]))
            return actions
    elif pol == 'queue_class_policy':
        raise Unknown('Submit the deterministic observation table for a queue-class policy')
    else:
        if pol == 'fixed_reproducible_regional_policy':
            known([r['policy'] for r in p['regional_policies_by_agent_order']] == [dict(type='constant', value=0)] * 2, 'policy')
        else:
            known(p['description'] == dict(type='constant', action=0), 'unknown policy')
        policy = lambda obs, prev: [0, 0]
    cost = evaluate(x, policy)
    return cost
