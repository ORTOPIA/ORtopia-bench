"""P0364. A policy is queried on the current observation and past actions only."""
import math
from fractions import Fraction
import random


def _probability(p):
    if type(p) not in (int, float) or not 0 <= p <= 1:
        raise ValueError("Probability of action 1 must lie in [0,1]")
    return p


def _agent(rule, width, horizon):
    if type(rule) is not dict or rule.keys() != {'default', 'rows'} or type(rule['rows']) is not list:
        raise ValueError("An agent needs default and rows")
    default = _probability(rule['default'])
    table = {}
    remember = False
    for row in rule['rows']:
        if type(row) is not list or len(row) != 3:
            raise ValueError("Expected [past_actions, observation, probability_one]")
        history, obs, p = row
        if history is not None:
            if (type(history) is not list or len(history) % width or len(history) >= width * horizon
                    or any(type(x) is not int or x not in (0, 1) for x in history)):
                raise ValueError("Invalid past action sequence")
            history = tuple(history)
            remember = True
        if type(obs) is not list or len(obs) != 6 * width or any(type(x) is not int for x in obs):
            raise ValueError("Wrong observation dimensions or types")
        for i in range(0, len(obs), 6):
            if (any(obs[i + j] not in (0, 1, 2) for j in (0, 2, 4))
                    or obs[i + 5] not in (0, 1)):
                raise ValueError("Invalid queue class or previous action")
        key = history, tuple(obs)
        if key in table:
            raise ValueError("Duplicate policy key")
        table[key] = _probability(p)
    return default, table, remember


def _episode(module, net, policies, seed):
    env = module.Environment(net, seed)
    rng = random.Random(seed + 700000)
    history = [[] for _ in policies]
    trace = []
    observations, _, _ = env.snapshot()
    for _ in range(net.duration // net.interval):
        actions = []
        for i, (default, table, remember) in enumerate(policies):
            obs = observations[i]
            p = table.get((None, obs), default)
            if remember:
                p = table.get((tuple(history[i]), obs), p)
            actions.append(int(rng.random() < p))
        for i, (_, _, remember) in enumerate(policies):
            if remember:
                history[i].extend(actions[j] for j in [i] + net.neighbors[i])
        trace.append(actions)
        env.choose_modes(actions)
        for _ in range(net.interval):
            env.step()
        observations, queues, _ = env.snapshot()
        env.sampled_queues.append(queues)
    result = env.metrics(trace)
    if result['validation']['passed'] is not True:
        raise ValueError("Traffic dynamics failed conservation, storage or signal checks")
    return dict(seed=seed, objective=result['objective_average_queue_per_agent'],
                queue_sum=int(result['sampled_queue_sum']), denominator=int(result['objective_denominator']),
                unfinished_trips=[v for v in range(env.generated) if v not in env.finished],
                remaining_on_network=result['remaining_on_network'],
                remaining_at_origins=result['remaining_at_origins'])


def check(module, data, candidate):
    """Reuse the environment and the registered evaluation seeds, never train."""
    if candidate.get('policy_format') != 'observation_table_v1':
        raise ValueError("Unknown policy format")
    if candidate.keys() - {'policy_format', 'scenarios', 'problem_id', 'instance_sha256',
                           'objective', 'objective_value', 'objective_sense', 'status'}:
        raise ValueError("Unexpected policy fields")
    settings = data['completed_learning']
    cases = data['experimental_scenarios']
    submitted = candidate['scenarios']
    if type(submitted) is not list or len(submitted) != len(cases):
        raise ValueError("Submit one policy for every input scenario")
    episodes = []
    for index, (case, spec) in enumerate(zip(cases, submitted)):
        if (type(spec) is not dict or spec.keys() != {'name', 'agents'}
                or spec['name'] != case['name']):
            raise ValueError("Expected one named scenario with shared agent rules")
        net = module.Network(case)
        if type(spec['agents']) is not list or len(spec['agents']) != net.A:
            raise ValueError("A policy for each region is required")
        policies = [_agent(rule, 1 + len(net.neighbors[i]), net.duration // net.interval)
                    for i, rule in enumerate(spec['agents'])]
        for e in range(settings['evaluation_episodes']):
            seed = settings['seed'] + index * 100000 + 50000 + e
            episodes.append(_episode(module, net, policies, seed))
    objective = float(sum(Fraction(ep['queue_sum'], ep['denominator'])
                          for ep in episodes) / len(episodes))
    for key in ('objective', 'objective_value'):
        if key in candidate and (type(candidate[key]) not in (int, float)
                                 or not math.isclose(candidate[key], objective, abs_tol=1e-8)):
            raise ValueError("Declared objective differs from policy replay")
    return dict(passed=True, objective_recomputed=objective, episodes=episodes,
                scenarios_checked=len(cases), evaluation_episodes_checked=len(episodes))
