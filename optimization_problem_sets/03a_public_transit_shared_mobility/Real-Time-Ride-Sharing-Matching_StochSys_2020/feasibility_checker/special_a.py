"""P0019 registered large-instance feasibility checks."""

import numpy as np

def _array(sol, name, shape=None, low=0, high=2 ** 31 - 1, *, real=False):
    if name not in sol:
        raise ValueError(f'Missing array {name}')
    v = np.asarray(sol[name])
    if v.dtype.kind not in ('biuf' if real else 'biu'):
        raise ValueError(f'{name} must be a real numeric array' if real else f'{name} must use integer or boolean dtype')
    if shape is not None and v.shape != shape:
        raise ValueError(f'{name} must have shape {shape}')
    if real:
        v = v.astype(np.float64)
        if not np.isfinite(v).all():
            raise ValueError(f'{name} must contain finite numbers')
        return v
    if v.size and (int(v.min()) < low or int(v.max()) > high):
        raise ValueError(f'{name} must lie in [{low}, {high}]')
    return v.astype(np.int64, copy=False)

def _paths(d, a, sol):
    from pathwise19 import rollout, audit_shared_policy
    params = _array(sol, 'params', (3,), real=True)
    with np.errstate(over='raise', invalid='raise', divide='raise'):
        rewards, actions, _ = rollout(d, a, params, collect=True)
        if 'action' in sol and (not np.array_equal(_array(sol, 'action', actions.shape, -1, 1), actions)):
            raise ValueError('action disagrees with shared policy')
        if 'lower_by_leaf' in sol and (not np.array_equal(_array(sol, 'lower_by_leaf', rewards.shape), rewards)):
            raise ValueError('lower_by_leaf disagrees with replay')
        detail = audit_shared_policy(d, a, params, actions, rewards)
    return dict(passed=True, objective=None, _leaf_rewards=rewards, objective_sense='pathwise_vector', minimum_leaf_reward=int(rewards.min()), maximum_leaf_reward=int(rewards.max()), mean_leaf_reward_diagnostic=float(rewards.mean()), **detail)

def _grade(pid, d, a, sol):
    return _paths(d, a, sol)

def grade(pid, d, arrays, sol):
    """Do not treat an unavailable verifier as evidence of an infeasible solution."""
    if d.get('problem', pid) != pid:
        return dict(passed=None, objective=None, reason='Unknown or mismatched problem')
    try:
        data = {k: arrays[k] for k in arrays}
    except Exception as exc:
        return dict(passed=None, objective=None, reason='Instance data unavailable: ' + type(exc).__name__)
    try:
        return _grade(pid, d, data, sol)
    except (ValueError, ArithmeticError, RecursionError) as exc:
        return dict(passed=False, objective=None, reason=str(exc)[:240] or 'Invalid decision or infeasible policy')
    except Exception as exc:
        return dict(passed=None, objective=None, reason='Check trusted replay dependencies and instance schema: ' + type(exc).__name__)
