"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0482-REAL45-R3') != 'P0482-REAL45-R3':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}


from fractions import Fraction as Q
import itertools
import numpy as np

def evaluate(x, dec):
    assert type(dec) is dict and set(dec) in ({'controls'}, {'controls', 'objective_value'})
    assert all((type(u) in (int, float) and math.isfinite(u) for branch in dec['controls'] for row in branch for u in row))
    U = np.array(dec['controls'])
    H = x['H']
    B = len(x['leader_branch_speeds_m_s'])
    N = x['followers']
    fork = x['fork_step']
    assert U.shape == (B, N, H) and np.array_equal(U[:, :, :fork], np.tile(U[:1, :, :fork], (B, 1, 1)))
    dt = float(Q(x['dt']))
    params = x['parameters']
    K = np.array(params['feedback'])
    tube = np.array(params['tube_generators']).T
    widths = np.array([float(Q(w)) for w in params['tube_halfwidths']])
    assert abs(dt - 0.2) < 1e-07
    assert np.allclose(K, [-2, -3]) and np.allclose(params['F'], np.eye(2)) and (params['Q'] == 9) and (params['R'] == 1)
    for a, b, c in itertools.product((-1, 1), repeat=3):
        z = tube @ (widths * [a, b])
        new = z + dt * np.array([z[1], K @ z + c * 0.03])
        assert np.all(abs(np.linalg.solve(tube, new)) <= widths + 1e-12)
    leader = np.c_[np.zeros(B), np.cumsum(np.array(x['leader_branch_speeds_m_s'])[:, :H] * dt, axis=1)]
    init = x['initial_pos_m_speed_m_s']
    W = x['disturbance_replay_m_s2']

    pl,ph=params['position_limits_m']
    vl,vh=params['speed_limits_m_s']
    al,ah=params['acceleration_limits_m_s2']
    assert pl<ph and 0<=vl<vh and al<0<ah
    assert params['standstill_gap_m']>0 and Q(params['time_headway_s'])>0
    assert np.max(np.abs(np.array(W)))<=0.03+1e-12
    def envelope(p, v, g, actual):
        m = 0 if actual else 1
        assert pl + 0.1*m - 1e-09 <= p <= ph - 0.1*m + 1e-09 and vl + 0.15 * m - 1e-09 <= v <= vh - 0.15 * m + 1e-09 and (g >= params["standstill_gap_m"] + 0.2 * m - 1e-09)
    val = 0
    res = 0.0
    for b in range(B):
        state = np.array(init)
        actual = state.copy()
        history = np.zeros(N)
        for j in range(H + 1):
            errors = state[:, 0] - np.r_[leader[b, j], state[:-1, 0]] + params['standstill_gap_m'] + float(Q(params['time_headway_s'])) * state[:, 1]
            history += errors * dt
            s = errors + float(Q(params['integral_gain'])) * history
            for i in range(N):
                envelope(*state[i], (leader[b, j] if not i else state[i - 1, 0]) - state[i, 0], False)
                envelope(*actual[i], (leader[b, j] if not i else actual[i - 1, 0]) - actual[i, 0], True)
                assert np.all(abs(np.linalg.solve(tube, actual[i] - state[i])) <= widths + 1e-09)
            if j == H:
                res = max(res, np.max(abs(s)))
                continue
            for i in range(N):
                u = U[b, i, j]
                gap = (s[i - 1] * x['beta'] if i else 0.0) - s[i]
                val += math.sqrt(params['Q'] * gap ** 2) + abs(u) + np.linalg.norm(state[i] - np.array([init[i][0] + j * dt * init[i][1], init[i][1]]))
                act = u + K @ (actual[i] - state[i])
                assert al+0.28 - 1e-09 <= u <= ah-0.28 + 1e-09 and al <= act <= ah
                state[i] += dt * np.array([state[i, 1], u])
                actual[i] += dt * np.array([actual[i, 1], act + W[b][i][j]])
    assert res < 1e-08
    if 'objective_value' in dec:
        assert type(dec['objective_value']) in (float, int) and abs(dec['objective_value'] - val / B) <= 1e-06
    return val / B
