from __future__ import annotations
from importlib.util import spec_from_file_location as _inline_spec
import time as _wallclock
_active_deadline = float("inf")
def _check_deadline():
    if _wallclock.monotonic() >= _active_deadline:
        raise TimeoutError("Instance solve budget exhausted")

__doc__ = """Conservative feasible train schedules plus exact three-phase speed certificates."""
import math, itertools

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_inline_spec(__name__+'_model_constraints',_ValidationPath(__file__).with_name('model_constraints.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)

def type_order(c, t):
    _check_deadline()

    # Prefixes with the same two trailing train types and remaining counts
    # have identical feasible continuations under the two-successor rule.
    failed = set()
    def search(seq, c, t):
        _check_deadline()
        state = (tuple(seq[-2:]), c, t)
        if state in failed:
            return None
        if not c and (not t):
            return seq if all((sum(seq[i + 1:i + 3]) == int(i < len(seq) - 1) if v == 0 else sum(seq[i + 1:i + 3]) <= 1 for i, v in enumerate(seq))) else None
        for v, n in [(0, c), (1, t)]:
            _check_deadline()
            if not n:
                continue
            s = seq + [v]
            if len(s) >= 3 and (s[-3] == 0 and sum(s[-2:]) != 1 or (s[-3] == 1 and sum(s[-2:]) > 1)):
                continue
            z = search(s, c - (v == 0), t - (v == 1))
            if z is not None:
                return z
        failed.add(state)
        return None
    return search([], c, t)

def solve(data, time_limit=3600):
    _check_deadline()
    d = data['completed_model']
    profiles = []
    bad = []
    maxres = 0
    for s, (duration, L) in enumerate(zip(d['durations'], d['lengths'])):
        _check_deadline()
        phase = 20
        v = L / (duration - phase)
        a = v / phase
        b = -v / phase
        lin = 0.5 * v * phase
        lcr = v * (duration - 2 * phase)
        lout = 0.5 * v * phase
        res = abs(lin + lcr + lout - L)
        maxres = max(maxres, res)
        if v > d['speed_limits'][s] or a > d['acceleration_limit'] or -b > d['deceleration_limit']:
            bad.append('speed_or_acceleration')
        profiles.append(dict(section=s, duration=duration, length=L, v_in=0, v_cru=v, v_out=0, acceleration=a, deceleration=b, acceleration_seconds=phase, cruise_seconds=duration - 2 * phase, deceleration_seconds=phase, distance_in=lin, distance_cruise=lcr, distance_out=lout))
    head = max(d['hmin'], max(d['durations']) + d['delta'] + max((p['v_cru'] for p in profiles)) / d['emergency_braking'])
    head = math.ceil(head)
    if head > d['hmax']:
        raise ValueError('Safety-compatible headway exceeds existing maximum; refusing to silently change it')
    trains = []
    qcertificate = []
    fixed_margin = float('inf')
    brake_margin = float('inf')
    objective = 0
    for direction, count in enumerate(d['directions']):
        _check_deadline()
        types = type_order(count['common'], count['through'])
        if types is None:
            raise ValueError('Original common/through counts cannot satisfy precedence rules')
        offset = [0]
        for du in d['durations']:
            _check_deadline()
            offset.append(offset[-1] + du)
        group = []
        for i, typ in enumerate(types):
            _check_deadline()
            ts = [i * head + v for v in offset]
            group.append(ts)
            objective += ts[-1]
            trains.append(dict(direction=direction, id=i, type='through' if typ else 'common', times=ts, speed_profiles=[dict(p, t_bc=ts[p['section']] + 20, t_ec=ts[p['section'] + 1] - 20) for p in profiles]))
        for i in range(len(group)):
            _check_deadline()
            for j in range(i + 1, len(group)):
                _check_deadline()
                for s, p in enumerate(profiles):
                    _check_deadline()
                    fixed_margin = min(fixed_margin, group[j][s] - group[i][s + 1] - d['delta'])
                    sp = s if s in d['moving_sections'] else s + 1
                    if sp >= len(profiles):
                        continue
                    theta1 = int(group[i][sp + 1] >= group[j][s])
                    theta2 = int(group[i][sp + 1] <= group[j][s + 1])
                    zeta = theta1 * theta2
                    margin = group[j][s + 1] - group[i][sp + 1] - p['v_cru'] / d['emergency_braking'] - d['delta']
                    if zeta:
                        brake_margin = min(brake_margin, margin)
                    qcertificate.append(dict(direction=direction, leading=i, following=j, s=s, sprime=sp, lambda_ij=1, theta_check=theta1, theta_hat=theta2, zeta=zeta, safety_residual=margin if zeta else None, sigma=0))
                    if zeta and margin < -1e-06:
                        bad.append('braking_safety')
        if any((not d['hmin'] <= group[i + 1][0] - group[i][0] <= d['hmax'] for i in range(len(group) - 1))):
            bad.append('headway')
    if fixed_margin < -1e-06 or maxres > 1e-06:
        bad.append('fixed_block_or_distance')
    return {'status': 'feasible_not_proven_optimal', 'objective': objective, 'bound': None, 'gap': None, 'trains': trains, 'headway_seconds': head, 'consecutive_order_links': [[t['direction'], t['id'], t['id'] + 1] for t in trains if t['id'] + 1 < sum(d['directions'][t['direction']].values())], 'Q_certificate': qcertificate, 'validation': {'passed': not bad, 'errors': bad, 'max_distance_equality_residual': maxres, 'min_fixed_block_margin_seconds': fixed_margin, 'min_active_braking_margin_seconds': brake_margin if math.isfinite(brake_margin) else None, 'scope': 'all original train counts, exact prescribed running times, integer timing, headway minimum/maximum, type successor rules, explicit ordered lambda/x, full three-phase quadratic distance/velocity equalities, all physical Q cases and (34) with both indicators conservatively active'}, 'algorithm': 'constructive feasible timetable with sufficient safety headway and exact speed profiles; moving-block overlap not exploited, no optimum claim'}

_solve_core = solve
def solve(data, time_limit=3600):
    """Run this instance with a real, per-instance wall-clock deadline."""
    global _active_deadline
    started = _wallclock.monotonic()
    _active_deadline = started + min(3600,time_limit)
    try:
        answer = _solve_core(data, time_limit=time_limit)
        if answer.get('trains'):
            answer['validation']=_validation.check_solution(data,answer)
            if not answer['validation']['passed']:answer['status']='validation_failed'
    except TimeoutError:
        answer = {"status": "time_limit_without_completed_certificate",
                  "objective": None, "reported_optimal": False,
                  "validation": {"passed": False, "reason": "No complete certificate returned"}}
    finally:
        _active_deadline = float("inf")
    answer["configured_time_limit_seconds"] = min(3600,time_limit)
    answer["elapsed_seconds_current_entry"] = _wallclock.monotonic() - started
    return answer
