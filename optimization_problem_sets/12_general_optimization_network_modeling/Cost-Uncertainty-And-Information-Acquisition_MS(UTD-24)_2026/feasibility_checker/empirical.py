"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    import os
    os.environ.setdefault("ORTOPIA_EMPIRICAL_DIR", str(instance.parent))
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'I013') != 'I013':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        try:
            import zstandard
        except ImportError:
            return {'passed': None, 'category': 'missing_dependency', 'reason': 'P0044 empirical coefficients require the zstandard package'}
        import hashlib
        from fractions import Fraction
        digests = {'public-model-roster.json': ('77de0b2443fdba78bd0ae8f365f7917d', 'f356b9e958f4db46125635094c99a095'), 'coefficient-layout.json': ('2a11c49c44dee435274141f017ee4d27', '558413718d936b48b196f61580b59d4d')}
        for name, digest in digests.items():
            raw = instance.with_name(name).read_bytes()
            if hashlib.sha256(raw).hexdigest() != ''.join(digest):
                return {'passed': None, 'reason': 'Wrong registered coefficient metadata'}
            model[name] = json.loads(raw)
        rows = model['coefficient-layout.json']['rows']
        selected = {decisions['probe'], *decisions['actions']}
        if not selected <= set(model['probe_and_final_model_indices']):
            raise ValueError('Unknown model ID')
        model['_costs'] = {}
        try:
            with _coefficient_source(instance, model['coefficient-layout.json']) as source:
                with zstandard.ZstdDecompressor().stream_reader(source) as reader:
                    for info in rows:
                        j = info['model_id']
                        n = info['count']
                        b = info['cost_le_bytes']
                        data = reader.read(n * (4 + b))
                        if j not in selected:
                            continue
                        if n != model['endpoint_count'] or hashlib.sha256(data).hexdigest() != info['uncompressed_sha256']:
                            return {'passed': None, 'reason': 'Wrong registered coefficient block'}
                        if j == decisions['probe']:
                            model['_signals'] = data[:4 * n]
                        if j in decisions['actions']:
                            denominator = int(info['cost_denominator'])
                            model['_costs'][j] = [Fraction(int.from_bytes(data[q:q + b], 'little'), denominator) for q in range(4 * n, len(data), b)]
                        selected.remove(j)
                        if not selected:
                            break
        except (OSError, zstandard.ZstdError) as exc:
            return {'passed': None, 'reason': 'Use --empirical-dir to supply the registered native-coefficients.bin.zst file or all seven .part0001 through .part0007 shards'}
        value = verify(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'Affine policy support and time budget over every registered endpoint', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

def verify(i, d):

    def signed_slope_bound():
        """Big M in the registered P0044 base model before data-file separation."""
        return 1498185747914555392
    import struct
    roster = i['public-model-roster.json']
    ids = set(i['probe_and_final_model_indices'])
    p = d['probe']
    a, b = d['actions']
    assert all((type(j) is int and j in ids for j in (p, a, b))) and a != b
    assert i['research_policy_capacity'] == 2
    assert d['probe_name'] == roster['names'][p]
    assert d['action_names'] == [roster['names'][j] for j in (a, b)]
    time = list(map(F, roster['reported_fold_mean_seconds']))
    assert time[p] <= F(i['default_budget_seconds'])
    for j in (a, b):
        assert j == p or time[p] + time[j] <= F(i['default_budget_seconds'])
    alpha = F(d['alpha'])
    g = F(d['g'])
    u, v = map(F, d['theta'])
    assert 0 < alpha < 1 and abs(g) <= signed_slope_bound()
    target = u + v
    assert F(d['objective']) == target
    probe = i['_signals']
    costs = i['_costs']
    N = i['endpoint_count']
    for t, (z,) in enumerate(struct.iter_unpack('<f', probe)):
        A = u + g * F(z)
        B = v - g * F(z)
        assert A >= alpha * costs[a][t] and B >= (1 - alpha) * costs[b][t]
        chosen = b if B * alpha < A * (1 - alpha) else a
        assert costs[chosen][t] <= target
    return target

def _coefficient_source(instance, layout):
    """Read one verified zstd frame from either the archived file or its seven Git shards."""
    from contextlib import contextmanager, ExitStack
    from os import environ
    from pathlib import Path
    import hashlib
    folder = Path(environ['ORTOPIA_EMPIRICAL_DIR']) if environ.get('ORTOPIA_EMPIRICAL_DIR') else instance.parent
    filename = 'native-coefficients.bin.zst'
    whole = folder / filename
    materials = [whole] if whole.is_file() else [folder / (filename + f'.part{part:04d}') for part in range(1, 8)]

    class Coefficients:

        def __init__(self, streams):
            self.streams = streams
            self.current = 0

        def read(self, size):
            if size == 0:
                return b''
            while self.current < len(self.streams):
                piece = self.streams[self.current].read(size)
                if piece:
                    return piece
                self.current += 1
            return b''

    @contextmanager
    def verified():
        with ExitStack() as context:
            streams = [context.enter_context(path.open('rb')) for path in materials]
            digest = hashlib.sha256()
            length = 0
            for source in streams:
                while True:
                    block = source.read(1024 * 1024)
                    if not block:
                        break
                    length += len(block)
                    digest.update(block)
                source.seek(0)
            if length != layout['compressed_bytes'] or digest.hexdigest() != layout['compressed_sha256']:
                raise OSError('Unrecognized coefficient data')
            yield Coefficients(streams)
    return verified()
