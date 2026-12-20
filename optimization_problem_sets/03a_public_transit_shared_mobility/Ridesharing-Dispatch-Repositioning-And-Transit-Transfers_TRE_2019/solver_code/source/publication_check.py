"""Verify submitted dispatch and relocation histories directly against the public instance."""
import base64
import json
import zlib
from pathlib import Path
from fractions import Fraction
from check_events43 import verify
from intensity_roots import ensure_positive_root

def supply_roots(d):
    if 'parked_fleet' in d:
        from relocation import reserved_units
        reserved_units(d)
        return d
    q=d['queue']
    q['rho_root_enclosures']=[[list(map(str,ensure_positive_root(m,q['b'],Fraction(q['eta']))))
        for m in range(1,cap+1)] for cap in d['relocation']['limits']]
    return d

def encode_trace(trace):
    data=json.dumps(trace,separators=(',',':'),allow_nan=False).encode()
    return base64.b64encode(zlib.compress(data,9)).decode('ascii')

def decode_trace(text):
    payload=base64.b64decode(text,validate=True)
    decoder=zlib.decompressobj()
    raw=decoder.decompress(payload,32000000)
    if not decoder.eof or decoder.unused_data or decoder.unconsumed_tail:
        raise ValueError('Invalid or oversized event history')
    return json.loads(raw)

def check(instance_path,solution_path):
    d=supply_roots(json.loads(Path(instance_path).read_bytes()))
    s=json.loads(Path(solution_path).read_bytes())
    if s['instance_id']!=d['instance_id'] or s['status']!='completed_source_incremental_dispatch_policy':
        raise ValueError('Unexpected policy or instance')
    if set(s['trajectories'])!={f'sign{k}_w{w}' for k in (1,-1) for w in (0,1)}:
        raise ValueError('All four printed source branches are required')
    components={}
    for sign in (1,-1):
        for w in (0,1):
            key=f'sign{sign}_w{w}'
            trace=decode_trace(s['trajectories'][key])
            if trace['sign']!=sign or trace['W_min']!=w:
                raise ValueError('Trace uses a different source branch')
            checked=verify(d,trace)
            expected={'complete':checked['completed'],'served':trace['served_original'],'ordinary':trace['scheduled_original'],
                'physical_rides':checked['rides_checked'],'trains':len(trace['train_segments']),
                'relocation_calls':len(trace['relocations']),'last_arrival':trace['maximum_completion_time'],'halt':trace['halt']}
            components[key]=[v.get('objective') for v in checked['verified_relocations']]
            if s['sources'][key]!=expected or s['objective'][key]!=components[key]:
                return dict(passed=False, category='invalid_candidate',
                            reason='Policy summary or P2 objective does not match the full event replay')
    return {'passed':True,'branches':s['sources'],'verified_components':components}

