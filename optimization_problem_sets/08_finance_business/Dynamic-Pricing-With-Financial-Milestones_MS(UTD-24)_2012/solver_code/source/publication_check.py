"""Check a submitted pricing policy, its achieved value bracket and its all-policy upper bound."""
import base64
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import zlib
from check_policy_forward import check as forward
from terminal_hjb import verify as hjb_verify

def pack(payload,kind):
    return {'format':kind,'encoding':'base64-zlib','data':base64.b64encode(zlib.compress(payload,9)).decode('ascii')}

def unpack(attachment):
    if attachment['encoding']!='base64-zlib':
        raise ValueError('Unsupported policy encoding')
    compressed=base64.b64decode(attachment['data'],validate=True)
    decoder=zlib.decompressobj()
    raw=decoder.decompress(compressed,12000000)
    if not decoder.eof or decoder.unused_data or decoder.unconsumed_tail:
        raise ValueError('Invalid or oversized policy artifact')
    return raw

def check(instance_path,solution_path):
    ip=Path(instance_path);d=json.loads(ip.read_bytes())
    s=json.loads(Path(solution_path).read_bytes());cert=s['certificate']
    if (s['status']!='certified_global_interval' or d['metadata']['instance_id']!=s['instance_id']
            or cert['input_sha256']!=hashlib.sha256(ip.read_bytes()).hexdigest()):
        raise ValueError('Incorrect instance binding or scope')
    with TemporaryDirectory() as name:
        folder=Path(name);artifact=folder/'policy.bin'
        artifact.write_bytes(unpack(s['policy']))
        if s['policy']['format']=='hjb-polynomial-json':
            checked=hjb_verify(ip,artifact)
            if checked!=cert:
                raise ValueError('HJB polynomial/reported residual disagree')
            lo,hi=checked['optimal_value_lower'],checked['optimal_value_upper']
        elif s['policy']['format']=='feedback-npz':
            dual=folder/'dual.json';dual.write_text(json.dumps(cert['additional_fluid_dual']),encoding='utf8')
            checked=forward(ip,artifact,dual)
            if checked!=cert['independent_forward_policy_check'] or checked['policy_sha256']!=cert['policy_sha256']:
                raise ValueError('Policy replay and stated certificate disagree')
            lo,hi=checked['policy_lower'],checked['global_upper']
        else:raise ValueError('Invalid pricing policy format')
    if not (Fraction(lo)==Fraction(s['objective']['lower'])<=Fraction(s['objective']['upper'])==Fraction(hi)
            and Fraction(s['absolute_gap_upper'])==Fraction(hi)-Fraction(lo)):
        raise ValueError('Invalid global value interval')
    achieved = ([checked['policy_lower'],checked['policy_upper']]
                if s['policy']['format']=='feedback-npz'
                else [checked['greedy_policy_value_lower'],checked['optimal_value_upper']])
    return {'passed':True,'verified_objective_interval':achieved,'global_lower':lo,'global_upper':hi,'absolute_gap_upper':s['absolute_gap_upper']}

