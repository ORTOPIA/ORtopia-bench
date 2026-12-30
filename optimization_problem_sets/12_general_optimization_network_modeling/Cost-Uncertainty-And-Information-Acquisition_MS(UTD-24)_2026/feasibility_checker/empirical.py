"""Original-domain verifier. This file is self-contained for the registered instance."""
from pathlib import Path
import json,math,hashlib
from decimal import Decimal
from fractions import Fraction as F
def require(c, reason):
    if not c:raise ValueError(reason)
def real(v):
    require(type(v) in (int,float,Decimal,str,F),'expected a finite decimal or rational')
    return F(str(v))
def binary(v):
    require(type(v) is int and v in (0,1),'binary domain')
    return v
def check(pid,instance,solution,scratch):
    if not __debug__:return {'passed':None,'category':'check_error','reason':'Python assertions disabled'}
    try:
        instance=Path(instance);solution=Path(solution)
        require(pid=='P0044','wrong model')
        data=instance.read_bytes()
        require(hashlib.sha256(data).hexdigest()=='16a24250baeef7569ba5a24834dbb7129a87a0541eb52bc698260d57cf2e0ac0','registered instance digest')
        obj=json.loads(data,parse_float=Decimal)
        pkt=json.loads(solution.read_bytes(),parse_float=Decimal)
        require(pkt.get('problem_id',pid)==pid and pkt.get('instance_id','I013')=='I013','instance binding')
        if 'instance_sha256' in pkt:require(pkt['instance_sha256']=='16a24250baeef7569ba5a24834dbb7129a87a0541eb52bc698260d57cf2e0ac0','wrong candidate input')
        value,detail=evaluate(obj,pkt['decisions'],instance.parent,solution.parent)
        cost=float(value)
        require(math.isfinite(cost),'objective not finite')
        return dict(passed=True,category='verified',value=cost,score_text=str(value),details=detail,optimality_checked=False)
    except FileNotFoundError as e:return dict(passed=None,category='missing_artifact',reason=str(e)[:240])
    except (AssertionError,ValueError,TypeError,KeyError,IndexError,ArithmeticError,AttributeError,OverflowError,StopIteration) as e:
        return dict(passed=False,category='invalid_candidate',reason=str(e)[:300] or 'constraint violation')

import struct,zstandard
def data(x,images,d):
    digests = {'public-model-roster.json': '77de0b2443fdba78bd0ae8f365f7917df356b9e958f4db46125635094c99a095','coefficient-layout.json':'2a11c49c44dee435274141f017ee4d27558413718d936b48b196f61580b59d4d'}
    files={}
    for name,digest in digests.items():
        raw=(images/name).read_bytes()
        if hashlib.sha256(raw).hexdigest()!=digest:raise FileNotFoundError(name)
        files[name]=json.loads(raw)
    ids=set(x['probe_and_final_model_indices'])
    r=files['public-model-roster.json']
    p=d.get('probe')
    a,b=d['actions']
    chosen=[a,b]+([] if p is None else [p])
    require(x['research_policy_capacity']==2 and all(type(j)is int and j in ids for j in chosen),'unknown model identifier')
    if 'action_names'in d:require(d['action_names']==[r['names'][j] for j in [a,b]],'action names')
    if 'probe_name'in d:require(d['probe_name']==(None if p is None else r['names'][p]),'probe name')
    times=list(map(real,r['reported_fold_mean_seconds']))
    for j in (a,b):
        require(times[j]+(0 if p is None or p==j else times[p])<=real(x['default_budget_seconds']),'runtime in each policy including inactive alternatives')
    z=None;n=x['endpoint_count']
    layout=files['coefficient-layout.json']
    selected=set(chosen);costs={}
    try:
        with _coefficient_source(images/'instance.json',layout) as source,zstandard.ZstdDecompressor().stream_reader(source) as reader:
            for info in layout['rows']:
                j=info['model_id'];w=info['cost_le_bytes']
                chunk=reader.read(info['count']*(4+w))
                if j not in selected:continue
                if n!=info['count'] or hashlib.sha256(chunk).hexdigest()!=info['uncompressed_sha256']:raise FileNotFoundError('registered coefficient block')
                if j==p:z=[F(f) for (f,) in struct.iter_unpack('<f',chunk[:4*n])]
                if j in (a,b):
                    den=int(info['cost_denominator'])
                    costs[j]=[F(int.from_bytes(chunk[q:q+w],'little'),den) for q in range(4*n,len(chunk),w)]
                selected.remove(j)
                if not selected:break
    except (OSError,zstandard.ZstdError) as e:raise FileNotFoundError('registered coefficients unavailable') from e
    if selected:raise FileNotFoundError('missing alternative')
    return ([0]*n if p is None else z),costs[a],costs[b]
def evaluate(x,d,images,folder):
    require(set(d)<={'probe','actions','probe_name','action_names','alpha','theta','g','slopes','theta_probe','objective'},'unknown decision field')
    a=real(d['alpha'])
    require(0<=a<=1,'simplex including endpoints')
    if 'slopes'in d:
        require('g' not in d,'ambiguous slopes')
        g,h=map(real,d['slopes'])
    else:g=real(d.get('g',0));h=-g
    require(max(abs(g),abs(h))<=1498185747914555392,'registered big M')
    if d.get('probe') is None:require(g==h==0,'unobserved coordinates have zero barred slopes')
    u,v=map(real,d['theta']);w=real(d.get('theta_probe',0))
    score=w+u+v
    if 'objective'in d:require(real(d['objective'])==score,'objective mismatch')
    Z,A,B=data(x,images,d)
    # Exact dual over the endpoint simplex. Each nonnegative surplus
    # is the multiplier of the corresponding simplex nonnegativity row.
    for z,c,e in zip(Z,A,B):
        require(w>=(g+h)*z,'first support')
        require(u+g*z>=a*c,'action 1 support')
        require(v+h*z>=(1-a)*e,'action 2 support')
    return score,dict(endpoints=len(Z),K=2,probed=d.get('probe') is not None,alpha=str(a),slopes=[str(g),str(h)])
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
