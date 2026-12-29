"""Kernel replay of per-input separation and explicitly scoped follow-up theorems."""
import json, re, os, subprocess
from pathlib import Path
from . import partial51
from .partial51 import digest
from .sourcebook import insist
from whole import basis

ROOT = Path(__file__).with_suffix('')
PIN = '5f42a0f198a77172c271e51c406cf3b9d7f9859a862fac9c561e3f9945cd54b7'

def catalog():
    b = (ROOT/'index.json').read_bytes()
    insist(digest(b) == PIN, 'domain evidence manifest mismatch')
    return json.loads(b)

def load(pid, modules):
    entry = catalog()[pid]
    got = {n:digest(b) for n,b in modules}
    # The compiled source, support, comparison, and gate must all match.
    insist(got == entry['modules'], 'model/goal pairing mismatch')
    bundle = []
    for item in entry['proofs']:
        name = item['name']
        path = ROOT/pid/name
        if name == 'Positive.lean':
            path = ROOT.parent/'partial51'/pid/name
        b = path.read_bytes()
        insist(digest(b) == item['hash'], 'scope proof changed: '+name)
        bundle.append((item,b))
    return entry,bundle

def replay(pid, modules, compiler, work):
    entry,bundle = load(pid, modules)
    logs = {}
    audit = {}
    for item,b in bundle:
        name = item['name']
        (work/name).write_bytes(b)
        args = ['-s','65536','-DmaxRecDepth=14000','-Dlinter.unusedVariables=false',
                '-o',Path(name).with_suffix('.olean').name,name]
        if pid == 'P0486':
            # Same isolated build, immediately following the audited toolchain port.
            home = Path(os.environ['ORTOPIA_BROWNIAN_HOME'])
            mathlib = home/'mathlib'
            binary = home/'lean-4.36.0-rc2-linux/bin/lean'
            libs = [work, mathlib/'.lake/build/lib/lean']
            libs += sorted((mathlib/'.lake/packages').glob('*/.lake/build/lib/lean'))
            res = subprocess.run([str(binary),*args], cwd=work, timeout=600,
                        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs))),
                        stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log = res.stdout.decode('utf8','replace')
            insist(res.returncode == 0, 'scope audit port failed: '+log[-540:])
        else:
            log = basis.rows.run_lean(compiler, work, args, timeout=600)
        insist((work/Path(name).with_suffix('.olean')).is_file(), 'no compiled scope theorem')
        logs[name] = digest(log.encode('utf8'))
        audit[name] = partial51._audit(log,item['names'])
    return dict(status='verified',kind=entry['kind'],prior_kind=entry['prior_kind'],
                focus=entry.get('focus'),scope=entry.get('scope'),source_equivalence_certified=False,
                manifest_sha256=PIN,axioms=audit,logs=logs,
                sources={item['name']:item['hash'] for item,_ in bundle})
