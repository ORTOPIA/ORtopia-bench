"""Replay formal model comparisons under explicit manuscript interpretations.

Never inherit a verdict by problem number. Require the exact paired source,
review, formal goals, reference, support modules and audited kernel proof.
A reviewed interpretation is separate from a public-interface judgement.
"""
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import proof_limits
from whole import basis
from . import partial51, sourcebook, finite5, domain51
from .partial51 import digest
from .sourcebook import insist

HERE = Path(__file__).resolve().parent
ROOT = HERE / 'strict51'
PIN = "0e63c9cb636af6e7b2a5df2a126407f1fab25b6177fec92d87c3e0532acf3d69"


ADDITIONAL = {
    'Delay.lean': ['Delayed468.reachable', 'Delayed468.positive', 'Delayed468.fromWithin',
                   'strictNoOptimal468', 'executableNoOptimal468'],
    'MainWitness.lean': ['Main508.rows', 'Main508.point', 'Main508.deviation',
                         'Main508.primaryDifference'],
    'FullRecords.lean': ['Record526.derives', 'Record526.redundant', 'Record526.fullStrict',
                         'Record526.fullNamed'],
    'RecordGate.lean': ['Record526.originalBorel', 'Record526.referenceBorel',
                        'Record526.policyIff', 'Record526.anySubdomain', 'checkedFullContract526'],
}


def read(path, expected):
    b = path.read_bytes()
    insist(digest(b) == expected, "changed comparison file " + path.name)
    return b


def registry():
    return json.loads(read(ROOT / 'index.json', PIN))


def mapping(pid, original, operators, entry):
    base = os.environ.get('ORTOPIA_STRICT_MAPPINGS')
    path = Path(base) / (pid + '.json') if base else ROOT / pid / 'mapping.json'
    review = sourcebook.unpack(read(path, entry['review_sha256']))
    insist(entry['assessment'] == review['status'] in ('valid', 'scope', 'gap'), 'review mismatch')
    insist(review['rows'] == entry['rows'] and review['rows']
           and set(review['rows']) <= {f['id'] for f in original['formulas']}, 'row mismatch')
    for k, names in [('operators', operators), ('symbols', [x['id'] for x in original['symbols']])]:
        insist(set(review[k]) == set(names) and len(names) == len(set(names)), k + ' mismatch')
        insist(all(re.fullmatch('[PDWHU] .+', v, re.S) for v in review[k].values()), 'bad mapping')
    return review


def inputs(pid, raw, idx, entry):
    old = partial51.registry()
    prev = old['entries'][pid]
    insist(digest(raw) == entry['original'] == prev['original_sha256'], 'different manuscript')
    insist(prev['refs'][-1]['sha256'] == entry['reference'], 'different reference')
    orig = sourcebook.unpack(raw)
    parametric = orig['version'] == 'structured-math-1'
    shared = {Path(n).name: read(HERE / n, h) for n, h in idx['shared'].items()}
    operators = {}
    if parametric:
        table = sourcebook.unpack(read(HERE / 'source_models.json', sourcebook.PIN))[pid]
        trans = sourcebook.unpack(read(sourcebook.transcription_root() /
                                       (pid + '.json'), table['sha256']))
        code, _, meta = sourcebook.compile_sheet(raw, trans)
        operators = trans['operators']
        insist(digest(code) == table['lean'] and meta['dictionary_sha256'] == table['dictionary'],
               'mismatched source AST')
    else:
        insist(orig['version'] == 'formula-meaning-1', 'unknown manuscript schema')
        code = finite5.compile_model(pid, raw)[0].encode()
    review = mapping(pid, orig, operators, entry)
    paired = [(n, read(ROOT / pid / n, h)) for n, h in entry['files'].items()]
    bundle = dict(paired)
    target = bundle['target.txt'].decode().strip()
    insist(target.count('PlanGraph.Strict.AllFeasible') == 1 and '→' not in target.replace('Fixed505.Primitive Ω → Strict505.Contract','') and '↔' not in target,
           'not a direct plan/value goal')
    insist(entry['claim'] == ('different' if '¬' in target else 'equivalent'), 'polarity mismatch')
    modules = [partial51._load(item) for item in old['core'] + prev['refs']]
    if parametric:
        modules.append(('SourceKernel.lean', shared['SourceKernel.lean']))
    modules.append(('Source.lean', code))
    if parametric:
        modules.append(('Bound.lean', shared['Bound.lean']))
        if pid != 'P0486':
            modules.append(('Link.lean', shared['Link.lean']))
    # Some supplementary fragments have colliding private names.
    fragments = prev['proofs'] if pid == 'P0468' else prev['proofs'][:1]
    modules.extend(partial51._load(item) for item in fragments)
    if pid != 'P0486':
        gate = bundle['Gate.lean'].decode()
        insist('theorem checkedBridge : '+target+' := strictResult' in gate, 'wrong theorem type')
        modules += [('Bridge.lean', bundle['Bridge.lean']), ('Gate.lean', bundle['Gate.lean'])]
        for n, b in paired:
            if n.endswith('.lean') and n not in ('Bridge.lean', 'Gate.lean'):
                insist(n in ADDITIONAL, 'unregistered supplementary theorem')
                modules.append((n, b))
    insist(len(modules) == len(dict(modules)), 'duplicate module')
    return modules, review, target


def run(pid, raw, lean, modules, entry, work):
    for n, b in modules:
        (work / n).write_bytes(b)
    if pid == 'P0486':
        # Only the pinned adapter and the audited 4.36 mathlib tree may port the frozen 4.8 sources.
        original = work / 'original.json'
        original.write_bytes(raw)
        tool = ROOT / pid / 'build.py'
        read(tool, entry['files']['build.py'])
        lib = Path(os.environ['ORTOPIA_BROWNIAN_HOME']) / 'mathlib'
        result = subprocess.run([os.sys.executable, '-IB', str(tool), str(work),
                                 str(work), str(lib), '--original', str(original)],
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=1800)
        insist(result.returncode == 0, result.stdout.decode(errors='replace')[-1400:])
        audit = json.loads(result.stdout)
        insist(audit['status'] == 'verified' and audit['claim'] == entry['claim']
               and audit['original_sha256'] == digest(raw) and audit['original_rehashed']
               and audit['target_sha256'] == entry['files']['target.txt'], 'port audit failed')
        ported = Path(audit.pop('work')).resolve()
        insist(ported.parent == work.resolve(), 'unexpected toolchain workspace')
        audit['scope_review'] = domain51.replay(pid, modules, None, ported)
        return audit
    compiler = lean if isinstance(lean, basis.rows.LeanWithImports) else basis.with_mathlib(lean)
    logs, axioms = {}, {}
    for name, _ in modules:
        args = ['-s', '65536', '-Dlinter.unusedVariables=false', '-DmaxRecDepth=14000',
                '-o', str(Path(name).with_suffix('.olean')), name]
        log = basis.rows.run_lean(compiler, work, args, timeout=700)
        logs[name] = digest(log.encode())
        if name == 'Link.lean':
            axioms.update(partial51._audit(log, ['Manuscript.join', 'Manuscript.conservative',
                                                'Manuscript.lift', 'Manuscript.original']))
        if name == 'Bridge.lean':
            axioms.update(partial51._audit(log, ['strictResult']))
        if name in ADDITIONAL:
            axioms.update(partial51._audit(log, ADDITIONAL[name]))
        if name == 'Gate.lean':
            names = ['checkedBridge'] + (['checkedExecutable'] if entry['checked_executable'] else [])
            axioms.update(partial51._audit(log, names))
    insist('checkedBridge' in axioms, 'no type gate')
    return dict(logs=logs, axioms=axioms,
                scope_review=domain51.replay(pid, modules, compiler, work))


def apply(pid, raw, lean, receipt, timeout=3600):
    part = receipt.get('partial_check', {})
    src = receipt.get('source_model', receipt.get('finite_check', {}))
    if (receipt.get('problem') != pid or part.get('status') != 'proved' or not part.get('audited')
            or src.get('status') != 'compiled' or part.get('original_sha256') != digest(raw)):
        return
    a = dict(problem=pid, status='unverified', scoring=False, original_sha256=digest(raw),
             submission_sha256=receipt['submission_sha256'], graph='not-graded',
             registry_sha256=PIN, natural_language_equivalence_proved=False)
    receipt['strict51_check'] = a
    prior = proof_limits.current_phase()
    try:
        idx = registry()
        entry = idx['entries'][pid]
        insist(part.get('reference_sha256') == entry['reference'], 'unpaired fragment')
        insist(lean and timeout > 0 and not proof_limits.expired(), 'Lean unavailable or timed out')
        proof_limits.mark_phase('whole-manuscript-comparison')
        with proof_limits.attempt_window(timeout), TemporaryDirectory(prefix='ortopia-strict-') as tmp:
            modules, mapping_info, target = inputs(pid, raw, idx, entry)
            evidence = run(pid, raw, lean, modules, entry, Path(tmp))
        a.update(status='verified', audited=True, assessment=entry['assessment'],
                 method=entry['method'], reference_sha256=entry['reference'], goal=target,
                 review_sha256=entry['review_sha256'], evidence=evidence,
                 modules={n:digest(b) for n, b in modules}, interpreted_graph=entry['claim'],
                 mapping_counts={k:dict(Counter(s[0] for s in mapping_info[k].values()))
                                 for k in ('operators', 'symbols')},
                 mapping={k:mapping_info[k] for k in ('rows','projection','input','objective',
                                                       'reason','remedy')})
        if entry['assessment'] == 'valid':
            a['graph'] = entry['claim']
    except (OSError, ValueError, KeyError, TypeError, RuntimeError, IndexError, RecursionError,
            subprocess.SubprocessError) as ex:
        a.update(status='unverified', detail=str(ex)[:1700])
    finally:
        proof_limits.mark_phase(prior)
