"""Replay strict negative evidence on generated, typed open models.

No score is returned here. A counterexample on an admitted extension refutes
agreement for all admissible extensions. It need not refute agreement after
a *particular* extra convention has been chosen. Coverage and feasibility
failures have their own targets, even for dissimilar decision spaces.
"""
import hashlib
import json
import re
import subprocess
from pathlib import Path

import proof_limits
from whole import basis


def digest(data):
    return hashlib.sha256(data).hexdigest()


def goal(kind, count):
    if type(count) is not int or not 1 <= count <= 512:
        raise ValueError('invalid arity')
    names = ' '.join('aux' + str(i) for i in range(count))
    exists = f'∃ {names}, externalInputs p d {names}'
    accepted = '∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ '
    feasible = '(∃ x, (WholeReference.model p).feasible d x)'
    if kind == 'pair':
        return accepted + exists + f' ∧ ¬ samePairs p d {names}'
    if kind == 'domain':
        return accepted + feasible + ' ∧ ¬ (' + exists + ')'
    if kind == 'empty':
        return accepted + feasible + ' ∧ ' + exists + f' ∧ ¬ ∃ y v, submittedPairs p d {names} y v'
    if kind == 'extra-value':
        return (accepted + exists + f' ∧ ∃ v, (∃ y, submittedPairs p d {names} y v) ∧ '
                '¬ ∃ z, PlanGraph.Reachable (WholeReference.model p) d z v')
    if kind == 'no-value-binding':
        return (accepted + feasible + f' ∧ ¬ ∃ {names}, externalInputs p d {names} ∧ '
                f'∀ v, (∃ x, feasibleRows p d {names} x ∧ modelValue p d {names} x = v) ↔ '
                '∃ y, PlanGraph.Reachable (WholeReference.model p) d y v')
    if kind == 'missing-offer':
        # The published plan exposes a tariff path. The open observation
        # carries exactly that path as its second product coordinate.
        return (accepted + '(∃ z v, PlanGraph.Reachable (WholeReference.model p) d z v ∧ '
                f'¬ ∃ {names} y w, submittedPairs p d {names} y w ∧ y.2.1 = z.offer)')
    if kind == 'component-costs':
        return (accepted + exists + ' ∧ (∀ a b : GValue p, a = b) ∧ '
                f'∃ y z, submittedPairs p d {names} y 0 ∧ submittedPairs p d {names} z 1')
    if kind == 'component-schedule':
        return (accepted + '∃ w a b y, externalInputs p d (p.extraSlots+1) w a b ∧ '
                'RenewalMaintenance.midOK d w y ∧ '
                '¬ ∃ v, submittedPairs p d (p.extraSlots+1) w a b y v')
    if kind == 'observation-type':
        policy = '((ℝ → ℕ → ℕ → ℝ × ℕ × ℕ) × (ℝ → (ℕ → ℕ → ℕ → ℝ) → ℕ → ℕ × ℕ))'
        return (f'∀ p : GParam, ∀ encode : {policy} → GPlan p, ∀ decode : GPlan p → {policy}, '
                '¬ Function.LeftInverse decode encode')
    raise ValueError('unknown obligation')


def certify(work, out, compiler, audit):
    """Use local, pinned lemmas. The input supplies neither code nor a verdict."""
    pid = audit['problem']
    if not isinstance(pid, str) or not re.fullmatch(r'P[0-9]{4}', pid):
        return None
    directory = Path(__file__).with_name('strict_extensions')
    try:
        spec = json.loads((directory / 'index.json').read_bytes()).get(pid)
        if not spec or proof_limits.expired():
            return None
        for field in ('submission_sha256', 'source_sha256', 'extra_count', 'reference_modules'):
            if audit[field] != spec[field]:
                return None
        if spec['kind'] == 'pair' and not audit['public_pair_obligation']:
            return None
        if digest((work / 'Parameterized.lean').read_bytes()) != spec['source_sha256']:
            return None
        for name, pin in spec['reference_modules'].items():
            if digest((work / name).read_bytes()) != pin:
                return None
        body = (directory / (pid + '.lean')).read_bytes().replace(b'\r\n', b'\n')
        if digest(body) != spec['proof_sha256']:
            return None
        target = goal(spec['kind'], spec['extra_count'])
        source = body.decode() + '\ntheorem checkedStrictExtension :\n  ' + target
        source += ' := extensionWitness\n#print axioms checkedStrictExtension\n'
        names = re.findall(r'(?m)^#print axioms ([\w.]+)$', source)
        with proof_limits.attempt_window(240):
            (work / 'CheckedStrictExtension.lean').write_bytes(source.encode())
            log = basis.rows.run_lean(compiler, work, ['-j1', '-o', 'CheckedStrictExtension.olean',
                                                       'CheckedStrictExtension.lean'])
            if 'sorryAx' in log or "declaration uses 'sorry'" in log:
                return None
            basis.rows.audit(log, names)
        if proof_limits.expired():
            return None
        (out / 'CheckedStrictExtension.lean').write_bytes(source.encode())
        (out / 'strict-extension.log').write_bytes(log.encode())
        return dict(scoring=False, scope=spec['scope'], obstruction=spec['kind'],
                    theorem='checkedStrictExtension', target=target, theorems=names,
                    gate_sha256=digest(source.encode()), audit_sha256=digest(log.encode()),
                    proof_sha256=spec['proof_sha256'], source_sha256=spec['source_sha256'],
                    submission_sha256=spec['submission_sha256'], reference_modules=spec['reference_modules'])
    except (KeyError, OSError, TypeError, ValueError, RuntimeError, subprocess.TimeoutExpired) as exc:
        (out / 'extension-error.log').write_text(str(exc), encoding='utf-8')
        return None
