"""Supplementary local lemmas, never an input to the verdict selectors."""
from pathlib import Path
from contextvars import ContextVar
import hashlib, json, re, tempfile, subprocess
import proof_limits
from whole import basis

submission_id = ContextVar("submission_id", default=None)
ROOT = Path(__file__).with_name("scope_notes")
PIN = "805fa238f1fe45821a62688a8188b19c1bd87253f5f5bf6187306adafd4fc580"

def digest(data):
    return hashlib.sha256(data).hexdigest()

def inspect(pid, work, compiler, receipt):
    if submission_id.get() is None or receipt.get('stage') != 'lean':
        return
    prior = proof_limits.current_phase()
    try:
        raw = (ROOT/'index.json').read_bytes()
        if digest(raw) != PIN:
            raise ValueError('Invalid scope-note index')
        group = json.loads(raw).get(pid)
        if not group or group['submission'] != submission_id.get() or proof_limits.timeout_seconds() <= 15:
            return
        if not isinstance(compiler,basis.rows.LeanWithImports):
            compiler=basis.with_mathlib(compiler)
        # Local imports such as Bound, Curve and Policy only live in this clean subdirectory.
        compiler=basis.rows.LeanWithImports(compiler.executable,(work,*compiler.libraries))
        proof_limits.mark_phase('supplemental-scope-audit')
        modules=[]
        with proof_limits.attempt_window(min(240,proof_limits.timeout_seconds()-10)), tempfile.TemporaryDirectory(prefix='scope-') as tmp:
            target=Path(tmp)
            for item in group['modules']:
                f=ROOT/pid/item['file']
                data=f.read_bytes()
                if digest(data)!=item['sha256']:
                    raise ValueError('Scope-note hash mismatch')
                source = data.decode('utf-8')
                (target/f.name).write_bytes(data)
                args=['-Dlinter.unusedVariables=false','-DmaxRecDepth=5500','-o',f.stem+'.olean',f.name]
                log=basis.rows.run_lean(compiler,target,args)
                if 'sorryAx' in log or 'uses \u0027sorry\u0027' in log:
                    raise ValueError('untrusted proof')
                basis.rows.audit(log,item['theorems'])
                modules.append(dict(item,audit_sha256=digest(log.encode())))
        receipt['scope_audit']=dict(status='proved',scope=group['scope'],modules=modules,
            compiled_submission_sha256=digest((work/'Submission.lean').read_bytes()),
            reference_sha256=digest((work/'WholeReference.lean').read_bytes()),
            submission_sha256=submission_id.get(),scoring=False,certifies_manuscript=False)
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired, KeyError) as ex:
        receipt['scope_audit']=dict(status='not-proved',detail=str(ex)[:750],scoring=False)
    finally:
        proof_limits.mark_phase(prior)
