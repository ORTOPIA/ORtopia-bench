"""Generate a Lean negation of the declared full-coverage obligation from a typed obstruction.
Only validated compiler output, never self-declared Lean code from a candidate, may be imported.
"""
import hashlib
from pathlib import Path
import re
import subprocess

import proof_limits
from whole import basis


def digest(data):
    return hashlib.sha256(data).hexdigest()


def gate(r, src):
    if r['strict_extension']['scope'] != 'typed-extension':
        raise ValueError('component, projection or type witness only')
    kind = r['strict_extension']['obstruction']
    n = r['extra_count']
    if type(n) is not int or not 1 <= n <= 512 or r['sense'] not in ('min','max'):
        raise ValueError('invalid arity or sense')
    args = ' '.join('u'+str(i) for i in range(n))
    witness = args.replace(' ', ', ')
    result = """import CheckedStrictExtension
import StrictExtension
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open StrictExtension
namespace FullCheck
"""
    if kind == 'pair':
        if not (r['compare_public'] and r['public_pair_obligation']):
            raise ValueError('a public graph is required')
        head = src.split('def externalInputs (p : GParam) (d : GInput p) ',1)[1].splitlines()[0]
        fields = re.split(r'\(freeArg[0-9]+ : ',head)[1:]
        if len(fields) != n:
            raise ValueError('external input arity mismatch')
        fields[-1]=fields[-1].split(' : Prop :=')[0]
        result += 'structure Extras (p : GParam) (d : GInput p) where\n'
        for i,t in enumerate(fields):
            if not t.strip().endswith(')'):
                raise ValueError('unknown binder syntax')
            field_type=re.sub(r'\bfreeArg([0-9]+)\b',r'f\1',t.strip()[:-1])
            result+=f'  f{i} : {field_type}\n'
        proj=' '.join('a.f'+str(i) for i in range(n))
        result += f"""
def actual (p : GParam) : Family (WholeReference.model p) where
  Data := fun d => Extras p d
  sense := .{r['sense']}
  legal := fun d a => externalInputs p d {proj}
  pairs := fun d a => submittedPairs p d {proj}

theorem rejected : ¬ ∀ p : GParam, Strict (actual p) := by
  intro h
  obtain ⟨p, d, hd, {witness}, ok, bad⟩ := checkedStrictExtension
  have yes := (h p).2.2 d hd ⟨{witness}⟩ ok
  exact bad (fun _ => ⟨yes.1.symm,yes.2⟩)
"""
    else:
        # For unequal observation types quantify over any complete, equivalent
        # model. Only necessary facts about its projection are imposed.
        result += """
abbrev Models := ∀ p : GParam, ModelJudge.Model (GInput p) (GPlan p) (GValue p)
def Equivalent (s : Models) := ∀ p, PlanGraph.Equivalent (WholeReference.model p) (s p)
def Preserves (s : Models) : Prop :=
  ∀ p : GParam, ∀ d : GInput p, (WholeReference.model p).accepts d →
"""
        a=f'externalInputs p d {args}'
        b=f'submittedPairs p d {args}'
        ref='PlanGraph.Reachable (s p) d'
        if kind=='domain':
            claim=f'(∃ y v, {ref} y v) → ∃ {args}, {a}'
            proof=f"""obtain ⟨p,d,hd,⟨x,hx⟩,no⟩ := checkedStrictExtension
  exact no (keep p d hd ⟨_,_,((eq p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩⟩)"""
        elif kind=='empty':
            claim=f'∀ {args}, {a} → (∃ y v, {ref} y v) → ∃ z w, {b} z w'
            proof=f"""obtain ⟨p,d,hd,⟨x,hx⟩,{witness},ok,no⟩ := checkedStrictExtension
  exact no (keep p d hd {args} ok ⟨_,_,((eq p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩⟩)"""
        elif kind=='no-value-binding':
            claim=f"""∃ {args}, {a} ∧ ∀ v,
      (∃ x, feasibleRows p d {args} x ∧ modelValue p d {args} x = v) ↔ ∃ y, {ref} y v"""
            proof=f"""obtain ⟨p,d,hd,_,no⟩ := checkedStrictExtension
  obtain ⟨{witness},ok,val⟩ := keep p d hd
  refine no ⟨{witness},ok,fun v => (val v).trans ?_⟩
  exact exists_congr fun y => ((eq p).2 d hd y v).symm"""
        elif kind=='missing-offer':
            claim=f'∀ z v, {ref} z v → ∃ {args} y w, {b} y w ∧ y.2.1 = z.offer'
            proof="""obtain ⟨p,d,hd,z,v,h,no⟩ := checkedStrictExtension
  exact no (keep p d hd z v (((eq p).2 d hd z v).mp h))"""
        elif kind=='extra-value':
            claim=f'∀ {args}, {a} → ∀ v, (∃ y, {b} y v) → ∃ z, {ref} z v'
            proof=f"""obtain ⟨p,d,hd,{witness},ok,v,h,no⟩ := checkedStrictExtension
  obtain ⟨z,hz⟩ := keep p d hd {args} ok v h
  exact no ⟨z,((eq p).2 d hd z v).mpr hz⟩"""
        else:
            raise ValueError('component-only certificate is insufficient')
        result+='    '+claim+'\n\ntheorem rejected : ¬ ∃ s : Models, Equivalent s ∧ Preserves s := by\n  rintro ⟨s,eq,keep⟩\n  '+proof+'\n'
    return result+'end FullCheck\nend\n#print axioms FullCheck.rejected\n'


def check(work, out, compiler, audit, witness):
    """Use only the just-compiled modules in this isolated check directory."""
    if witness['scope'] != 'typed-extension' or proof_limits.expired():
        return None
    try:
        module = (work / 'Parameterized.lean').read_bytes()
        proof = (work / 'CheckedStrictExtension.lean').read_bytes()
        if (digest(module) != witness['source_sha256'] or
                digest(proof) != witness['gate_sha256'] or
                audit['submission_sha256'] != witness['submission_sha256']):
            return None
        src = gate({**audit, 'strict_extension': witness}, module.decode())
        library = Path(__file__).with_name('StrictExtension.lean').read_bytes().replace(b'\r\n', b'\n')
        (work / 'StrictExtension.lean').write_bytes(library)
        with proof_limits.attempt_window(120):
            log = basis.rows.run_lean(compiler, work, ['-j1', '-o', 'StrictExtension.olean',
                                                      'StrictExtension.lean'])
            basis.rows.audit(log, re.findall(r'(?m)^#print axioms ([\w.]+)$', library.decode()))
            evidence = basis.rows.run_lean(compiler, work, ['-j1', '--stdin'], src)
            basis.rows.audit(evidence, ['FullCheck.rejected'])
        if proof_limits.expired() or 'sorryAx' in log + evidence:
            return None
        (out / 'FullCheck.lean').write_bytes(src.encode())
        (out / 'full-check.log').write_bytes((log + evidence).encode())
        return dict(scoring=False, scope='strict-family' if witness['obstruction']=='pair'
                    else 'projection-necessity', theorem='FullCheck.rejected',
                    source_sha256=digest(src.encode()), library_sha256=digest(library),
                    audit_sha256=digest((log+evidence).encode()), gate_sha256=witness['gate_sha256'])
    except (KeyError, IndexError, TypeError, OSError, ValueError, RuntimeError,
            subprocess.TimeoutExpired) as exc:
        (out / 'full-check-error.log').write_text(str(exc), encoding='utf8')
        return None
