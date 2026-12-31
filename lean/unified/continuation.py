"""Additional kernel-checked proofs. Only pinned, installed sources are tried.
No verdict, witness or tactic is ever supplied by a submission or old receipt.
"""
from functools import lru_cache
import json, re, subprocess
from .supplement import digest, basis, proof_limits, _record
from pathlib import Path
ROOT = Path(__file__).resolve().parent / "continuation"
PIN = "4168f58d87f1808a1664eaee1051b990fff3366ee3c28d9c438455743e780f34"
G='∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)'
P='∀ p : _root_.Contract.Parameter, _root_.PlanGraph.Equivalent (_root_.Contract.asModel p (_root_.Reference.model p)) (_root_.Contract.asModel p (_root_.Candidate.model p))'
V='∀ n : Nat, _root_.PlanGraph.Equivalent (_root_.AllocationVariants.model .RULE n) (_root_.submitted n)'
def clean(s):
 s=s.strip().lstrip('\ufeff').strip()
 if s.startswith(chr(96)*3):s=s.split('\n',1)[-1].rsplit(chr(96)*3,1)[0].strip()
 return s
def gate(s,kind):
 s=clean(s)
 if len(s.encode())>210000:raise ValueError('proof size')
 stripped=re.sub(r'/\-.*?\-/|--[^\n]*','',s,flags=re.S)
 illegal=r'\b(?:axiom|unsafe|sorry|admit|native_decide|sorryAx|implemented_by|extern|run_tac|run_cmd|elab|macro|syntax|initialize|opaque|meta|partial|set_config|deriving|IO|unsafeCast|declarationName|add_decl_doc|register_option|set_option\s+debug|include_str|evalLean|of_decide_eq_true)\b|#(?!print\s+axioms\b|check\b)|\@\[(?:extern|implemented_by)'
 allowed='elab "expandHidden " n:ident : tactic => do\n  let nm := Lean.Name.num `_private.WholeReference 0 ++ n.getId\n  Lean.Elab.Tactic.deltaTarget #[nm]'
 # Two literal, reviewed term elaborators read only the original private
 # constants in the route-chain reference. No declaration is introduced.
 aliases = ('elab "origChain" : term => pure (Lean.mkConst (Lean.Name.num `_private.WholeReference 0 ++ `WholeReference.chain))',
            'elab "origDist" : term => pure (Lean.mkConst (Lean.Name.num `_private.WholeReference 0 ++ `WholeReference.tripDistance))')
 checked=stripped.replace(allowed,'')
 for fixed in aliases:
  checked=checked.replace(fixed,'')
 hit=re.search(illegal,checked)
 if hit:raise ValueError('forbidden token '+hit[0])
 if re.search(r'(?m)^\s*(?:namespace\s+(?:PlanGraph|WholeReference|Contract|Candidate|Reference|ModelJudge|Submission|Pilot|Lean|ModelAST)\b|def\s+(?:submitted|verified|ortopiaRoundTwo)\b|(?:theorem|lemma)\s+ortopiaRoundTwo)',stripped):raise ValueError('reserved name')
 for imp in re.findall(r'(?m)^\s*import[ \t]+([^ \t\n]+)',stripped):
  if not re.fullmatch(r'Mathlib(?:\.\w+)+|Submission|Predicates|PlanGraph|GraphTransfer|Pilot|WholeReference|Reference|Candidate|Probe|ModelJudge|AuditCore|ArchiveReference|AllocationVariants|Reformulation|Contract',imp):
   raise ValueError('unapproved import '+imp)
 expected=['verified'] if kind!='variant' else ['verifiedDivisible','verifiedWholeUnits']
 claims={}
 parts=[]
 for name in expected:
  mo=re.search(r'(?m)^\s*(?:theorem|lemma)\s+'+name+r'\s*:\s*(¬|Not\b)?',s)
  if not mo:raise ValueError('missing top-level theorem '+name+' : ∀ ... or ¬ (∀ ...)')
  goal=(P if kind=='pilot' else V.replace('RULE','divisible' if name=='verifiedDivisible' else 'wholeUnits') if kind=='variant' else G)
  neg=bool(mo[1])
  if neg:goal='¬ ('+goal+')'
  claims[name]='different' if neg else 'equivalent'
  strict=goal.replace('_root_.PlanGraph.Equivalent', '_root_.PlanGraph.Strict.AllFeasible')
  bridge=('fun h => _root_.'+name+' (fun p => _root_.PlanGraph.Strict.allFeasible_iff.mp (h p))'
          if neg else 'fun p => _root_.PlanGraph.Strict.allFeasible_iff.mpr (_root_.'+name+' p)')
  parts.append('theorem ortopiaAllFeasible'+name+' : '+strict+' := '+bridge+'\n#print axioms ortopiaAllFeasible'+name)
  parts.append('theorem ortopiaRoundTwo'+name+' : '+goal+' := _root_.'+name+'\n#print axioms ortopiaRoundTwo'+name)
 return s+'\n'+'\n'.join(parts)+'\n',claims
def audit(log,claims):
 if 'sorryAx' in log or "uses 'sorry'"in log:raise ValueError('untrusted proof')
 for name in claims:
  matches=re.findall(r"'ortopiaRoundTwo"+name+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log)
  if len(matches)!=1 or {i.strip()for i in matches[0].split(',') if i.strip()}-{'propext','Classical.choice','Quot.sound'}:raise ValueError('missing or nonstandard axiom audit for '+name)

@lru_cache(maxsize=1)
def index():
    data = (ROOT / "index.json").read_bytes()
    if digest(data) != PIN:
        raise ValueError("altered proof registry")
    return json.loads(data)

def bind(work, compiler, entry, interface, seconds, *, retries=None):
    kind = entry["kind"]
    module = {"pilot":"Candidate","formula":"Predicates"}.get(kind, "Submission")
    ref = {"pilot":"Reference","variant":"AllocationVariants"}.get(kind, "WholeReference")
    data = (ROOT / entry["file"]).read_bytes()
    if digest(data) != entry["sha256"]:
        raise ValueError("altered proof")
    original = data.decode("utf8")
    body, claims = gate(original, kind)
    names = [prefix + n for n in claims for prefix in ("ortopiaRoundTwo", "ortopiaAllFeasible")]
    if not isinstance(compiler, basis.rows.LeanWithImports):
        compiler = basis.with_mathlib(compiler)
    def checked(source):
        log = basis.rows.run_lean(compiler, work, ["-Dlinter.unusedVariables=false", "-DmaxRecDepth=4500", "--stdin"], source)
        audit(log, claims)
        basis.rows.audit(log, names)
        return log

    with proof_limits.attempt_window(seconds):
        try:
            log = checked(body)
        except ValueError as exc:
            if kind != "whole" or retries is None or "error:" not in str(exc):
                raise
            from .continuation_retry import alternatives
            submission = (work / "Submission.lean").read_text(encoding="utf8")
            for method, source in alternatives(original, submission, str(exc)):
                if proof_limits.expired() or proof_limits.timeout_seconds() < 10:
                    raise
                item = dict(method=method, original_error=str(exc)[:900],
                            original_gate_sha256=digest(body.encode()))
                retries.append(item)
                try:
                    candidate, target = gate(source, kind)
                    if target != claims:
                        raise ValueError("retry changed graph claim")
                    item["gate_sha256"] = digest(candidate.encode())
                    with proof_limits.attempt_window(min(65, proof_limits.timeout_seconds() - 3)):
                        log = checked(candidate)
                except (ValueError, subprocess.TimeoutExpired) as failure:
                    item.update(status="inapplicable", detail=type(failure).__name__ + ": " + str(failure)[:900])
                    continue
                item.update(status="proved", audit_sha256=digest(log.encode()))
                body = candidate
                break
            else:
                raise
    claim = next(iter(claims.values())) if len(set(claims.values())) == 1 else "convention-dependent"
    return dict(criterion="PlanGraph.Equivalent", claim=claim, claims=claims,
                source=module, interface=interface, theorems=names, audited=True,
                proof_module=entry["file"], module_sha256=entry["sha256"], gate_sha256=digest(body.encode()),
                audit_sha256=digest(log.encode()), compiled_submission_sha256=digest((work/(module+".lean")).read_bytes()),
                reference_sha256=digest((work/(ref+".lean")).read_bytes()))

def apply(pid, work, compiler, receipt, *, kind, interface="default", registry=None):
    if receipt.get("stage") != "lean" or receipt.get("whole") != "unknown" or receipt.get("problem") != pid:
        return False
    if kind == "Predicates" and receipt.get("arithmetic_domain",{}).get("status") != "proved":
        return False
    prior = proof_limits.current_phase()
    try:
        entry = (registry if registry is not None else index()).get(pid)
        target = {"Candidate":"pilot","Predicates":"formula","Submission":"whole","AllocationVariants":"variant"}[kind]
        if not entry or entry["kind"] != target or entry["interface"] != interface:
            return False
        if bool(receipt.get("variants")) != (target == "variant"):
            return False
        if proof_limits.expired() or proof_limits.timeout_seconds() < 12:
            return False
        proof_limits.mark_phase("additional-graph-proof")
        attempts = []
        try:
            proof = bind(work, compiler, entry, interface, min(200,proof_limits.timeout_seconds()-6),
                         retries=attempts)
        finally:
            if attempts:
                receipt["additional_proof_retries"] = attempts
        if attempts:
            proof["adaptation"] = attempts[-1]["method"]
        if target == "variant":
            values = {k:proof["claims"][n] for k,n in (("divisible","verifiedDivisible"),("wholeUnits","verifiedWholeUnits"))}
            if set(receipt["variants"]) != set(values) or any(receipt["variants"][k] not in ("unknown",v) for k,v in values.items()):
                return False
            receipt["variants"] = values
            if proof["claim"] == "convention-dependent":
                receipt.update(whole=proof["claim"], proof_route="supplemental-plan-graph", certificate="conditional-variant-proofs",
                    strict_check=dict(proof,status=proof["claim"],scope="reference-only"))
        _record(receipt, proof, kind)
        if target == "pilot" and proof["claim"] == "different":
            receipt["nonarithmetic_counterexample"] = dict(receipt["strict_check"], scope="operator-dictionary")
        receipt["proof_extension"] = dict(previous_whole="unknown", attempts=[dict(proof,status="proved")],
                                           index_sha256=PIN, certifies_manuscript=False)
        return True
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.TimeoutExpired) as exc:
        receipt["additional_proof_error"] = type(exc).__name__ + ": " + str(exc)[:900]
        return False
    finally:
        proof_limits.mark_phase(prior)
