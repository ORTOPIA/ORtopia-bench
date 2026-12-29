"""Optional second Lean installation for a literal recheck of the frozen P0485 theorem."""
from pathlib import Path
import os, json, subprocess, re, tempfile, time, hashlib
from .supplement import _record, proof_limits
ROOT = Path(__file__).resolve().parent
FOLDER = ROOT / "workload"
PIN = "e9a8d1fce49b994d6eba85789ccc4ca17002566b6e568d06defcc2947ec9e373"
ORDER = ("ModelJudge","PlanGraph","SelectedModel","WholeReference","InputContract",
         "Submission","CompleteReflection","Charfun","Bridge","StrictGate")
LIVE = {"ModelJudge":ROOT.parent/"lean_equivalence/ModelJudge.lean",
        "PlanGraph":ROOT.parent/"whole/PlanGraph.lean"}
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
def digest(b):
    return hashlib.sha256(b).hexdigest()
def need(ok):
    if not ok:
        raise ValueError("P0485 source or proof verification failed")
def body(src):
    head = re.match(rb"(?:import [a-zA-Z_0-9.]+\r?\n)+",src)
    need(head)
    return src[head.end():]
def sources(work):
    raw=(FOLDER/"proof-lock.json").read_bytes()
    need(digest(raw)==PIN)
    lock=json.loads(raw)
    src={n:(FOLDER/(n+".lean")).read_bytes() for n in ORDER}
    need({n:digest(s) for n,s in src.items()}==lock["sources"])
    current={n:LIVE.get(n,work/(n+".lean")).read_bytes() for n in ORDER[:6]}
    # Changes of imports only are required by the modern Mathlib module layout.
    # Check the original import lists and the bodies independently.
    linux_hashes={
        "Submission":"c2475b16bb18c994c987a4fdda3b51aab0e0f954631ffa8c6c32125c0ccb1bda",
        "InputContract":"129283f1b8e651b615ffde172aec0829f10e2cb0eff5c532defb2bf54be28e31",
    }
    lf=lambda b:b.replace(b"\r\n",b"\n")
    for n,fresh in current.items():
        if n=="PlanGraph":
            need(digest(lf(fresh))=="c4608193d73efcbc01c61a89840c891ade29b12437b9615aaecbff704b62fa0e")
        else:
            need(digest(fresh)==lock["original"][n] or digest(lf(fresh))==linux_hashes.get(n))
            simplify=body if n in ("SelectedModel","InputContract") else lambda b:b
            need(simplify(lf(fresh))==simplify(lf(src[n])))
        if n not in ("SelectedModel","InputContract"):
            src[n]=fresh
    src["StrictGate"]+="""
theorem verifiedP0485AllFeasible :
    ¬ (∀ p : _root_.WholeReference.Parameter,
         _root_.PlanGraph.Strict.AllFeasible (_root_.WholeReference.model p) (_root_.submitted p)) :=
  fun h => _root_.verifiedP0485Difference
    (fun p => _root_.PlanGraph.Strict.allFeasible_iff.mp (h p))
#print axioms verifiedP0485AllFeasible
""".encode()
    return lock,src
def run(work,home):
    start=time.monotonic()
    lock,src=sources(work)
    ml=home/"mathlib"
    if os.name=="nt":
        binary=home/"lean-4.36.0-rc2-windows/bin/lean.exe"
        need(digest(binary.read_bytes())==lock["binary"])
    else:
        binary=home/"lean-4.36.0-rc2-linux/bin/lean"
        need(digest(binary.read_bytes())=="db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00")
    need(digest((ml/"lake-manifest.json").read_bytes())==lock["mathlib_manifest"])
    need(digest((FOLDER/"bm-inputs.json").read_bytes())==lock["bm_lock"])
    for n,h in json.loads((FOLDER/"bm-inputs.json").read_bytes()).items():
        need(digest((home/"bm"/n).read_bytes())==h)
    with tempfile.TemporaryDirectory(prefix="og485-") as t:
        tmp=Path(t)
        paths=[tmp,home/"bm/.lake/build/lib/lean",ml/".lake/build/lib/lean",
               *sorted(ml.glob(".lake/packages/*/.lake/build/lib/lean"))]
        env=dict(os.environ, LEAN_NUM_THREADS="2",LEAN_PATH=os.pathsep.join(map(str,paths)))
        def call(*cmd):
            proc=subprocess.run([str(binary),*cmd],cwd=t,env=env,stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT,timeout=proof_limits.timeout_seconds())
            msg=proc.stdout.decode("utf8",errors="replace")
            if proc.returncode!=0 or "declaration uses 'sorry'" in msg:
                raise RuntimeError("replay failed for "+cmd[-1]+" "+msg[-500:])
            return msg
        version=call("--version").strip()
        need("4.36.0-rc2" in version)
        results={}
        for n in ORDER:
            (tmp/(n+".lean")).write_bytes(src[n])
            log=call("-j2","-DmaxRecDepth=4500","-o",n+".olean",n+".lean")
            need((tmp/(n+".olean")).is_file())
            results[n]=digest(log.encode())
        names=["verifiedP0485Existence","verifiedP0485Difference","verifiedP0485AllFeasible"]
        audits={}
        for n in names:
            matches=re.findall("'"+n+r"' depends on axioms:\s*\[([^\]]*)\]",log)
            need(len(matches)==1)
            deps=sorted(set(x.strip() for x in matches[0].split(",") if x.strip()))
            need(deps and set(deps)<=ALLOWED)
            audits[n]=deps
    return dict(claim="different",criterion="PlanGraph.Equivalent",interface="default",
                toolchain=version,mathlib_revision=lock["mathlib_revision"],
                theorems=names,axioms=audits,gate_sha256=digest(src["StrictGate"]),audited=True,
                proof_lock_sha256=PIN,compiled_submission_sha256=digest(src["Submission"]),
                reference_sha256=lock["original"]["WholeReference"],module_sha256={k:digest(v) for k,v in src.items()},
                audit_sha256=results["StrictGate"],logs=results,audit=log.strip(),
                seconds=round(time.monotonic()-start,2),certifies_manuscript=False)
def attempt(work,receipt):
    home=os.environ.get("ORTOPIA_BROWNIAN_HOME")
    diag=receipt.get("submission_infeasibility",{})
    if proof_limits.timeout_seconds()<15 or not (home and receipt.get("problem")=="P0485" and receipt.get("whole")=="unknown"
            and receipt.get("stage")=="lean" and diag.get("status")=="proved"):
        return False
    phase=proof_limits.current_phase()
    try:
        proof_limits.mark_phase("independent-lean-workload")
        with proof_limits.attempt_window(min(850,proof_limits.timeout_seconds()-8)):
            check=run(work,Path(home).resolve())
        need(check["compiled_submission_sha256"]==diag["compiled_submission_sha256"])
        need(check["reference_sha256"]==diag["reference_sha256"])
        receipt["lean_4_8_whole"]=receipt["whole"]
        _record(receipt,check,"Submission")
        receipt["proof_extension"]=dict(previous_whole="unknown", attempts=[dict(check,status="proved")],
                                          index_sha256=PIN,certifies_manuscript=False)
        receipt["proof_route"]="supplemental-plan-graph-lean-4.36"
        return True
    except (OSError,RuntimeError,ValueError,KeyError,subprocess.TimeoutExpired) as e:
        receipt["independent_replay_error"]=type(e).__name__+": "+str(e)[:600]
        return False
    finally:
        proof_limits.mark_phase(phase)
