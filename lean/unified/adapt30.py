"""Apply mathematics from the independent proof library to the current model."""

import re, json, hashlib, os, time, tempfile, subprocess
from pathlib import Path
from functools import lru_cache

import proof_limits
from whole import basis
from . import fixed_transfer, library
from .late_adapter import _read


@lru_cache(maxsize=1)
def plans():
    index = {}
    for pid, items in fixed_transfer.routes().items():
        for item in items:
            path = library.ROOT / "late" / item["round"] / pid / "plan.json"
            spec = json.loads(_read(path, item["plan_sha256"]))
            if spec["modules"] != ["Search.lean"]:
                continue
            names = spec["targets"]["Search.lean"]
            if names != item["targets"] or not names:
                raise ValueError("Unexpected proof targets")
            index[pid, item["round"]] = (spec["hashes"]["Search.lean"], tuple(names))
    return index


def _module(pid, rd):
    return "Prior" + pid + rd


def archive_source(pid, rd):
    """Use a new namespace even when a calculation defines an older model."""
    sha, names = plans()[pid, rd]
    path = library.ROOT / "late" / rd / pid / "Search.lean"
    data = _read(path, sha).decode("utf-8-sig")
    if re.search(
        r"(?m)^\s*(?:axiom|sorry|admit|unsafe)\b|sorryAx|native_decide|#eval|run_cmd|_root_\.", data
    ):
        raise ValueError("Unexpected operation in source")
    m = _module(pid, rd)
    end = list(re.finditer(r"(?m)^import[ \t]+.*$", data))[-1].end()
    namespace = m + "Proof"
    return data[:end] + "\nnamespace " + namespace + "\n" + data[end:] + "\n", [
        namespace + "." + n for n in names
    ]


def instructions(pid, rd, rows):
    module = _module(pid, rd)
    _, refs = archive_source(pid, rd)
    cmds = [f"import {module}", "import AdaptRules", "set_option maxRecDepth 8192"]
    rules = []
    for j, ref in enumerate(refs):
        base = "Rule30x" + str(j)
        row = rows[j]
        if row["lemma"] != ref:
            raise ValueError("Reordered source lemmas")
        if row.get("generalized"):
            op = row["generalized"]
            cmds.append(f"generalize_proof {ref} as {base} varying {op}")
            rules.append(base + "Free")
        else:
            cmds.append(f"adapt_proof {ref} as {base}")
        rules.append(base)
        rules.extend(base + "Part" + str(i + 1) for i in range(row["parts"]))
    cmds.extend(
        ["seal_rules AuditBundle30 using " + ", ".join(rules), "#print axioms AuditBundle30"]
    )
    return "\n".join(cmds) + "\n", rules


def parse_derived(output):
    found = []
    for line in output.splitlines():
        if not line.startswith("R30RULE "):
            continue
        _, name, rule, arity, kind, count, gen = line.split()
        if rule != "Rule30x" + str(len(found)):
            raise ValueError("Incomplete rule catalog")
        found.append(
            dict(
                lemma=name,
                binders=int(arity),
                kind=kind,
                parts=int(count),
                generalized=None if gen == "[anonymous]" else gen,
            )
        )
    return found


def _maps(gold, candidate):
    value = f"({gold} p).value d x"
    plan = f"({gold} p).observe d x"
    left = [
        "x",
        "(x,x)",
        "(false,x,x)",
        "(x,())",
        "((),x)",
        "(x,0)",
        "(0,x)",
        f"(x,{value})",
        f"({value},x)",
        f"(x,{plan})",
        f"({plan},x)",
        "(x,(x,()))",
        "(x.2,x.1)",
        "(x.1,x.2.1,x.2.2)",
        f"(x,{value},{value})",
    ]
    right = [
        "x",
        "x.1",
        "x.2",
        "x.2.1",
        "x.2.2",
        "x.1.1",
        "x.1.2",
        "(x.2,x.1)",
        f"({candidate} p).observe d x",
    ]
    return left, right


def _step(candidates, gold, candidate, refdef):
    easy = "first | rfl | assumption | exact hx.1 | exact hx.2 | exact hx.2.1 | exact hx.2.2 | exact hx.1.symm | exact hx.2.symm | exact ⟨hx,rfl⟩ | exact ⟨rfl,hx⟩ | ortopia_from hx"
    simps = f"{gold}, {candidate}, {refdef}, Prod.fst, Prod.snd, and_true, true_and, and_self, if_true, if_false"
    proof = f"""(solve
        | ({easy})
        | (try dsimp only [{simps}] at hx ⊢)
          solve
          | assumption
          | (constructor <;> (first | assumption | rfl | r30_rule))
          | (rcases hx with ⟨ha,hb⟩; solve | assumption | (rw [hb]) | (rw [ha]) | (rw [← hb]) | (rw [← ha]))
          | (simp only [and_true, true_and, and_self, add_zero, zero_add, mul_one, one_mul] at hx ⊢ <;> (first | rfl | assumption | ortopia_from hx))
          | r30_rule
          | (r30_rewrite <;> first | rfl | assumption | ortopia_from hx)
          | (simp only [and_assoc,and_comm,and_left_comm] at hx ⊢ <;> assumption)
        | r30_rule)"""
    return "      first\n" + "".join(
        f"      | ortopia_try 110000 => (refine ⟨{term}, ?_, ?_, ?_⟩ <;> {proof})\n"
        for term in candidates
    )


def tactics(rules, rows):
    convenient = [r for r in rules if "Part" not in r and "Free" not in r]
    order = sorted(rules, key=lambda k: (int(re.findall(r"x(\d+)", k)[0]), len(k)))
    # The search can only use names created by the trusted theorem elaborator.
    if any(not re.fullmatch(r"Rule30x[0-9]+(?:Part[0-9]+|Free)?", r) for r in rules):
        raise ValueError("Bad rule name")
    # Apply generalized lemmas directly to goals. Premises must be proved here.
    body = "first\n" + "".join(
        "  | (with_reducible apply " + name + " <;> solve | assumption | rfl | exact True.intro)\n"
        for name in order
    )
    facts = [
        name
        for i, name in enumerate(convenient)
        if rows[i]["kind"] in ("iff", "equality", "bound", "exclusion")
    ]
    rewrite = "simp only [" + ",".join(facts) + "]" if facts else "fail"
    return (
        'macro "r30_rule" : tactic => \u0060(tactic| '
        + body
        + ')\nmacro "r30_rewrite" : tactic => \u0060(tactic| '
        + rewrite
        + ")\n"
    )


def comparison(pid, gold, candidate="submitted", name="current30"):
    refdef = "AllocationVariants.model" if pid == "P0462" else "WholeReference.model"
    forward, backward = _maps("pin30", candidate)
    return f"""def {name} : Pilot.Finding (∀ p : GParam, PlanGraph.Equivalent (pin30 p) ({candidate} p)) := by
  first
  | ortopia_try 3000000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
{_step(forward,"pin30",candidate,refdef)}    · intro d hd x hx
{_step(backward,"pin30",candidate,refdef)}  | exact .unknown
#print axioms {name}
#reduce {name}.status
report_rules {name}
"""


def header(pid, rd, source, gold, rows, rules):
    from whole import general_kernel

    return (
        f"""import {source}
import {_module(pid,rd)}Lift
import Pilot
import GraphTransfer
import PlanGraph
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
"""
        + general_kernel.OPTIONS
        + tactics(rules, rows)
        + f"""
def pin30 (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := {gold}
"""
    )


ROOT = Path(__file__).resolve().parent
INDEX = "94647dfe742891eebe082e9c6e18e7a6470f75a220822f01d2669f7b9a890307"
META = "ebfa38bf3ddb9036d49a19066f0c4b25964779bcede02b4f6867b9e8c1bcfb8b"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


@lru_cache(maxsize=1)
def catalog():
    obj = json.loads(_read(ROOT / "derived30.json", INDEX))
    if {(p, r) for p, v in obj.items() for r in v} != set(plans()):
        raise ValueError("Missing source group")
    return obj


def _compile_archive(compiler, where, module, src, names):
    """Historical sources have style warnings. A kernel error, missing audit
    or any nonstandard axiom is still fatal. Only run a pinned source."""
    path = where / (module + ".lean")
    path.write_bytes(src.encode())
    cmd = [
        str(compiler.executable),
        *proof_limits.LEAN_OPTIONS,
        "-Dlinter.unusedVariables=false",
        "-o",
        module + ".olean",
        path.name,
    ]
    env = dict(
        os.environ,
        LEAN_PATH=os.pathsep.join(map(str, [where, *compiler.libraries])),
        LEAN_NUM_THREADS="1",
    )
    proc = subprocess.run(
        cmd,
        env=env,
        cwd=where,
        encoding="utf8",
        capture_output=True,
        timeout=proof_limits.timeout_seconds(),
    )
    output = proc.stdout + proc.stderr
    if proc.returncode:
        raise ValueError("Historical module did not compile: " + output[:360])
    library.audit(output, names)
    return sha(output.encode())


def build_meta(compiler, w):
    original = _read(ROOT / "AdaptRules.lean", META)
    (w / "AdaptRules.lean").write_bytes(original)
    basis.rows.run_lean(compiler, w, ["-o", "AdaptRules.olean", "AdaptRules.lean"])


def build_rules(pid, rd, compiler, w):
    rows = catalog()[pid][rd]
    m = _module(pid, rd)
    src, rules = instructions(pid, rd, rows)
    (w / (m + "Lift.lean")).write_bytes(src.encode())
    output = basis.rows.run_lean(compiler, w, ["-o", m + "Lift.olean", m + "Lift.lean"])
    if parse_derived(output) != rows:
        raise ValueError("Theorem inventory changed")
    basis.rows.audit(output, ["AuditBundle30"])
    if re.findall(r"(?m)^R30SEALED ([0-9]+)$", output) != [str(len(rules))]:
        raise ValueError("Incomplete rule bundle")
    return rules, sha(output.encode())


def audit_usage(output, name, rules):
    entries = re.findall(r"(?m)^R30USED " + re.escape(name) + r" *([^\r\n]*)$", output)
    if len(entries) != 1:
        raise ValueError("Missing or ambiguous proof dependencies")
    used = list(filter(None, entries[0].strip().split(",")))
    if not set(used) <= set(rules):
        raise ValueError("Unregistered proof dependencies")
    return used


def _current_comparison(pid, gold, rows):
    generic = comparison(pid, gold)
    if pid == "P0500":
        for i, row in enumerate(rows):
            if row["lemma"].endswith("Proof.Search500.Full.batchBridge"):
                proof = _read(
                    ROOT / "BatchInterval30.lean",
                    "1883a4e6bedb0026bbd29936fa74b05c9dbde7528040b9b9dde0f17b23ccf6a2",
                ).decode("utf8")
                proof = proof.replace("BATCH_RULE", "Rule30x" + str(i))
                return generic.replace("  first\n", "  first\n" + proof + "\n", 1)
    return generic


def _attempt(pid, rd, work, compiler, rule, gold):
    from . import live

    fixed_transfer._shape(pid, rule, gold)
    rows = catalog()[pid][rd]
    m = _module(pid, rd)
    src, refs = archive_source(pid, rd)
    with tempfile.TemporaryDirectory(prefix="ortopia-rules-") as temp:
        scratch = Path(temp)
        # Old calculations compile without access to the live namespace.
        proof_limits.mark_phase("adapt-local-lemmas-" + rd)
        archive = _compile_archive(compiler, scratch, m, src, refs)
        build_meta(compiler, scratch)
        rules, derived = build_rules(pid, rd, compiler, scratch)
        proof_limits.mark_phase("adapt-current-model-" + rd)
        comp = basis.rows.LeanWithImports(compiler.executable, (scratch, *compiler.libraries))
        text = (
            header(pid, rd, "Submission", gold, rows, rules)
            + _current_comparison(pid, gold, rows)
            + "end\n"
        )
        out = basis.rows.run_lean(comp, work, ["-s", "65536", "--stdin"], text)
        basis.rows.audit(out, ["current30"])
        states = live.read_states(out)
        if len(states) != 1:
            raise ValueError("Unexpected graph states")
        used = audit_usage(out, "current30", rules)
        note = dict(
            route="adapted-lemmas",
            round=rd,
            rule=rule,
            status=states[0],
            theorems=["current30"],
            scope="reference-only",
            criterion="PlanGraph.Equivalent",
            used_rules=used,
            used_lemmas=sorted({rows[int(re.search(r"x(\d+)", s)[1])]["lemma"] for s in used}),
            rule_count=len(rules),
            kind="lemma-application" if used else "structural-transfer",
            compiled_submission_sha256=sha((work / "Submission.lean").read_bytes()),
            archive_audit_sha256=archive,
            rule_audit_sha256=derived,
            source_sha256=sha(text.encode()),
            audit_sha256=sha(out.encode()),
        )
        return note


def check_ready(pid, work, compiler, *, rule="fixed", gold="WholeReference.model p"):
    if pid not in catalog() or proof_limits.expired():
        return None
    if not isinstance(compiler, basis.rows.LeanWithImports):
        try:
            compiler = basis.with_mathlib(compiler)
        except (ValueError, OSError, RuntimeError):
            return None
    records = []
    with proof_limits.attempt_window(420):
        for rd in sorted(catalog()[pid], reverse=True):
            if proof_limits.expired():
                break
            try:
                with proof_limits.attempt_window(165):
                    result = _attempt(pid, rd, Path(work), compiler, rule, gold)
                if proof_limits.expired():
                    break
                if result["status"] == "equivalent":
                    return dict(
                        problem=pid,
                        stage="lean",
                        whole="equivalent",
                        business_status="equivalent",
                        certificate="universal-whole-equivalence",
                        effective_check={rule: result},
                        proof_route="adapted-lemmas",
                        criterion="lean-plan-1",
                        scope="reference-only",
                    )
                records.append(result)
            except (ValueError, OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
                records.append(
                    dict(
                        round=rd, route="adapted-lemmas", status="not-proved", issue=str(exc)[:320]
                    )
                )
    return {"specialized": records} if records else None
