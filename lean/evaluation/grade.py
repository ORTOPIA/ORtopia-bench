"""Grade a model-only Lean submission against a referee-owned pilot reference."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import alignment
import ast_frontend

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from whole_support import LeanWithImports, audit, problem_dirs, run_lean, source_digest
import formula_audit
import model_counterexamples
from counterexample_budget import get_budget


ROWS = {"P0029": ["activation", "assignment", "capacityRule", "risk", "integrality", "extra"],
        "P0433": ["service", "integrality", "extra"],
        "P0060": ["balance", "assessment", "amountDomain", "riskDomain", "extra"],
        "P0099": ["positiveRule", "negativeRule", "positiveLabel", "negativeLabel", "cardinality",
                  "strengthening", "labelDomain", "acceptDomain", "ruleDomain", "extra"],
        "P0432": ["coverage", "recognition", "probability", "integrality", "extra"]}
DETAIL = {"P0433": "One customer, one covering route of cost 1, no route selected.",
          "P0099": "See Probe.p, Probe.d and Probe.x.", "P0060": "See Probe.p, Probe.d and Probe.x.",
          "P0029": "One item and one bin of size 1; probability 1, epsilon 0, M=1; closed bin, unassigned item, marker 1.",
          "P0432": "One measure, component and required scenario; contribution, unit cost and probability 1, epsilon 0; all three flags 1."}
IDENT = re.compile(r"[A-Za-z][A-Za-z0-9]*")
TOKEN = re.compile(r"[A-Za-z][A-Za-z0-9]*|[0-9]+|=>|→|↔|∧|∨|¬|≤|≥|≠|∀|∃|[._(),+*=/<>-]|\s+")


class InvalidSubmission(ValueError):
    pass


class MathlibUnavailable(RuntimeError):
    """A referee-side P0411 prerequisite is missing."""


def validate(text, pid, contract, mapping=None):
    # A term-only fragment of Lean. Use the original source bytes to compile.
    # No submitter imports, tactics, commands, plugins, strings or option changes.
    if "/-" in text or "-/" in text or re.search(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f\u2028\u2029]", text):
        raise InvalidSubmission("Unsupported comment or control character")
    lines = [line.split("--", 1)[0].rstrip() for line in text.replace("\r\n", "\n").split("\n")]
    lines = [line for line in lines if line.strip()]
    api, ns = ("SubmissionContract", "Submission") if mapping is not None else ("Contract", "Candidate")
    if lines[:3] != [f"import {api}", f"open {api} Pilot",
                    f"def {ns}.model (p : Parameter) : Form p where"]:
        raise InvalidSubmission("Use the public Contract and the model-only submission header")
    fields = ["accepts", *ROWS[pid], "objective", "sense"]
    allowed = set(re.findall(r"^  (\w+) :", contract, re.M))
    allowed |= {"fun", "True", "False", "true", "false", "sum", "binary", "if", "then", "else", "min", "max"}
    seen = set()
    for line in lines[3:]:
        matched = re.fullmatch(r"  (\w+) := (.+)", line)
        if not matched or matched[1] not in fields or matched[1] in seen:
            raise InvalidSubmission("One named model field per line; duplicate, extra or malformed field")
        seen.add(matched[1])
        rhs = matched[2]
        if mapping is not None:
            # Allow custom names only as projections of local variables. This
            # normalization is for the token filter; Lean compiles the original.
            aliases = {entry["field"] for entry in mapping.values()}
            rhs = re.sub(r"\b([a-z](?:\d{1,2})?)\.([a-z][A-Za-z0-9]*)\b",
                         lambda m: m[1] + ".n" if m[2] in aliases else m[0], rhs)
        tokens = TOKEN.findall(rhs)
        if len(rhs) > 16000 or "".join(tokens) != rhs:
            raise InvalidSubmission("Expression outside the mathematical submission grammar")
        for tok in tokens:
            if IDENT.fullmatch(tok) and tok not in allowed and not re.fullmatch(r"[a-z](?:\d{1,2})?", tok):
                raise InvalidSubmission(f"Unsupported identifier {tok!r}")
            if tok.isdecimal() and len(tok) > 8:
                raise InvalidSubmission("Integer literal outside pilot limit")
    if seen != set(fields):
        raise InvalidSubmission(f"Missing fields: {sorted(set(fields) - seen)}")


def fingerprint(path):
    return sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def p0411_mathlib_paths():
    project = HERE / "P0411"
    configured = os.getenv("RCO_MATHLIB_ROOT")
    packages = project / ".lake/packages"
    root = Path(configured).expanduser().resolve() if configured else packages / "mathlib"
    library = root / ".lake/build/lib"
    if not (library / "Mathlib/Algebra/BigOperators/Fin.olean").is_file():
        raise MathlibUnavailable("P0411 requires the compiled mathlib v4.8.0 package. "
                                 "Prepare its Lake dependencies or set RCO_MATHLIB_ROOT to a built mathlib checkout.")
    toolchain = root / "lean-toolchain"
    if not toolchain.is_file() or toolchain.read_text(encoding="utf-8-sig").strip() != "leanprover/lean4:v4.8.0":
        raise MathlibUnavailable("P0411 requires mathlib built with leanprover/lean4:v4.8.0")
    # Lake puts transitive dependencies alongside mathlib in a project.
    # A separate mathlib checkout owns its dependencies under its own .lake.
    dependency_root = (root.parent if root.parent.name == "packages" and root.parent.parent.name == ".lake"
                       else root / ".lake/packages")
    dependencies = sorted(path for path in dependency_root.glob("*/.lake/build/lib")
                          if path.is_dir() and path != library)
    return (library, *dependencies)


def row_arithmetic(pid, field):
    if pid == "P0099":
        return ", p.subLeZero, p.zeroLeSub"
    if pid == "P0411" and field == "capacityRule":
        return ", Contract.sum_mask_swap p"
    return ""


# A submitted constraint can be redundant only on admitted inputs. Likewise the
# objective is observed only at feasible decisions. The original stronger lemma
# still gives a short proof for models that agree everywhere.
ADMITTED_PILOT_TRANSFER = """private theorem reformulationOnDomain (p : Parameter) (a b : Form p)
    (sense : a.sense = b.sense) (domains : ∀ d, a.accepts d ↔ b.accepts d)
    (feasible : ∀ d (x : Decision p), a.accepts d →
      ((asModel p a).feasible d x ↔ (asModel p b).feasible d x))
    (value : ∀ d (x : Decision p), a.accepts d → (asModel p a).feasible d x →
      a.objective d x = b.objective d x) :
    Reformulation.Obligations (asModel p a) (asModel p b) := by
  refine ⟨sense, domains, ?_, ?_⟩
  · exact Reformulation.transferOfMap (fun _ _ x _ => x)
      (fun d hd x hx => ⟨(feasible d x hd).mp hx, rfl, (value d x hd hx).symm⟩)
  · refine Reformulation.transferOfMap (fun _ _ x _ => x) ?_
    intro d hd x hx
    have valid := (domains d).mpr hd
    have same := (feasible d x valid).mpr hx
    exact ⟨same, rfl, value d x valid same⟩
"""


def obligations(pid, aligned=False, ast=False, *, whole_only=False):
    cand = "Candidate.model"
    if aligned:
        cand += ", Submission.model, Align.toSubmittedData, Align.toSubmittedDecision"
    if ast:
        cand += ", ModelAST.eval"
    arithmetic = ", p.subLeZero, p.zeroLeSub" if pid == "P0099" else ""
    if whole_only and pid == "P0411":
        arithmetic = ", Contract.sum_mask_swap p"

    fields = ["accepts", *ROWS[pid], "objective", "sense"]
    chunks = ["import Candidate\nimport Probe\nimport Reformulation\nopen Pilot Contract\nset_option autoImplicit false\nset_option linter.unusedVariables false\n"]
    if pid == "P0411":
        # A successful branch deliberately leaves later proof-search tactics unused.
        chunks += ["set_option linter.unreachableTactic false", "set_option linter.unnecessarySeqFocus false"]
    if pid == "P0433":
        chunks += ["private abbrev doubleP : Parameter := ⟨integers, 1, 2⟩",
                   "private def doubleData : Data doubleP := ⟨fun _ _ => 1, fun _ => 1⟩",
                   "private def doubleX : Decision doubleP := ⟨fun _ => 1⟩",
                   "private theorem doubleAbsent (fee : Int) : ¬ ModelJudge.Attains (asModel doubleP (Reference.model doubleP)) doubleData doubleX.selected fee := by",
                   "  rintro ⟨_, y, hy, hp, _⟩", "  have h := hy.1 (0 : Fin 1)",
                   "  change y.selected = doubleX.selected at hp",
                   "  change sum 2 (fun r => doubleData.incidence 0 r * y.selected r) = (1 : Int) at h",
                   "  rw [hp] at h", "  exact (by decide : sum 2 (fun r => doubleData.incidence 0 r * doubleX.selected r) ≠ (1 : Int)) h"]
    for k in ([] if whole_only else fields):
        if k == "sense":
            bind, args, cmp = "(p : Parameter)", "", "="
        elif k == "accepts":
            bind, args, cmp = "(p : Parameter) (d : Data p)", " d", "↔"
        else:
            bind, args = "(p : Parameter) (d : Data p) (x : Decision p)", " d x"
            cmp = "=" if k == "objective" else "↔"
        chunks += [f"def check_{k} : Finding (∀ {bind}, (Reference.model p).{k}{args} {cmp} (Candidate.model p).{k}{args}) := by",
                   "  first", "  | apply Finding.equivalent", "    intro p", "    repeat intro",
                   f"    first | rfl | exact forall_comm | solve | simp [Reference.model, {cand}{row_arithmetic(pid, k)}, and_assoc, and_comm, and_left_comm]"]
        points = ["Probe.x", "Probe.assignedClosed"] if pid == "P0029" and " x" in args else ["Probe.x"]
        for point in points:
            example_args = args.replace(" d", " Probe.d").replace(" x", " " + point)
            chunks += ["  | apply Finding.different", "    intro h", f"    have h' := h Probe.p{example_args}",
                       f"    simp only [Reference.model, {cand}] at h' <;> revert h' <;> decide"]
        if pid == "P0411" and k == "capacityRule":
            chunks += ["  | apply Finding.different", "    intro h",
                       "    have hc := (h Probe.p Probe.d Probe.full).mp (fun _ => Int.le_refl _)",
                       "    exact (Int.lt_irrefl _) (hc (0 : Fin 1))"]
        if pid=="P0433" and k=="service":
            chunks += ["  | apply Finding.different", "    intro h", "    have clash := h doubleP doubleData doubleX",
                       f"    simp only [Reference.model, {cand}] at clash <;> revert clash <;> decide"]
        chunks += ["  | exact .unknown", ""]
    if whole_only:
        chunks.append(ADMITTED_PILOT_TRANSFER)
    # Candidate.model has already been transported to the common business coordinates.
    # Each transfer constructs a witness for every feasible decision on every accepted input.
    chunks += ["""private theorem reformulationOfPointwise (p : Parameter) (a b : Form p)
    (sense : a.sense = b.sense) (domains : ∀ d, a.accepts d ↔ b.accepts d)
    (feasible : ∀ d x, (asModel p a).feasible d x ↔ (asModel p b).feasible d x)
    (value : ∀ d x, a.objective d x = b.objective d x) :
    Reformulation.Obligations (asModel p a) (asModel p b) := by
  refine ⟨sense, domains, ?_, ?_⟩
  · exact Reformulation.transferOfMap (fun _ _ x _ => x)
      (fun d _ x hx => ⟨(feasible d x).mp hx, rfl, (value d x).symm⟩)
  · exact Reformulation.transferOfMap (fun _ _ x _ => x)
      (fun d _ x hx => ⟨(feasible d x).mpr hx, rfl, value d x⟩)

private abbrev WholeReformulation := ∀ p,
  Reformulation.Obligations (asModel p (Reference.model p)) (asModel p (Candidate.model p))

private def refutedReformulation (refute : ¬ ∀ p,
    ModelJudge.Equivalent (asModel p (Reference.model p)) (asModel p (Candidate.model p))) :
    Finding WholeReformulation :=
  .different (fun h => refute (fun p => (h p).equivalent))
""",
               "def whole : Finding WholeReformulation := by",
               "  first", "  | apply refutedReformulation", "    intro h", "    have clash := (h Probe.p).1",
               f"    simp only [asModel, Reference.model, {cand}] at clash <;> revert clash <;> decide",
    ]
    if not whole_only:
        chunks += ["  | apply Finding.equivalent", "    intro p"]
        for k in fields:
            chunks.append(f"    have h_{k} := (Finding.proved check_{k} (by rfl)) p")
        chunks += ["    apply reformulationOfPointwise p (Reference.model p) (Candidate.model p) h_sense h_accepts",
                   "    · intro d x", "      change (" + " ∧ ".join(f"(Reference.model p).{k} d x" for k in ROWS[pid]) +
                   ") ↔ (" + " ∧ ".join(f"(Candidate.model p).{k} d x" for k in ROWS[pid]) + ")",
                   "      simp only [" + ", ".join(f"h_{k}" for k in ROWS[pid]) + "]",
                   "    · exact h_objective"]
    aggregate_simp = f"asModel, Reference.model, {cand}{arithmetic}"
    direct = f"solve | simp [{aggregate_simp}, and_assoc, and_comm, and_left_comm]"
    if whole_only:
        # Definitional equality can identify terms (e.g. eta-expanded sums)
        # which the simplifier orders differently when sorting conjunctions.
        regroup = (f"solve | simp only [{aggregate_simp}, and_true, true_and, and_self] "
                   "<;> constructor <;> simp only [and_imp] <;> intros "
                   "<;> repeat' (first | assumption | apply And.intro)")
        direct = regroup + " | " + direct
    chunks += ["  | apply Finding.equivalent", "    intro p",
               "    apply reformulationOfPointwise p (Reference.model p) (Candidate.model p)",
               f"    all_goals intros <;> first | rfl | {direct}"]
    if whole_only:
        scoped = f"{aggregate_simp}, true_and, and_true, and_self"
        chunks += ["  | apply Finding.equivalent", "    intro p",
                   "    apply reformulationOnDomain p (Reference.model p) (Candidate.model p)",
                   "    · rfl", f"    · intros; first | rfl | {direct}",
                   "    · intro d x valid",
                   f"      simp only [{scoped}] at valid ⊢",
                   "      constructor <;> revert valid <;> simp only [and_imp] <;> intros",
                   "      all_goals repeat' (first | assumption | apply And.intro)",
                   "    · intro d x valid feasible",
                   "      first", "      | rfl", f"      | simp only [{scoped}] at valid feasible ⊢",
                   "        revert valid feasible; simp only [and_imp]; intros; simp_all"]
    chunks += ["  | apply refutedReformulation", "    intro h"]
    if pid in ("P0029", "P0433"):
        chunks += ["    apply Probe.absent ((Candidate.model Probe.p).objective Probe.d Probe.x)",
                   "    apply ((h Probe.p).2.2 _ _ _).mpr",
                   "    apply ModelJudge.attainsOfFeasible (asModel Probe.p (Candidate.model Probe.p)) Probe.d Probe.x",
                   f"    all_goals simp only [asModel, {cand}, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide"]
    elif pid == "P0432":
        integrality = ([f"      revert hy; simp only [asModel, Reference.model, {cand}, and_true, true_and, and_self, and_imp]",
                        "      intros; repeat' (first | assumption | apply And.intro)"] if whole_only else
                       ["      first | exact hy.2.2.2.1 | apply ((Finding.proved check_integrality (by rfl)) Probe.p Probe.d y).mpr; exact hy.2.2.2.1"])
        chunks += ["    have yes := ModelJudge.attainsOfFeasible (asModel Probe.p (Reference.model Probe.p)) Probe.d Probe.x",
                   "      Probe.valid",
                   "      (by simp only [asModel, Reference.model, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide)",
                   "    obtain ⟨_, y, hy, hp, hv⟩ := ((h Probe.p).2.2 _ _ _).mp yes",
                   "    have integr : (Reference.model Probe.p).integrality Probe.d y := by",
                   *integrality,
                   "    rcases Probe.lifts y hp (integr.2.1 0) (integr.2.2 0) with e | e | e | e",
                   "    all_goals subst y; revert hv hy",
                   f"    all_goals simp only [asModel, Reference.model, {cand}, Probe.d, Probe.x, Probe.lift, Pilot.binary] <;> decide"]
    else:
        chunks += ["    have same := (h Probe.p).2.1 Probe.d",
                   f"    simp only [asModel, Reference.model, {cand}] at same <;> revert same <;> decide"]
    if pid == "P0411":
        # flow and shortage together identify every raw decision. The public
        # full-load plan must therefore be feasible in the submitted model too.
        chunks += ["  | apply refutedReformulation", "    intro h",
                   "    obtain ⟨_, y, hy, hp, _⟩ := ((h Probe.p).2.2 _ _ _).mp Probe.fullAttains",
                   "    have ey : y = Probe.full := Probe.eq_of_plan y hp",
                   "    subst y",
                   "    first",
                   "    | exact (Int.lt_irrefl _) (hy.2.1 (0 : Fin 1))",
                   # Unpaired predicates are retained as extra feasible-set restrictions.
                   "    | exact (Int.lt_irrefl _) (hy.2.2.2.2 (0 : Fin 1))",
                   f"    | solve | simp [asModel, {cand}, Probe.p, Probe.d, Probe.full, Pilot.sum, Fin.forall_fin_one] at hy"]
        if whole_only:
            chunks += ["    | revert hy",
                       f"      simp only [asModel, {cand}, true_and, and_true, and_imp]",
                       "      intros",
                       "      exact Int.lt_irrefl 1 ((‹∀ _ : Fin 1, (1 : Int) < 1›) 0)"]
    if pid=="P0433":
        chunks += ["  | apply refutedReformulation", "    intro h",
                   "    apply doubleAbsent ((Candidate.model doubleP).objective doubleData doubleX)",
                   "    apply ((h doubleP).2.2 _ _ _).mpr",
                   "    apply ModelJudge.attainsOfFeasible (asModel doubleP (Candidate.model doubleP)) doubleData doubleX",
                   f"    all_goals simp only [asModel, {cand}, doubleData, doubleX, doubleP, Pilot.binary] <;> decide"]
    chunks += ["  | exact .unknown", ""]
    names = [] if whole_only else ["check_" + k for k in fields]
    names.append("whole")
    chunks += [f"#print axioms {n}" for n in names]
    chunks += [f"#reduce {n}.status" for n in names]
    return "\n".join(chunks), names


def reference_pins(pid):
    folder = HERE / pid
    pins = json.loads((folder / "pins.json").read_text(encoding="utf-8"))
    expected = {"paper": source_digest((problem_dirs()[pid] / "mathematical_model.tex").read_bytes())}
    expected.update({name: fingerprint(folder / name) for name in ("Contract.lean","Reference.lean","Probe.lean")})
    if pins != expected:
        raise RuntimeError("Pilot reference or paper changed; review the source correspondence")
    return pins


def grade(pid, filename, lean, *, inspect_build=None, whole_only=False):
    if filename.stat().st_size > 128000:
        raise InvalidSubmission("Submission too large for this pilot")
    raw = filename.read_bytes()
    folder = HERE / pid
    pins = reference_pins(pid)
    original = raw.decode("utf-8-sig")
    contract = (folder / "Contract.lean").read_text(encoding="utf-8")
    ast = filename.suffix.lower() == ".json"
    if ast:
        submitted_parts = None if whole_only else {}
        original, mapping = ast_frontend.compile_model(pid, raw, ROWS[pid], submitted_parts)
        candidate_bytes = original.encode("utf-8")
        custom = mapping is not None
    else:
        custom = any(l.lstrip().startswith("--@") or l.strip() == "import SubmissionContract"
                     for l in original.splitlines())
        mapping = alignment.bindings(pid, original) if custom else None
        validate(original, pid, contract, mapping)
        candidate_bytes = raw
    if not lean:
        raise RuntimeError("Provide Lean 4.8.0 with --lean or LEAN_BIN")
    lean = str(Path(lean).resolve()) if Path(lean).is_file() else lean
    if pid == "P0411":
        lean = LeanWithImports(lean, p0411_mathlib_paths())
    with tempfile.TemporaryDirectory(prefix="rco-model-pilot-") as name:
        build = Path(name)
        if "version 4.8.0," not in run_lean(lean, build, ["--version"]):
            raise RuntimeError("Use Lean 4.8.0")
        common = [HERE.parent / "lean_equivalence/ModelJudge.lean", HERE.parent / "Reformulation.lean",
                  HERE / "Pilot.lean", folder / "Contract.lean"]
        modules = [(p.stem, p.read_bytes()) for p in common]
        if ast:
            modules.append(("ModelAST", (HERE / "ModelAST.lean").read_bytes()))
        alignment_proofs = []
        if custom:
            interface, adapter, alignment_proofs = alignment.modules(pid, mapping, contract, ROWS[pid])
            modules += [("SubmissionContract",interface.encode()), ("Submitted",candidate_bytes), ("Candidate",adapter.encode())]
        else:
            modules += [("Candidate",candidate_bytes)]
        modules += [(name,(folder / (name + ".lean")).read_bytes()) for name in ("Reference","Probe")]
        for module, content in modules:
            file = build / (module + ".lean")
            file.write_bytes(content)
            is_submission = module == ("Submitted" if custom else "Candidate")
            try:
                flags = ["-Dlinter.unusedVariables=false"] if is_submission else []
                run_lean(lean, build, [*flags, "-o", module + ".olean", file.name])
            except ValueError as error:
                if is_submission:
                    raise InvalidSubmission(str(error)) from error
                if pid == "P0411" and module == "Contract" and (
                        "unknown package" in str(error) or "object file" in str(error)):
                    raise MathlibUnavailable("P0411 cannot import its compiled mathlib dependencies. "
                                             "Fetch the v4.8.0 Lake cache and use the complete Lean 4.8.0 toolchain.") from error
                raise
        if inspect_build is not None:
            return inspect_build(lean, build)
        source, names = obligations(pid, aligned=custom, ast=ast, whole_only=whole_only)
        arithmetic_lemmas = ["Finset.sum_comm", "Contract.sum_mask_swap"] if pid == "P0411" else []
        source += "\n" + "\n".join("#print axioms " + n for n in [*arithmetic_lemmas, *alignment_proofs])
        whole_limit = None
        try:
            out = run_lean(lean, build, ["--stdin"], source)
        except (subprocess.TimeoutExpired, ValueError) as error:
            # Recheck the rows independently; a terminated process supplies no certificates.
            header = source.index("def whole :")
            start = source.index(" := by",header)
            end = source.index("#print axioms",start)
            match = re.search(r"<stdin>:(\d+):\d+: error: \(deterministic\) timeout",str(error))
            if isinstance(error, subprocess.TimeoutExpired):
                whole_limit = "Lean whole-proof search reached its wall-clock limit."
            elif match and source[:header].count("\n")+1 <= int(match[1]) <= source[:end].count("\n"):
                whole_limit = "Lean whole-proof search reached its heartbeat limit."
            else:
                raise
            fallback = source[:start] + " := .unknown\n\n" + source[end:]
            out = run_lean(lean, build, ["--stdin"], fallback)
        audit(out, [*names, *arithmetic_lemmas, *alignment_proofs])
        tags = re.findall(r"^(?:Pilot\.)?Status\.(equivalent|different|unknown)\s*$", out, re.M)
        if len(tags) != len(names):
            raise RuntimeError("Failed to read kernel-reduced verdicts: " + out)
        if whole_only:
            whole = tags[0]
            search = model_counterexamples.search(pid, {}, whole, get_budget(), lean, build, custom, ast)
            if "whole" in search["hits"]:
                whole = "different"
                whole_limit = None
            record = {"gold_pins": pins, "whole": whole, "counterexample_search": search,
                      "emitted_lean_sha256": sha256(candidate_bytes).hexdigest()}
            if whole_limit:
                record["whole_reason"] = whole_limit
            return record
        record = {"problem": pid, "submission_sha256": sha256(raw).hexdigest(), "gold_pins": pins,
                "rows": dict(zip([n[6:] for n in names[:-1]], tags[:-1])), "whole": tags[-1],
                "witness": (("Optimization directions differ." if tags[-2] == "different" else ("See the one-route and two-route witnesses in obligations for P0433." if pid=="P0433" else DETAIL[pid]))
                            if tags[-1] == "different" else None)}
        if (pid == "P0411" and record["whole"] == "different"
                and record["rows"]["sense"] == record["rows"]["accepts"] == "equivalent"):
            record["witness"] = ("On Probe.d, one order ships one unit on the only path with zero shortage. "
                                 "The reference attains this plan at full leg capacity. "
                                 "No submitted decision realizes the same plan and value (Probe.full).")
        if whole_limit:
            record["whole_reason"] = whole_limit
        if arithmetic_lemmas:
            record["audited_arithmetic_lemmas"] = arithmetic_lemmas
        search = model_counterexamples.search(pid, record["rows"], record["whole"], get_budget(),
                                             lean, build, custom, ast)
        record["counterexample_search"] = search
        for field, witness in search["hits"].items():
            if field == "whole":
                record["whole"] = "different"
                record["witness"] = (f"Counterexample at Probe.p, point {witness['point']}. "
                                     "See counterexample_search.hits.whole for data and decision overrides.")
                record.pop("whole_reason", None)
            else:
                record["rows"][field] = "different"
        record["reformulation"] = {
            "criterion": "Reformulation.Obligations", "whole": record["whole"],
            "certified_obligations": (["sense", "domains", "forward", "backward"]
                                      if record["whole"] == "equivalent" else []),
        }
        strict_checks = dict(record["rows"])
        if ast:
            details = formula_audit.check(pid, submitted_parts, record["rows"], lean, build, custom)
            for items in details.values():
                for item in items.values():
                    hit = search["hits"].get(item["field"])
                    if hit and item.get("proof") == "check_" + item["field"]:
                        item["proof"] = hit["proof"]
                    if hit and item["field"] == "objective":
                        item["proofs"] = [hit["proof"], "check_sense"]
            record.update(details)
            for kind, items in details.items():
                strict_checks.update({(kind, key): item["status"] for key, item in items.items()})
        record["strict_result"] = ast_frontend.strict_result(strict_checks, record["whole"])
        if ast:
            record["emitted_lean_sha256"] = sha256(candidate_bytes).hexdigest()
        if custom:
            record["alignment"] = {"status":"aligned", "bindings":mapping,
                "binding_sha256":alignment.manifest_hash(mapping), "adapter_sha256":sha256(adapter.encode()).hexdigest(),
                "kernel_checked":alignment_proofs}
        elif ast:
            record["alignment"] = {"status":"shared-symbols"}
        return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", choices=sorted(ROWS))
    parser.add_argument("submission", type=Path)
    parser.add_argument("--lean", default=os.environ.get("LEAN_BIN") or shutil.which("lean"))
    outputs = parser.add_mutually_exclusive_group()
    outputs.add_argument("--emit-lean", action="store_true", help="Emit the checked AST syntax as a Lean submission")
    outputs.add_argument("--emit-contract", action="store_true",
                        help="Write the participant-side SubmissionContract.lean source to stdout")
    args = parser.parse_args()
    try:
        if args.emit_contract or args.emit_lean:
            if args.submission.stat().st_size > 128000:
                raise InvalidSubmission("Submission too large for this pilot")
            if args.submission.suffix.lower() == ".json":
                code, mapping = ast_frontend.compile_model(args.problem, args.submission.read_bytes(), ROWS[args.problem])
                if args.emit_lean:
                    sys.stdout.buffer.write(code.encode("utf-8"))
                    sys.exit(0)
            elif args.emit_lean:
                raise InvalidSubmission("--emit-lean expects a JSON AST")
            else:
                mapping = alignment.bindings(args.problem, args.submission.read_text(encoding="utf-8-sig"))
            contract = (HERE / args.problem / "Contract.lean").read_text(encoding="utf-8")
            output = contract if mapping is None else alignment.modules(args.problem, mapping, contract, ROWS[args.problem])[0]
            sys.stdout.buffer.write(output.encode("utf-8"))
        else:
            print(json.dumps(grade(args.problem, args.submission, args.lean), ensure_ascii=False, indent=2))
    except alignment.Unresolved as error:
        if args.emit_contract or args.emit_lean:
            sys.exit("Alignment unresolved; no interface emitted.\n" + str(error))
        print(json.dumps({"problem":args.problem, "alignment":{"status":"unresolved","reason":str(error)},
                          "whole":"not-graded", "strict_result":"not-graded"}, ensure_ascii=False))
    except (ast_frontend.ASTError, json.JSONDecodeError, UnicodeDecodeError) as error:
        if args.submission.suffix.lower() == ".json" and not (args.emit_lean or args.emit_contract):
            print(json.dumps({"problem":args.problem, "status":"invalid-submission", "reason":str(error),
                              "whole":"not-graded", "strict_result":"not-graded"}, ensure_ascii=False))
        else:
            sys.exit("Invalid submission.\n" + str(error))
    except InvalidSubmission as error:
        sys.exit("Submission interface error; no mathematical verdict.\n" + str(error))
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired) as error:
        sys.exit("Evaluator error; no mathematical verdict.\n" + str(error))
