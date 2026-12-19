"""Search additional concrete instances only after the baseline referee returns unknown."""
from hashlib import sha256
import re
from subprocess import TimeoutExpired

import alignment
from whole_support import audit, run_lean


def plan_lemma():
    return """private theorem excludesPlan (a b : Form Probe.p) (d : Data Probe.p) (x : Decision Probe.p)
    (transfer : ∀ plan fee, ModelJudge.Attains (asModel Probe.p a) d plan fee →
                             ModelJudge.Attains (asModel Probe.p b) d plan fee)
    (valid : a.accepts d) (feasible : (asModel Probe.p a).feasible d x)
    (diff : ¬ (asModel Probe.p b).feasible d x ∨ b.objective d x ≠ a.objective d x) : False := by
  have present := ModelJudge.attainsOfFeasible (asModel Probe.p a) d x valid feasible
  obtain ⟨_, y, hy, hp, hv⟩ := transfer _ _ present
  have same : y = x := congrArg Decision.mk hp
  subst y
  rcases diff with missing | changed
  · exact missing hy
  · exact changed hv"""


def point(roles, number):
    """Each override is a constant table on the published Probe.p dimensions."""
    inputs = [r for r in roles if r.group == "input"]
    decisions = [r for r in roles if r.group != "input"]
    data = {}
    # Focus early trials on a selected plan, unequal costs, and integer-domain boundaries.
    decision_value = {4: 2, 5: -1, 7: 0, 8: 0}.get(number, 1)
    plan = {r.field: decision_value for r in decisions}
    if number in (3, 6, 7):
        for i, role in enumerate(inputs):
            if role.lean_type in ("Bool", "Prop"):
                value = number == 3
            elif number == 3:
                value = 1 + i % 2
            else:
                value = 0 if number == 6 else -1
            data[role.field] = value
    elif number > 8:
        # Perturb a single field, leaving all other entries at the original probe.
        plan = {}
        slot = number - 9
        role = roles[slot % len(roles)]
        value = (2, -1, 0, 3, 4, -2, 5, -3)[(slot // len(roles)) % 8]
        if role.lean_type in ("Bool", "Prop"):
            value = slot // len(roles) % 2 == 1
        (data if role.group == "input" else plan)[role.field] = value
    return {"input_overrides": data, "decision_overrides": plan}


def definition(name, typ, base, overrides, roles):
    entries = []
    for field, value in overrides.items():
        role = roles[field]
        if role.lean_type == "Bool":
            term = "true" if value else "false"
        elif role.lean_type == "Prop":
            term = "True" if value else "False"
        else:
            term = f"({value} : Int)"
        if role.axes:
            term = "fun " + " ".join("_" for _ in role.axes) + " => " + term
        entries.append(field + " := " + term)
    rhs = "{ " + base + " with " + ", ".join(entries) + " }" if entries else base
    return f"def {name} : {typ} Probe.p := {rhs}"


def check_point(pid, field, number, unfold):
    """Every hit is a proof of the negation of the same universal claim."""
    d, x = f"data{number}", f"decision{number}"
    reduce = f"simp only [{unfold}, {d}, {x}, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide"
    a, b = "(Reference.model p)", "(Candidate.model p)"
    if field != "whole":
        args = "d" if field == "accepts" else "d x"
        variables = "(p : Parameter) (d : Data p)" + (" (x : Decision p)" if "x" in args else "")
        relation = "=" if field == "objective" else "↔"
        claim = f"∀ {variables}, {a}.{field} {args} {relation} {b}.{field} {args}"
        at = f"Probe.p {d}" + (" " + x if "x" in args else "")
        tactics = ["  | apply Finding.different", "    intro h",
                   f"    have clash := h {at}",
                   f"    revert clash", f"    {reduce}"]
    else:
        claim = f"∀ p, ModelJudge.Equivalent (asModel p {a}) (asModel p {b})"
        tactics = ["  | apply Finding.different", "    intro eqv",
                   f"    have domain := (eqv Probe.p).2.1 {d}",
                   f"    revert domain", f"    {reduce}"]
        # These two contracts expose their entire single-field decision as the public plan.
        # This proof excludes every possible lift on the other side.
        if pid in ("P0433", "P0198"):
            for source, target, transfer in (("Reference", "Candidate", "mp"), ("Candidate", "Reference", "mpr")):
                tactics += ["  | apply Finding.different", "    intro eqv",
                            f"    apply excludesPlan ({source}.model Probe.p) ({target}.model Probe.p) {d} {x}",
                            f"      (fun plan fee => ((eqv Probe.p).2.2 _ plan fee).{transfer})",
                            f"    all_goals {reduce}"]
    name = f"probe_{number}_{field}"
    body = [f"def {name} : Finding ({claim}) := by", "  first", *tactics, "  | exact .unknown"]
    return name, "\n".join(body)


def search(pid, rows, whole, budget, lean, build, aligned, ast):
    fields = [k for k, v in rows.items() if k != "sense" and v == "unknown"]
    if whole == "unknown":
        fields.append("whole")
    report = {"budget": budget, "additional_instances_checked": 0, "hits": {}}
    if budget == 1 or not fields:
        return report
    roles = list(alignment.ROLES[pid].values())
    by_field = {role.field: role for role in roles}
    unfold = "asModel, Reference.model, Candidate.model"
    if aligned:
        unfold += ", Submission.model, Align.toSubmittedData, Align.toSubmittedDecision"
    if ast:
        unfold += ", ModelAST.eval"
    for start in range(2, budget + 1, 4):
        if not fields:
            break
        commands = ["import Candidate", "import Probe", "open Contract Pilot",
                    "set_option linter.unusedVariables false"]
        if pid == "P0411":
            commands += ["set_option linter.unreachableTactic false", "set_option linter.unnecessarySeqFocus false"]
        if "whole" in fields and pid in ("P0433", "P0198"):
            commands.append(plan_lemma())
        checks, points = {}, {}
        for number in range(start, min(start + 4, budget + 1)):
            pt = points[number] = point(roles, number)
            commands += [definition(f"data{number}", "Data", "Probe.d", pt["input_overrides"], by_field),
                         definition(f"decision{number}", "Decision", "Probe.x", pt["decision_overrides"], by_field)]
            for field in fields:
                name, code = check_point(pid, field, number, unfold)
                commands.append(code)
                checks[name] = (field, number)
        source = "\n".join([*commands, *("#print axioms " + n for n in checks),
                            *(f"#reduce {n}.status" for n in checks)])
        try:
            out = run_lean(lean, build, ["--stdin"], source)
        except TimeoutExpired:
            report["limit"] = "wall-clock"
            break
        except ValueError as exc:
            if "(deterministic) timeout" not in str(exc):
                raise
            report["limit"] = "heartbeats"
            break
        audit(out, list(checks))
        tags = re.findall(r"^(?:Pilot\.)?Status\.(different|unknown)\s*$", out, re.M)
        if len(tags) != len(checks):
            raise ValueError("Incomplete additional counterexample search")
        report["additional_instances_checked"] += len(points)
        for (name, (field, number)), tag in zip(checks.items(), tags):
            if tag == "different" and field not in report["hits"]:
                axiom_line = next(line for line in out.splitlines() if line.startswith(f"'{name}' "))
                report["hits"][field] = {
                    "point": number, "base": ["Probe.p", "Probe.d", "Probe.x"], **points[number],
                    "proof": name, "audit": axiom_line, "source_sha256": sha256(source.encode()).hexdigest(),
                }
        fields = [k for k in fields if k not in report["hits"]]
    return report
