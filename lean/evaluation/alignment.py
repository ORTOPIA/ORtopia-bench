"""Deterministic role-based layout alignment for native Lean pilot submissions."""
from dataclasses import dataclass
from hashlib import sha256
import json
import re


@dataclass(frozen=True)
class Role:
    field: str
    group: str
    axes: tuple
    unit: str
    lean_type: str = "p.num.R"


ROLES = {
    "P0029": {
        "item-size": Role("size", "input", ("item","scenario"), "size"),
        "bin-capacity": Role("capacity", "input", ("bin",), "size"),
        "opening-fee": Role("opening", "input", ("bin",), "cost"),
        "assignment-fee": Role("assignmentFee", "input", ("item","bin"), "cost"),
        "scenario-probability": Role("prob", "input", ("scenario",), "probability"),
        "load-bound": Role("bigM", "input", ("bin","scenario"), "size"),
        "risk-limit": Role("epsilon", "input", (), "probability"),
        "valid-bound": Role("validM", "input", (), "truth", "Prop"),
        "open-bin": Role("opened", "output", ("bin",), "indicator"),
        "assign-item": Role("assigned", "output", ("item","bin"), "indicator"),
        "capacity-marker": Role("marked", "aux", ("bin","scenario"), "indicator"),
    },
    "P0432": {
        "measure-contribution": Role("contribution", "input", ("component","measure"), "contribution"),
        "measure-cost": Role("cost", "input", ("measure",), "cost"),
        "required-component": Role("demand", "input", ("component","scenario"), "truth", "Bool"),
        "scenario-probability": Role("prob", "input", ("scenario",), "probability"),
        "risk-limit": Role("epsilon", "input", (), "probability"),
        "select-measure": Role("chosen", "output", ("measure",), "indicator"),
        "cover-component": Role("covered", "aux", ("component",), "indicator"),
        "accept-scenario": Role("met", "aux", ("scenario",), "indicator"),
    },
    "P0433": {
        "route-incidence": Role("incidence", "input", ("customer","route"), "indicator"),
        "route-cost": Role("cost", "input", ("route",), "cost"),
        "select-route": Role("selected", "output", ("route",), "indicator"),
    },
    "P0060": {
        "benefit": Role("benefit", "input", ("category",), "benefit"),
        "resource-rate": Role("rate", "input", ("category",), "resource"),
        "observation": Role("observed", "input", ("scenario","category"), "observed"),
        "resource-total": Role("total", "input", (), "resource"),
        "risk-price": Role("price", "input", (), "riskprice"),
        "active-record": Role("active", "input", ("scenario","record"), "truth", "Bool"),
        "risk-factor": Role("tauRisk", "input", ("scenario","record"), "riskfactor"),
        "allocation-factor": Role("tauAlloc", "input", ("scenario","record","category"), "allocationfactor"),
        "offset-first": Role("tauSeven", "input", ("scenario","record","category"), "adjustment"),
        "offset-second": Role("tauEight", "input", ("scenario","record","category"), "adjustment"),
        "allocate": Role("allocated", "output", ("category",), "amount"),
        "risk-allowance": Role("allowance", "output", (), "allowance"),
        "scenario-appraisal": Role("rho", "aux", ("scenario",), "score"),
    },
    "P0099": {
        "importance": Role("weight", "input", ("observation",), "weight"),
        "sample-class": Role("positive", "input", ("observation",), "truth", "Bool"),
        "feature-presence": Role("present", "input", ("observation","feature"), "indicator"),
        "max-features": Role("limit", "input", (), "count"),
        "choose-feature": Role("chosen", "output", ("rule","feature"), "indicator"),
        "predicted-label": Role("label", "output", ("observation",), "indicator"),
        "clause-acceptance": Role("hits", "aux", ("observation","rule"), "indicator"),
    },
}
AXIS = {"item":"n", "bin":"b", "scenario":"s", "measure":"n", "component":"b",
        "customer":"n", "route":"b", "category":"n", "record":"k",
        "observation":"n", "feature":"f", "rule":"k"}


class Unresolved(ValueError):
    pass


def bindings(pid, source):
    """Metadata is part of the hashed official source and is read before any proof."""
    roles = ROLES[pid]
    pending = []
    for line in source.splitlines():
        if not line.lstrip().startswith("--@"):
            continue
        parts = line.strip().split()
        if len(parts) != 5 or parts[0] != "--@bind":
            raise Unresolved("Expected --@bind FIELD BUSINESS-ROLE AXES UNIT")
        name, key, axes, unit = parts[1:]
        if (not re.fullmatch(r"[a-z][A-Za-z0-9]{0,47}", name) or
            name in {"by","do","fun","let","where","if","then","else","match","end","in","from",
                     "class","axiom","def","theorem","unsafe","partial","abbrev","namespace","open"}):
            raise Unresolved(f"Invalid submitted field name {name!r}")
        order = () if axes == "-" else tuple(axes.split(","))
        if key in {"?input", "?output", "?aux"}:
            options = [k for k,r in roles.items() if r.group == key[1:]]
        elif key in roles:
            options = [key]
        else:
            raise Unresolved(f"Unrecognized business role {key!r}")
        options = [k for k in options if sorted(order) == sorted(roles[k].axes) and unit == roles[k].unit]
        if not options:
            raise Unresolved(f"Incompatible axes or unit for {key}: {axes} {unit}")
        pending.append((name, key, order, unit, options))
    if len(pending) != len(roles):
        raise Unresolved(f"Expected one binding for each of the {len(roles)} business roles; got {len(pending)}")
    # Match metadata only. In particular, never use a proof's success or numerical
    # scores to choose between plausible meanings.
    solutions = []
    pending.sort(key=lambda item: len(item[-1]))
    def match(i, current, used):
        if len(solutions) >= 2:
            return
        if i == len(pending):
            solutions.append(dict(current))
            return
        name, requested, order, unit, options = pending[i]
        for k in options:
            group = roles[k].group
            slot = ("input" if group == "input" else "decision", name)
            if k in current or slot in used:
                continue
            current[k] = {"field":name, "group":group, "axes":order, "unit":unit,
                          "match":"inferred" if requested.startswith("?") else "declared"}
            match(i+1, current, used | {slot})
            del current[k]
    match(0, {}, set())
    if len(solutions) != 1:
        raise Unresolved("No unique one-to-one alignment; declare the business role or correct the metadata")
    return solutions[0]


def arguments(source, destination):
    # Both orders contain exactly the same distinct role IDs.
    if not source:
        return "", ""
    names = {axis:f"i{n}" for n,axis in enumerate(destination)}
    return "fun " + " ".join(names.values()) + " => ", " " + " ".join(names[a] for a in source)


def modules(pid, mapping, contract, rows):
    roles = ROLES[pid]
    structures = {"Data":[k for k,v in roles.items() if v.group == "input"],
                  "Decision":[k for k,v in roles.items() if v.group != "input"]}
    # Copy only the public Form fields; the participant chooses both mathematical
    # expressions and optimization sense. Their own file compiles byte for byte.
    interface = ["import Contract", "namespace SubmissionContract", "open ModelJudge",
                 "abbrev Parameter := Contract.Parameter"]
    for struct, keys in structures.items():
        interface.append(f"structure {struct} (p : Parameter) where")
        for k in keys:
            item = mapping[k]
            typ = " → ".join([f"Fin p.{AXIS[a]}" for a in item["axes"]] + [roles[k].lean_type])
            interface.append(f"  «{item['field']}» : {typ}")
    fields = contract.split("structure Form (p : Parameter) where\n", 1)[1].split("\n\n", 1)[0]
    interface += ["structure Form (p : Parameter) where", fields, "end SubmissionContract"]
    adapter = ["import Submitted", "namespace Align"]
    proofs = []
    for struct, keys in structures.items():
        for forward in (True, False):
            origin, target = ("Contract", "SubmissionContract") if forward else ("SubmissionContract", "Contract")
            name = ("toSubmitted" if forward else "toPublic") + struct
            adapter.append(f"def {name} (p : Contract.Parameter) (x : {origin}.{struct} p) : {target}.{struct} p where")
            for k in keys:
                role, item = roles[k], mapping[k]
                a, b = (role.field, role.axes), (item["field"], item["axes"])
                if not forward:
                    a,b = b,a
                prefix, use = arguments(a[1],b[1])
                adapter.append(f"  «{b[0]}» := {prefix}x.«{a[0]}»{use}")
        for name, outer, inner, side in [
            ("public", "toPublic", "toSubmitted", "Contract"),
            ("submitted", "toSubmitted", "toPublic", "SubmissionContract")]:
            theorem = name + struct + "Roundtrip"
            proofs.append("Align." + theorem)
            adapter += [f"theorem {theorem} (p : Contract.Parameter) (x : {side}.{struct} p) :",
                        f"    {outer}{struct} p ({inner}{struct} p x) = x := by cases x; rfl"]
    adapter += ["end Align", "def Candidate.model (p : Contract.Parameter) : Contract.Form p where",
                "  accepts := fun d => (Submission.model p).accepts (Align.toSubmittedData p d)"]
    adapter.extend(f"  {k} := fun d x => (Submission.model p).{k} (Align.toSubmittedData p d) (Align.toSubmittedDecision p x)"
                   for k in [*rows,"objective"])
    adapter.append("  sense := (Submission.model p).sense")
    native_rows = lambda d,x: " ∧ ".join(f"(Submission.model p).{k} {d} {x}" for k in rows)
    adapter += ["namespace Align", "def native (p : Contract.Parameter) :",
                "    ModelJudge.Model (SubmissionContract.Data p) (Contract.Plan p) p.num.R where",
                "  Raw := fun _ => SubmissionContract.Decision p",
                "  accepts := (Submission.model p).accepts",
                "  feasible := fun d x => " + native_rows("d","x"),
                "  observe := fun d x => (Contract.asModel p (Candidate.model p)).observe (toPublicData p d) (toPublicDecision p x)",
                "  value := (Submission.model p).objective", "  sense := (Submission.model p).sense",
                "theorem preservesInputs (p : Contract.Parameter) (d : Contract.Data p) :",
                "    (Contract.asModel p (Candidate.model p)).accepts d ↔ (native p).accepts (toSubmittedData p d) := Iff.rfl",
                "theorem preservesSense (p : Contract.Parameter) :",
                "    (Contract.asModel p (Candidate.model p)).sense = (native p).sense := rfl",
                "theorem preservesOutcomes (p : Contract.Parameter) (d : Contract.Data p) (q : Contract.Plan p) (v : p.num.R) :",
                "    ModelJudge.Attains (Contract.asModel p (Candidate.model p)) d q v ↔",
                "    ModelJudge.Attains (native p) (toSubmittedData p d) q v := by",
                "  constructor", "  · rintro ⟨hi,x,hx,hq,hv⟩",
                "    refine ⟨hi,toSubmittedDecision p x,hx,?_,hv⟩",
                "    change (Contract.asModel p (Candidate.model p)).observe d (toPublicDecision p (toSubmittedDecision p x)) = q",
                "    rw [publicDecisionRoundtrip]; exact hq",
                "  · rintro ⟨hi,y,hy,hq,hv⟩", "    refine ⟨hi,toPublicDecision p y,?_,hq,?_⟩",
                "    · change " + native_rows("(toSubmittedData p d)","(toSubmittedDecision p (toPublicDecision p y))"),
                "      rw [submittedDecisionRoundtrip]; exact hy",
                "    · change (Submission.model p).objective (toSubmittedData p d) (toSubmittedDecision p (toPublicDecision p y)) = v",
                "      rw [submittedDecisionRoundtrip]; exact hv", "end Align"]
    proofs.extend(["Align.preservesInputs", "Align.preservesSense", "Align.preservesOutcomes"])
    return "\n".join(interface) + "\n", "\n".join(adapter) + "\n", proofs


def manifest_hash(mapping):
    return sha256(json.dumps(mapping, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
