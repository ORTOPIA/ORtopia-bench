"""Editable fields for the 40 extended contracts.

Only declarations and auxiliary functions belong to the pinned template. Each
field comes from the JSON. A modified term is passed as *data* to MathField,
never inserted into a file as Lean commands. The independent whole-model-1
language stays available without any of these templates.
"""

from __future__ import annotations

import json
from pathlib import Path
import re

from . import late_adapter as late

VERSION = "r20-fields-1"
FIELDS = ("Raw", "accepts", "feasible", "observe", "value", "sense")
_ROW = re.compile(r"(?m)^  (Raw|accepts|feasible|observe|value|sense)[ \t]*:=[ \t]*")
_WORD = re.compile(r"[^\W\d]\w*")
_LEGAL = re.compile(r"[\w \t\n.,:=+*'()<>/@;\[\]|^∧∨→↔¬∀∃∈∉≠≥≤∑∏∫∂⨆⨅⁻⊤⊥⟨⟩⊕↑×÷∅∩∪\-]+")
_COMMON = set("fun let if then else match with forall in true false True False "
              "abs min max Nat Int Real Bool Prop Fin List Option some none "
              "fst snd sum prod ℝ ℤ ℕ _".split())
# Both components are used by the queue/diffusion model. The second formulation
# of P0478 is a supplementary generalisation, outside the main PlanGraph claim.
_NAMES = {"P0507": ("diffusion", "queue"), "P0478": ("primary", "general")}
MATH = Path(__file__).resolve().parents[1] / "MathField.lean"


def _layout(pid):
    from . import r20
    if pid not in r20.supported():
        raise ValueError("No extended contract for this problem")
    folder = late._BASE / "late" / "r20" / pid
    pin = r20._pins()[pid]
    plan = json.loads(late._read(folder / "plan.json", pin))
    if plan["problem"] != pid or plan["round"] != "r20":
        raise ValueError("Wrong contract")
    source = late._read(folder / "Submission.lean", plan["hashes"]["Submission.lean"]).decode()
    names = _NAMES.get(pid, ("primary",))
    rows = list(_ROW.finditer(source))
    if tuple(m[1] for m in rows) != FIELDS * len(names):
        raise ValueError("Unexpected model layout")
    positions = {}
    for i, match in enumerate(rows):
        part, field = names[i // len(FIELDS)], match[1]
        start = match.end()
        finish = source.index("\n", start) if field == "sense" else rows[i + 1].start()
        if pid == "P0163" and field == "observe":
            # The final record update replaces rawSubmitted.observe.
            start = source.index("{rawSubmitted p with observe := ") + len("{rawSubmitted p with observe := ")
            finish = source.index("}", start)
        value = source[start:finish].rstrip()
        if not value:
            raise ValueError("Missing expression")
        positions[(part, field)] = (start, start + len(value))
    return pin, source, positions


def example(pid):
    pin, source, positions = _layout(pid)
    models = {}
    for (part, name), (start, end) in positions.items():
        term = source[start:end]
        if name == "sense":
            term = term.rsplit(".", 1)[-1]
        models.setdefault(part, {})[name] = term
    return dict(version=VERSION, problem=pid, interface="r20", contract_sha256=pin, models=models)


def _safe(text, vocabulary):
    if not isinstance(text, str) or not text.strip() or len(text) > 80000:
        raise ValueError("A field must be one nonempty mathematical term")
    text = text.replace("\r\n", "\n")
    if (not _LEGAL.fullmatch(text) or re.search(r"(?<![\w∑])'", text)
            or any(x in text for x in ("--", "/-", "-/"))):
        raise ValueError("Only mathematical notation is accepted in a field")
    for word in _WORD.findall(text):
        if (word not in vocabulary and not re.fullmatch(r"[a-zA-Zα-ω]\d*", word)):
            raise ValueError("Unknown identifier in this template: " + word[:64])
    return text


def compile_fields(pid, doc):
    pin, source, positions = _layout(pid)
    if (set(doc) != {"version", "problem", "interface", "contract_sha256", "models"}
            or doc["version"] != VERSION or doc["problem"] != pid
            or doc["interface"] != "r20" or doc["contract_sha256"] != pin):
        raise ValueError("Wrong template or problem. Export this contract's example again.")
    data = doc["models"]
    if not isinstance(data, dict) or set(data) != {k[0] for k in positions}:
        raise ValueError("Missing or unknown model component")
    fields = [source[a:b] for a, b in positions.values()]
    vocabulary = _COMMON.union(_WORD.findall(" ".join(fields)))
    changes = []
    edited = []
    for (part, field), (a, b) in positions.items():
        row = data[part]
        if not isinstance(row, dict) or set(row) != set(FIELDS):
            raise ValueError("Each component must provide all six fields")
        old = source[a:b]
        text = row[field]
        if field == "sense":
            if text not in ("min", "max"):
                raise ValueError("Expected min or max")
            term = old.rsplit(".", 1)[0] + "." + text
        elif text == old:
            term = text
        else:
            # Escaping is independent of the language-level term whitelist.
            # Input is consumed only by a single-term parser inside Lean.
            text = _safe(text, vocabulary)
            term = "(ortopiaField% " + json.dumps(text, ensure_ascii=False) + ")"
        if term != old:
            edited.append(part + "." + field)
        changes.append((a, b, term))
    for a, b, term in sorted(changes, reverse=True):
        source = source[:a] + term + source[b:]
    if pid == "P0507":
        # PlanGraph compares one direction on the entire disjoint union.
        # The pinned reference's combine helper fixes that direction to min.
        # Keep the unedited template byte-identical, but never discard an edit.
        if data["diffusion"]["sense"] != data["queue"]["sense"]:
            raise ValueError("The diffusion and queue components must share one optimization direction")
        if "diffusion.sense" in edited:
            call = "WholeReference.combine p (submittedDiffusion p) (Queue.candidate p.nClass)"
            if source.count(call) != 1:
                raise ValueError("Unexpected combined model layout")
            combined = (
                "(show ModelJudge.Model (WholeReference.Input p) (WholeReference.Plan p) "
                "(WholeReference.Value p) from\n    {"
                + call + " with sense := (submittedDiffusion p).sense})"
            )
            source = source.replace(call, combined)
    needs_parser = any(not k.endswith(".sense") for k in edited)
    if needs_parser:
        source = "import MathField\n" + source
    return {"structured_source": source, "edited_fields": edited, "contract_sha256": pin,
            "math_parser": needs_parser, "imports": ()}


def input_contract(pid):
    from . import r20
    if pid not in r20.supported():
        raise ValueError("No extended contract for this problem")
    folder = late._BASE / "late" / "r20" / pid
    plan = json.loads(late._read(folder / "plan.json", r20._pins()[pid]))
    name = "InputContract.lean"
    if name in plan["modules"]:
        return late._read(folder / name, plan["hashes"][name])
    return b"import WholeReference\n"


def replay(pid, work, compiler, receipt):
    """Try the proof modules only on the newly built JSON model and exact refs."""
    from . import r20
    import proof_limits
    import subprocess

    try:
        with proof_limits.attempt_window(150):
            proof, note = late._try(
                pid, "r20", r20._pins()[pid], work, compiler, set(), current_r20=True
            )
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        receipt["structured_replay"] = {"status": "not-applicable", "issue": type(exc).__name__}
        return False
    if proof:
        for key in ("whole", "business_status", "effective_check", "certificate"):
            receipt[key] = proof[key]
        receipt.update(stage="lean", proof_route="r20-current-fields")
        return True
    if note:
        receipt["structured_replay"] = note
    return False
