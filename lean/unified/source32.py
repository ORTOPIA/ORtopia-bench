"""List changes between a source document and its submitted encoding.

Inputs are data, never Lean source. Structural markers are prompts for checking
the translation and do not assign or invalidate any mathematical score.
"""
from hashlib import sha256
import json
import re


def _load(data):
    def distinct(items):
        obj = dict(items)
        if len(obj) != len(items):
            raise ValueError("Duplicate JSON keys in manuscript comparison")
        return obj

    obj = json.loads(data, object_pairs_hook=distinct)
    json.dumps(obj, ensure_ascii=False, allow_nan=False).encode("utf-8")
    if not isinstance(obj, dict):
        raise ValueError("Expected one model object")
    return obj


def _items(doc, group):
    rows = doc.get(group, [])
    if not isinstance(rows, list) or any(not isinstance(r, dict) for r in rows):
        raise ValueError("Expected an array of records")
    for r in rows:
        if "id" in r and not isinstance(r["id"], str):
            raise ValueError("Non-string identifier")
    return rows


def _accesses(rows):
    reads = {}
    queue = [r.get("expr") for r in rows if r.get("kind") != "input"]
    while queue:
        term = queue.pop()
        if not isinstance(term, list):
            continue
        if len(term) >= 2 and term[0] == "app":
            f = term[1]
            if (isinstance(f, list) and len(f) == 3 and f[:2] == ["field", ["input"]]
                    and isinstance(f[2], str)):
                reads.setdefault(f[2], set()).add(len(term) - 2)
        queue.extend(term)
    return reads


def _inputs(rows):
    return {f["id"] for f in rows if f.get("kind") == "input" and f.get("id")}


def attach(receipt, source, model):
    """Bind the diagnostics to the exact graded document, even in a mixed batch."""
    if sha256(model).hexdigest() != receipt.get("submission_sha256"):
        raise ValueError("Submission changed since evaluation")
    paper, current = _load(source), _load(model)
    original_rows = _items(paper, "formulas")
    rows = _items(current, "formulas")
    original_inputs = _inputs(original_rows)
    submitted_inputs = _inputs(rows)
    arities = _accesses(rows)
    dimensions = {}
    rational = []
    for sym in _items(paper, "symbols"):
        if sym.get("kind") != "input" or not sym.get("id"):
            continue
        name = sym["id"]
        axes = sym.get("axes")
        if isinstance(axes, list) and name in arities and arities[name] != {len(axes)}:
            dimensions[name] = {"declared_axes": len(axes), "read_arities": sorted(arities[name])}
        if re.search(r"\\mathbb\s*\{?Q|ℚ", str(sym.get("domain", ""))):
            rational.append(name)
    same = json.dumps(paper, sort_keys=True) == json.dumps(current, sort_keys=True)
    receipt["source_audit"] = {
        "source_sha256": sha256(source).hexdigest(),
        "model_sha256": sha256(model).hexdigest(),
        "same_document": same,
        "input_ids_only_in_source": sorted(original_inputs - submitted_inputs),
        "input_ids_only_in_encoding": sorted(submitted_inputs - original_inputs),
        "changed_input_arities": dimensions,
        "source_rational_inputs": sorted(rational),
        "source_sense": paper.get("sense"),
        "encoded_sense": current.get("sense"),
        "unmodified_example": bool(receipt.get("example_based") and not receipt.get("scored_edited_fields", receipt.get("edited_fields"))),
        "limitation": "Identifiers, axes and domains are diagnostics. This does not certify a translation.",
    }
    receipt["manuscript_status"] = "same-document" if same else "translation-not-certified"
    return receipt
