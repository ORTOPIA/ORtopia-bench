"""Compare a formula-meaning submission as one optimization model."""
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import tempfile

from . import submit


def whole_result(receipt, status, *, coordinate_model=None, coordinate_certificate=None):
    reformulation = {
        "criterion": "Reformulation.Obligations",
        "whole": status,
        "certified_obligations": ["sense", "domains", "forward", "backward"] if status == "equivalent" else [],
    }
    if coordinate_certificate:
        reformulation.update(coordinate_model=coordinate_model, coordinate_certificate=coordinate_certificate)
    score = {"equivalent": "correct", "different": "not-passed", "unknown": "unknown"}[status]
    return dict(receipt, mode="whole-only", stage="lean", whole=status, strict_result=score,
                lean={**receipt.get("lean", {}), "reformulation": reformulation})


def evaluate(pid, raw, lean):
    judge = submit.judge
    if pid not in judge.grade.ROWS:
        receipt = submit.evaluate(pid, raw, lean, whole_only=True)
        receipt["mode"] = "whole-only"
        receipt["mapping"].pop("formulas", None)
        return receipt

    trace = {"axes": {}, "symbols": {}}
    report = {"problem": pid, "mode": "whole-only", "submission_sha256": sha256(raw).hexdigest(),
              "mapping": trace, "whole": "not-graded", "strict_result": "not-graded"}
    try:
        doc = judge.unpack(raw)
        fields, expressions = judge.align(pid, doc, trace, whole_only=True)
        groups = defaultdict(list)
        for row in doc["formulas"]:
            groups[row["kind"]].append(expressions[row["id"]])
        # The pilot adapter has named constraint slots. Conjoin the entire
        # submitted feasible set in extra and use the neutral predicate elsewhere.
        formulas = {field: ["true"] for field in judge.grade.ROWS[pid]}
        formulas.update(accepts=judge.conjunction(groups["input"]),
                        extra=judge.conjunction(groups["constraint"]), objective=groups["objective"][0])
        model = {"format": "rco-ast-1", "problem": pid, "sense": doc["sense"],
                 "fields": fields, "formulas": formulas}
        data = json.dumps(model, ensure_ascii=False, separators=(",", ":")).encode()
        with tempfile.TemporaryDirectory() as directory:
            candidate = Path(directory) / "candidate.json"
            candidate.write_bytes(data)
            record = judge.grade.grade(pid, candidate, lean, whole_only=True)
    except judge.Unmapped as error:
        feedback = judge.mapping_feedback.for_return(doc, trace, error, len(judge.alignment.ROLES[pid]))
        return dict(report, stage="mapping-unresolved", reason=str(error), submission_feedback=feedback)
    except judge.alignment.Unresolved as error:
        return dict(report, stage="mapping-unresolved", reason=str(error))
    except (judge.Invalid, judge.ast.ASTError, judge.grade.InvalidSubmission, UnicodeError,
            json.JSONDecodeError, RecursionError) as error:
        return dict(report, stage="invalid-submission", reason=str(error))
    return whole_result(dict(report, lean=record, normalized_sha256=sha256(data).hexdigest()),
                        record["whole"])
