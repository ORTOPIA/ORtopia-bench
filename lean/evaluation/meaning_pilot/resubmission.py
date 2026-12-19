"""Recheck a returned model after its submitter clarifies business descriptions."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import sys

import judge


DOC_LIMIT = 128000


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
                      allow_nan=False).encode("utf-8")


def digest(data):
    return sha256(data).hexdigest()


def reject(pid, code, reason):
    return {"problem": pid, "stage": "resubmission-rejected", "strict_result": "not-graded",
            "whole": "not-graded", "reason_code": code, "reason": reason}


def locked_model(doc):
    model = dict(doc, axes=sorted(doc["axes"]))
    for section in ("symbols", "formulas"):
        model[section] = [{k: v for k, v in entry.items() if k not in ("meaning", "quote")}
                          for entry in doc[section]]
    return model


def edited_paths(before, after):
    """JSON Pointer paths for the changed human-authored descriptions."""
    def pointer_key(key):
        return key.replace("~", "~0").replace("/", "~1")

    paths = ["/axes/" + pointer_key(k) for k in sorted(before["axes"])
             if before["axes"][k] != after["axes"][k]]
    for section in ("symbols", "formulas"):
        for i, (old, new) in enumerate(zip(before[section], after[section], strict=True)):
            for field in ("meaning", "quote"):
                if old.get(field) != new.get(field):
                    paths.append(f"/{section}/{i}/{field}")
    return paths


def whole_revision(pid, before, after):
    """Freeze the mathematical tree and every coordinate already identified on return."""
    from whole import general_terms
    public = judge.public_contract(pid)["coordinates"]
    original = before.get("bindings", {})
    revised = after.get("bindings", {})
    if not isinstance(original, dict) or not isinstance(revised, dict):
        raise ValueError("bindings 必须为对象。")
    def mathematics(doc):
        frozen = {key: val for key, val in doc.items() if key != "bindings"}
        for group in ("axes", "roots"):
            frozen[group] = sorted(doc[group])
        if "formulas" in frozen:
            frozen["formulas"] = [{k: v for k, v in row.items() if k != "meaning"}
                                  for row in frozen["formulas"]]
        return frozen

    math = mathematics(before)
    if canonical(math) != canonical(mathematics(after)):
        raise ValueError("复交须保留数学表达式、方案表示及优化方向。")
    changed = [f"/formulas/{i}/meaning"
               for i, (x, y) in enumerate(zip(before.get("formulas", ()), after.get("formulas", ()), strict=True))
               if x["meaning"] != y["meaning"]]
    for group in ("axes", "roots"):
        for key in sorted(before[group]):
            if before[group][key] != after[group][key]:
                changed.append("/" + group + "/" + key.replace("~", "~0").replace("/", "~1"))
    resolved = {}
    for key in sorted(original.keys() | revised.keys()):
        if key not in revised:
            raise ValueError("复交须保留原有字段。")
        if key in original:
            try:
                fixed = general_terms.Compiler(public, {key: original[key]}).mapping[key]
            except general_terms.Unaligned:
                fixed = None
        else:
            fixed = key if key in public["fields"] else None
        if fixed is not None:
            resolved[key] = fixed
            if original.get(key) != revised[key]:
                if general_terms.Compiler(public, {key: revised[key]}).mapping[key] != fixed:
                    raise ValueError("已对齐字段的业务对应不能在文字复交中更换。")
        if key not in original or original[key] != revised[key]:
            changed.append("/bindings/" + key.replace("~", "~0").replace("/", "~1"))
    return canonical({"math": math, "resolved": resolved}), changed


def needs_revision(result):
    return result.get("submission_feedback", {}).get("action") == "revise_mapping_text"


def resubmit(pid, original_raw, revised_raw, lean, *, verified_return=False):
    """Local callers supply the trusted original file. The HTTP wrapper also checks a token."""
    try:
        original = judge.unpack(original_raw)
        revised = judge.unpack(revised_raw)
        if not isinstance(original, dict) or not isinstance(revised, dict):
            raise ValueError("提交须为 JSON 对象。")
        if original.get("version") != revised.get("version"):
            return reject(pid, "model-changed", "复交须使用与原稿相同的格式。")
        for raw in (original_raw, revised_raw):
            validation = judge.validate_submission(pid, raw)
            if validation["stage"] not in ("valid-syntax", "mapping-unresolved"):
                return reject(pid, "invalid-documents", validation.get("reason", "无效的提交格式"))
        if original.get("version") == "whole-model-1":
            try:
                model, changed = whole_revision(pid, original, revised)
            except ValueError as error:
                return reject(pid, "model-changed", str(error))
        else:
            model = canonical(locked_model(original))
            if model != canonical(locked_model(revised)):
                return reject(pid, "model-changed", "文字复交须保留数学模型。修改数学模型请作为新稿提交。")
            changed = edited_paths(original, revised)
        old_digest = digest(canonical(original))
        new_digest = digest(canonical(revised))
        if old_digest == new_digest:
            return reject(pid, "no-text-change", "请先补充或修改需要澄清的文字说明。")
    except (ValueError, UnicodeError, RecursionError) as error:
        return reject(pid, "invalid-documents", str(error))

    if not verified_return:
        if not needs_revision(judge.evaluate(pid, original_raw, lean)):
            return reject(pid, "original-not-returned", "未确认原稿存在需退回的文字对应问题。")
    result = judge.evaluate(pid, revised_raw, lean, after_clarification=True)
    result["resubmission"] = {"original_document_sha256": old_digest,
                              "revised_document_sha256": new_digest,
                              "locked_model_sha256": digest(model),
                              "edited_paths": changed}
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", choices=sorted(judge.supported_problems()))
    parser.add_argument("original", type=Path)
    parser.add_argument("revised", type=Path)
    parser.add_argument("--lean", default=os.getenv("LEAN_BIN") or shutil.which("lean"))
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    with args.original.open("rb") as original_file, args.revised.open("rb") as revised_file:
        result = resubmit(args.problem, original_file.read(DOC_LIMIT + 1),
                          revised_file.read(DOC_LIMIT + 1), args.lean)
    data = (json.dumps(result, ensure_ascii=False, indent=2) + "\n").encode("utf-8")
    if args.out:
        args.out.write_bytes(data)
    else:
        sys.stdout.buffer.write(data)
