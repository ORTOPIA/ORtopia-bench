"""Chinese business annotations shared by the public CLI, HTTP and batch grader."""

from functools import lru_cache
import json
from pathlib import Path
import re

HAN = re.compile(r"[\u3400-\u4dbf\u4e00-\u9fff\U00020000-\U0002a6df]")


@lru_cache(maxsize=1)
def catalogue():
    return json.loads(Path(__file__).with_name("field_meanings.zh-CN.json").read_bytes())


def annotate(pid, fields):
    """Only add a label to its own declared projection, never by field order."""
    names = catalogue().get(pid, {})
    if names.keys() != fields.keys():
        raise RuntimeError(f"{pid}: Chinese field catalogue does not match the public contract")
    for key, entry in fields.items():
        entry["meaning"] = names[key]
        entry["aliases"] = list(dict.fromkeys([names[key], *entry["aliases"]]))


def chinese(value, path):
    if not isinstance(value, str) or not HAN.search(value):
        raise ValueError(f"{path} 需要用中文说明业务含义。")


def labels(items, path):
    if not isinstance(items, dict):
        raise ValueError(f"{path} 需要用对象列出本地名称及其中文含义。")
    for key, value in items.items():
        if not key.strip() or len(key) > 256:
            raise ValueError(f"{path} 中的名称不能为空或超过 256 个字符。")
        chinese(value, f"{path}.{key}")


def descriptions(rows, section):
    if not isinstance(rows, list):
        raise ValueError(f"{section} 需要用数组逐项填写中文含义。")
    for i, row in enumerate(rows):
        if not isinstance(row, dict):
            raise ValueError(f"{section}[{i}] 应为对象。")
        chinese(row.get("meaning"), f"{section}[{i}].meaning")


def check_legacy(doc):
    if doc.get("version") == "formula-meaning-1":
        labels(doc.get("axes"), "axes")
    descriptions(doc.get("symbols"), "symbols")
    descriptions(doc.get("formulas"), "formulas")


def check_whole(doc):
    if "formulas" not in doc or doc.keys() & {"accepts", "feasible", "value"}:
        raise ValueError("请用 formulas 逐条提交输入条件、约束和目标函数，每项包含 kind、meaning 和 expr。")
    descriptions(doc["formulas"], "formulas")
    labels(doc.get("axes"), "axes")
    labels(doc.get("roots"), "roots")
    if "raw" not in doc["roots"]:
        raise ValueError("roots.raw 需要说明决策变量的中文含义。")
    for key in doc["roots"]:
        if not re.fullmatch(r"(raw|parameter|input)(\.(fst|snd))*", key):
            raise ValueError(f"roots 中没有这种路径：{key}")
    if not isinstance(doc.get("bindings"), dict):
        raise ValueError("bindings 需要列出每个字段的本地名和中文 meaning。")
    for key, claim in doc["bindings"].items():
        if not isinstance(claim, dict) or set(claim) != {"meaning"}:
            raise ValueError(f"bindings.{key} 请仅填写中文 meaning，由评测器匹配字段。")
        chinese(claim["meaning"], f"bindings.{key}.meaning")
