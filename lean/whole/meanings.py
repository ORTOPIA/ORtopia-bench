"""English business annotations shared by the public CLI, HTTP and batch grader."""

from functools import lru_cache
import json
from pathlib import Path
import re

HAN = re.compile(r"[\u3400-\u4dbf\u4e00-\u9fff\U00020000-\U0002a6df]")


@lru_cache(maxsize=1)
def catalogue():
    return json.loads(Path(__file__).with_name("field_meanings.en.json").read_bytes())


@lru_cache(maxsize=1)
def legacy_catalogue():
    """Read only when matching a submission made against an earlier schema."""
    return json.loads(Path(__file__).with_name("field_meanings.zh-CN.json").read_bytes())


# Old English descriptions remain valid only on the exact projection whose
# meaning changed. Keep them out of the public schema and new model prompts.
_REPLAY_LABELS = {
    ("P0193", "WholeReference.Input.toWarehouse", "Private car travel cost from personal origin to warehouse"):
        "Private car travel time to warehouse",
    ("P0075", "WholeReference.Plan.length", "Occupation duration by operation"):
        "Makespan",
    ("P0173", "WholeReference.Input.gridLimit", "Shared limit for purchases and leaf active and reactive power flows"):
        "Grid purchase limit",
    ("P0173", "WholeReference.Input.gridLimit", "Limit on leaf active and reactive power flows"):
        "Grid purchase limit",
    ("P0151", "WholeReference.Input.stockPerCar", "Passenger capacity per car"):
        "Inventory units consumed per car",
    ("P0512", "WholeReference.Input.cap", "Upper bound on promised utility"):
        "Intensity upper bound",
}


def replay_label(pid, key, meaning):
    return _REPLAY_LABELS.get((pid, key, meaning))


def annotate(pid, fields):
    """Only add a label to its own declared projection, never by field order."""
    names = catalogue().get(pid, {})
    if names.keys() != fields.keys():
        raise RuntimeError(f"{pid}: English field catalogue does not match the public contract")
    for key, entry in fields.items():
        entry["meaning"] = names[key]
        # Pilot observation components share these lists with their projections.
        aliases = entry["aliases"]
        aliases[:] = list(dict.fromkeys([names[key], *(a for a in aliases if not HAN.search(a))]))


def description(value, path):
    # Older submissions can still be replayed with their original annotations.
    if not isinstance(value, str) or not (re.search("[A-Za-z]", value) or HAN.search(value)):
        raise ValueError(f"{path} requires a description in English.")


def labels(items, path):
    if not isinstance(items, dict):
        raise ValueError(f"{path} must map local names to their meanings.")
    for key, value in items.items():
        if not key.strip() or len(key) > 256:
            raise ValueError(f"Names in {path} must contain 1 to 256 characters.")
        description(value, f"{path}.{key}")


def descriptions(rows, section):
    if not isinstance(rows, list):
        raise ValueError(f"{section} must be an array of entries with meanings.")
    for i, row in enumerate(rows):
        if not isinstance(row, dict):
            raise ValueError(f"{section}[{i}] must be an object.")
        path = f"{section}[{i}].meaning"
        description(row.get("meaning"), path)
        if section == "formulas" and row["meaning"].strip().casefold() == row.get("kind"):
            raise ValueError(f"{path} must describe the formula beyond its kind.")


def check_legacy(doc):
    if doc.get("version") == "formula-meaning-1":
        labels(doc.get("axes"), "axes")
    descriptions(doc.get("symbols"), "symbols")
    descriptions(doc.get("formulas"), "formulas")


def check_whole(doc):
    if "formulas" not in doc or doc.keys() & {"accepts", "feasible", "value"}:
        raise ValueError("List input conditions, constraints and the objective in formulas with kind, meaning and expr.")
    descriptions(doc["formulas"], "formulas")
    labels(doc.get("axes"), "axes")
    labels(doc.get("roots"), "roots")
    if "raw" not in doc["roots"]:
        raise ValueError("Describe the decision variables in roots.raw.")
    for key in doc["roots"]:
        if not re.fullmatch(r"(raw|parameter|input)(\.(fst|snd))*", key):
            raise ValueError(f"Unknown path in roots ({key}).")
    if not isinstance(doc.get("bindings"), dict):
        raise ValueError("Map each local field name in bindings to its English meaning.")
    for key, claim in doc["bindings"].items():
        if not isinstance(claim, dict) or set(claim) != {"meaning"}:
            raise ValueError(f"bindings.{key} must contain only the meaning from the field table.")
        description(claim["meaning"], f"bindings.{key}.meaning")
