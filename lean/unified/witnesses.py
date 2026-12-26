"""Retarget constants and finite-index variation, never old decisions or verdicts.

Only small integers are exported from fixed-form proofs.  The referee constructs
fresh typed records.  Lean must prove input legality, feasibility of one lift and
the impossibility of *all* matching lifts of the opposing model.
"""

from collections import Counter, defaultdict
from functools import lru_cache
import re
import json
from .late_adapter import _read
from . import library
from .r10lib import instances

_HINTS = "d9696a55b132ee55d3833fb0eae6b233b9a048cccfc2f6701c4c8a734d400f77"


@lru_cache(maxsize=1)
def _numbers():
    return json.loads(_read(library.ROOT / "witness_numbers.json", _HINTS))


def hints(pid):
    # The live checker consumes only scalar parameters. The historical proof
    # directory is needed by the independent library audit, never by this lookup.
    return _numbers().get(pid)


def derive_hints(pid):
    """Rebuild the numeric index for regression tests, outside model evaluation."""
    blocks = []
    numbers = Counter()
    assignments = defaultdict(Counter)
    for path in library.plans():
        if path.parent.name != pid:
            continue
        meta = library.load(path)
        if meta["inputs"]:
            continue
        for name in meta["targets"]:
            src = (path.parent / name).read_text(encoding="utf-8-sig")
            # Avoid names, comments, import versions, options and theorem labels.
            src = re.sub(r"(?s)/-.*?-/|(?m:--[^\n]*|^#.*?$|^set_option[^\n]*)", "", src)
            blocks.append(meta["round"])
            for match in re.finditer(r"(?<![.\w])([1-9][0-9]?)(?![.\w])", src):
                n = int(match[1])
                if 2 < n <= 20:
                    numbers[n] += 1
            for match in re.finditer(
                r"(?m)^\s*([A-Za-z][A-Za-z0-9_]*)\s*:=\s*(?:fun [^=\n]+=>\s*)?([0-9]{1,2})\s*$", src
            ):
                if int(match[2]) <= 20:
                    assignments[match[1].lower()][int(match[2])] += 1
    if not blocks:
        return None
    return {
        "rounds": sorted(set(blocks)),
        "bound": numbers.most_common(1)[0][0] if numbers else 2,
        "fields": {k: c.most_common(1)[0][0] for k, c in assignments.items()},
    }


def record(pid, src, name, kind, seed):
    h = hints(pid)
    fs = instances.fields(src, name)
    basic = instances.record(pid, src, name, kind, 2 if seed == 4 else 0)
    if not fs or not basic.startswith("⟨"):
        return basic

    def atom(field, ty):
        token = field.lower()
        args = instances.arrows(ty)
        end = instances.strip(args[-1])
        if kind == "dimension" or end not in {
            "ℕ",
            "Nat",
            "ℤ",
            "Int",
            "ℝ",
            "Real",
            "Rat",
            "ℚ",
            "Bool",
            "Prop",
        }:
            return instances.scalar(pid, field, ty, kind, 2 if seed == 4 else 0)
        indexed = [i for i, t in enumerate(args[:-1]) if instances.strip(t).startswith("Fin ")]
        if not indexed and (end in {"Bool", "Prop"} or token not in h["fields"]):
            return instances.scalar(pid, field, ty, kind, 0)
        args0 = [f"z{j}" for j in range(len(args) - 1)]
        head = "fun " + " ".join(args0) + " => " if args0 else ""
        top = h["fields"].get(token, h["bound"])
        if not indexed:
            return head + str(top)
        i = indexed[-1] if seed == 4 else indexed[0]
        a, b = ("0", str(top)) if kind == "input" else ("0", "1")
        if end == "Bool":
            a, b = "false", "true"
        if end == "Prop":
            a, b = "False", "True"
        if seed == 5:
            a, b = b, a
        return head + f"if z{i}.val = 0 then {a} else {b}"

    return "⟨" + ", ".join(atom(n, t) for n, t in fs) + "⟩"


def trials(pid, src):
    h = hints(pid)
    if not h:
        return
    for seed in [4, 5]:
        block = instances.test(pid, src, seed, None, record=record)
        yield "indexed-" + "-".join(h["rounds"]) + "-" + str(seed), block
