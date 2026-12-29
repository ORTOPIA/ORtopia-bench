"""Public plan layouts from the published coordinate types and observation convention."""

import json
import re

from . import basis


def _split(text, separator):
    """Split a Lean tuple/product at its outermost commas or product signs."""
    parts = []
    start = depth = 0
    for i, ch in enumerate(text):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif ch == separator and depth == 0:
            parts.append(text[start:i].strip())
            start = i + 1
    return [*parts, text[start:].strip()]


def _unparen(text):
    while text.startswith("(") and text.endswith(")"):
        inner = text[1:-1].strip()
        depth = 0
        for ch in inner:
            depth += (ch == "(") - (ch == ")")
            if depth < 0:
                return text
        text = inner
    return text


def _positions(n):
    return [["snd"] * i + (["fst"] if i < n - 1 else []) for i in range(n)]


def _pilot_aliases(pid, public):
    metadata = basis.LEAN / "evaluation/meaning_pilot"
    extra = json.loads((metadata / "profiles.json").read_bytes()).get(pid)
    if extra:
        fields = [(f["field"], f["group"], f["meaning"], f["axes"]) for f in extra["fields"]]
    else:
        words = json.loads((metadata / "vocab.json").read_bytes())["symbols"][pid]
        fields = [
            (r.field, r.group, words[key], list(r.axes))
            for key, r in basis.pilot.grade.alignment.ROLES[pid].items()
        ]
    for name, group, meaning, axes in fields:
        key = ("Contract.Data." if group == "input" else "Contract.Decision.") + name
        field = public["fields"][key]
        field["aliases"] = list(dict.fromkeys([*field["aliases"], *meaning.split("|")]))
        field["axis_roles"] = axes


def _pilot(pid, public, layout):
    """Decode only public projection expressions, never an objective or constraint."""
    _pilot_aliases(pid, public)
    path = basis.LEAN / "evaluation" / pid / "Contract.lean"
    # Contract.lean is included in the pilot pins checked by the catalogue and kernel.
    text = path.read_text("utf8")
    body = re.search(r"(?m)^  observe := fun (?:d|_) x => (.+)$", text)
    if body is None:
        raise ValueError(f"{pid}: review the updated public observation convention")
    parts = _split(_unparen(body[1].strip()), ",")
    positions = _positions(len(parts))
    if len(layout["components"]) != len(parts):
        raise ValueError(f"{pid}: observation arity differs from declared Plan type")
    terms = []
    for component, part, position in zip(layout["components"], parts, positions, strict=True):
        part = _unparen(part)
        bare = re.fullmatch(r"x\.(\w+)", part)
        masked = re.fullmatch(
            r"fun ([\w ]+) => if d\.(\w+) ([\w ]+) then x\.(\w+) ([\w ]+) else 0", part
        )
        if not bare and not masked:
            raise ValueError(f"{pid}: review the published observation expression")
        field = "Contract.Decision." + (bare[1] if bare else masked[4])
        descriptor = public["fields"][field]
        term = ["field", ["raw"], field]
        component.update(
            path=position,
            decision_coordinate=field,
            aliases=descriptor["aliases"],
            axis_roles=descriptor["axis_roles"],
        )
        if masked:
            indices, mask, mask_indices, selected = (
                masked[1].split(),
                masked[2],
                masked[3].split(),
                masked[5].split(),
            )
            axes = re.findall(r"\bFin p\.(\w+)\s*→", descriptor["type"])
            mask_key = "Contract.Data." + mask
            if (
                mask_key not in public["fields"]
                or indices != selected
                or len(indices) != len(axes)
                or not set(mask_indices) <= set(indices)
            ):
                raise ValueError(f"{pid}: public mask no longer matches its axes")
            component["mask"] = {
                "coordinate": mask_key,
                "axes": [indices.index(i) for i in mask_indices],
                "otherwise": 0,
            }
            test = ["app", ["field", ["input"], mask_key], *(["var", i] for i in mask_indices)]
            term = ["if", test, ["app", term, *(["var", i] for i in indices)], 0]
            for i, axis in reversed(list(zip(indices, axes, strict=True))):
                coordinate = "Contract.Parameter." + axis
                if coordinate not in public["fields"]:
                    raise ValueError(f"{pid}: unknown index in the public Plan")
                term = ["lambda", i, ["Fin", ["field", ["parameter"], coordinate]], term]
        terms.append(term)
    layout.update(
        source=path.relative_to(basis.LEAN.parent).as_posix(),
        source_sha256=basis.pilot.grade.fingerprint(path),
        decision_type=["coordType", "Contract.Decision", ["parameter"]],
        observe_from_decision=terms[0] if len(terms) == 1 else ["tuple", *terms],
    )


def describe(pid, public, folder):
    declared = public["roots"]["plan"]
    if "plan_cases" in public:
        cases = []
        for value in ("false", "true"):
            records = public["plan_cases"][value]
            positions = _positions(len(records))
            cases.append({
                "parameter": value == "true",
                "components": [
                    {"path": pos, "record": rec, "coordinates": public["structures"][rec]["members"]}
                    for pos, rec in zip(positions, records, strict=True)
                ],
            })
        return {"type": declared, "kind": "boolPlanCases", "cases": cases}
    name = declared.split()[0]
    aliases = public["type_notation"]
    chain = []
    shape = name
    while name in aliases and name not in chain:
        chain.append(name)
        shape = _unparen(aliases[name].split(":=", 1)[1].strip())
        head = re.fullmatch(r"([\w.]+)(?: p)?", shape)
        if head is None:
            break
        target = head[1]
        name = target if "." in target else name.rsplit(".", 1)[0] + "." + target
    layout = {"type": declared, "aliases": chain}
    if name in public["structures"]:
        return {
            **layout,
            "kind": "record",
            "record": name,
            "coordinates": public["structures"][name]["members"],
        }
    if name in public["variants"]:
        return {
            **layout,
            "kind": "variant",
            "variant": name,
            "constructors": public["variants"][name]["members"],
        }
    if shape.startswith("Sum "):
        alternatives = [t for t in _split(shape[4:], " ") if t]
        if len(alternatives) == 2:
            namespace = chain[-1].rsplit(".", 1)[0] if chain else ""
            cases = []
            for ctor, typ in zip(("Sum.inl", "Sum.inr"), alternatives, strict=True):
                head = _unparen(typ).split()[0]
                record = head if "." in head else namespace + "." + head
                case = {"constructor": ctor, "type": typ}
                if record in public["structures"]:
                    case.update(record=record, coordinates=public["structures"][record]["members"])
                cases.append(case)
            return {**layout, "kind": "sum", "cases": cases}
    types = _split(shape, "×")
    # In A → B × C the outer type is a function. Only a top-level product
    # with no unparenthesized arrow to its left has positional plan outputs.
    if len(types) > 1 and len(_split(types[0], "→")) > 1:
        types = [shape]
    positions = _positions(len(types))
    layout.update(
        kind="product" if len(types) > 1 else "single",
        components=[{"path": pos, "type": t} for pos, t in zip(positions, types, strict=True)],
    )
    if basis.pilot.has_reference(pid):
        _pilot(pid, public, layout)
    elif pid == "P0074":
        from .submit_profiles import PROFILES

        # This native public product has a reviewed projection in the coordinate profile.
        path = folder / "lean/WholeReference.lean"
        observed = re.search(
            r"(?m)^  observe := fun _ x => \(x\.(\w+), x\.(\w+)\)$", path.read_text("utf8")
        )
        if observed is None or len(types) != 2:
            raise ValueError(f"{pid}: review the updated public portfolio projection")
        labels = {"a": "Portfolio allocation component", "b": "Selected return threshold"}
        for component, field in zip(layout["components"], observed.groups(), strict=True):
            _, axes, _, _, accessor = PROFILES[pid].symbols[field]
            if accessor != "x." + field:
                raise ValueError(f"{pid}: unexpected portfolio observation accessor")
            component.update(aliases=[labels[field]], axis_roles=axes, decision_field=field)
        layout.update(
            source="lean/WholeReference.lean",
            source_sha256=basis.rows.source_digest(path.read_bytes()),
        )
    return layout
