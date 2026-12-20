"""Generate typed alternative points for the Lean plan comparison."""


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
