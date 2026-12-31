"""Check integer balances and inactive counts on small network models.

A natural subtraction can truncate a negative difference, and a category
guard can leave an otherwise fixed decision unconstrained. Proposals put a
unit on the affected coordinate. Both require the original admissibility
proof and exclusion of every reference lift of the candidate plan.
"""
import re

from whole import solver_inputs, solver_witness


IMPORTS = solver_witness.IMPORTS
_INACTIVE = re.compile(
    r"\bif\s+(d\.\w+) (\w+)\s*=\s*\.(\w+)\s+then\b[^;]{1,320}?\belse\s+(x\.\w+) \2\s*=\s*0\b"
)
_BALANCE = re.compile(
    r"\b(\w+)\.(\w+) (\w+)\s*\+\s*\1\.(\w+) \3\s*=\s*∑\s+(\w+)\s*,\s*\1\.(\w+) \5 \3\b"
)
_ALIASES = re.compile(r"^abbrev (\w+) \(p : Parameter\) := (.+)$", re.M)


def _record(values):
    return "⟨" + ", ".join(values) + "⟩"


def _constant(f, value):
    return ("fun " + "_ " * len(f.args) + "=> " if f.args else "") + value


def _inactive(reference, inputs, plan):
    for guard, _, active, count in _INACTIVE.findall(reference):
        tag = next((f.result for f in inputs if f.name == guard), "")
        if not re.fullmatch(r"\w+", tag):
            continue
        if not any(f.name == count and f.result in solver_inputs._NAT for f in plan):
            continue
        enum = re.search(r"^inductive " + tag + r" where\s*((?:\|\s*\w+\s*)+)", reference, re.M)
        if enum:
            for member in re.findall(r"\|\s*(\w+)", enum[1]):
                if member != active:
                    return "inactive-count", {guard: "." + member}, {count: "1"}
    return None


def _balance(reference, plan):
    for local, gap, _, term, _, allocated in _BALANCE.findall(reference):
        # Exercise the smaller-total case with one unit of the subtrahend.
        # A linking upper bound may also need one unit in the outer plan.
        for block in plan:
            record = re.fullmatch(r"(\w+) p", block.result)
            if not record:
                continue
            fields = solver_inputs._fields(reference, record[1], local)
            counts = {f.name.split(".")[1] for f in fields if f.result in solver_inputs._NAT}
            if not {gap, term, allocated}.issubset(counts):
                continue
            decision = {block.name + "." + term: "1"}
            cap = re.search(r"\b" + local + r"\." + term + r" (\w+)\s*≤\s*(x\.\w+) \1\b", reference)
            if cap:
                decision[cap[2]] = "1"
            # An order may be fully rejected. Keep a positive unit demand
            # while the per-edge flow and allocated counts stay zero.
            bounds = re.search(
                r"\b0\s*≤\s*" + local + r"\.(\w+) (\w+)\s*∧\s*" + local +
                r"\.\1 \2\s*≤\s*(d\.\w+) \2\b", reference)
            data = {}
            if bounds:
                decision[block.name + "." + bounds[1]] = "1"
                data[bounds[3]] = "1"
            return "natural-balance", data, decision
    return None


def _proposal(reference, compiled):
    if compiled.get("observe") != "x" or not compiled.get("feasible"):
        return None
    params = solver_inputs._fields(reference, "Parameter", "p")
    inputs = solver_inputs._fields(reference, "Input", "d")
    plan = solver_inputs._fields(reference, "Plan", "x")
    if not inputs or not plan or not params or any(f.args or f.result not in solver_inputs._NAT for f in params):
        return None
    profile = _inactive(reference, inputs, plan) or _balance(reference, plan)
    if not profile:
        return None
    name, data, decision = profile
    # In a demand balance, reject a unit instead of relying on zero demand.
    order = re.search(r"∑\s+\w+,\s*x\.\w+\s+\w+\s+\w+\s+\w+\)\s*\+\s*"
                      r"(x\.\w+) (\w+) (\w+)\s*=\s*(d\.\w+) \2 \3\b", reference)
    if order:
        decision.setdefault(order[1], "1")
        data.setdefault(order[4], "1")
    sizes = {f.name: "1" for f in params}
    admission = solver_inputs._admission(reference)
    aliases = {a + " p": t for a, t in _ALIASES.findall(reference)}
    kinds = {f.name: aliases.get(f.result, f.result) for f in inputs}
    for a, _, b in re.findall(r"\b(d\.\w+) (\w+)\s*≠\s*(d\.\w+) \2\b", admission):
        axis = re.fullmatch(r"Fin (p\.\w+)", kinds.get(a, ""))
        if axis and kinds.get(b) == kinds[a]:
            sizes[axis[1]] = "2"
            data[b] = "1"
    # Use distinct endpoints for the directed arcs in a flow balance.
    ends = re.search(r"if (d\.\w+) (\w+) = (\w+) then [^)]{1,80}\)\s*-\s*"
                     r"\(∑ \2,\s*if (d\.\w+) \2 = \3 then", reference)
    if ends and kinds.get(ends[1]) == kinds.get(ends[4]):
        axis = re.fullmatch(r"Fin (p\.\w+)", kinds.get(ends[1], ""))
        if axis and sizes.get(axis[1]) == "2":
            data[ends[4]] = "1"
    for f in inputs:
        if len(f.args) == 1 and re.search(r"∑\s+(\w+),\s*" + re.escape(f.name) + r" \1\)\s*=\s*1", admission):
            data[f.name] = "1"
            axis = re.fullmatch(r"Fin \((p\.\w+)\s*\+\s*1\)", aliases.get(f.args[0], f.args[0]))
            if axis:
                sizes[axis[1]] = "0"

    def value(f):
        kind = kinds.get(f.name, f.result)
        if f.name in data:
            v = data[f.name]
        elif f.name in decision:
            v = decision[f.name]
        elif kind == "Bool":
            v = "false"
        elif kind.startswith("Finset "):
            v = "Finset.univ"
        elif kind in solver_inputs._NAT and f.name.startswith("d.") and not f.args:
            v = "1"
        elif kind in solver_inputs._REAL and f.name.startswith("d.") and len(f.args) <= 1:
            v = "0" if re.search(re.escape(f.name) + r" \w+ = 0\b", admission) else "1"
        elif kind.startswith("Fin ") or kind in solver_inputs._REAL + solver_inputs._NAT:
            v = "0"
        else:
            return None
        return _constant(f, v)

    supplied = [value(f) for f in inputs]
    choices = []
    for field in plan:
        v = value(field)
        if v is None:
            record = re.fullmatch(r"(\w+) p", field.result)
            if not record:
                return None
            row = [value(f) for f in solver_inputs._fields(reference, record[1], field.name)]
            if not row or None in row:
                return None
            v = _constant(field, _record(row))
        choices.append(v)
    if None in supplied:
        return None
    return name, _record(sizes[f.name] for f in params), _record(supplied), _record(choices)


def profile(reference, compiled):
    proposal = _proposal(reference, compiled)
    return proposal[0] if proposal else None


def applicable(reference, compiled):
    return profile(reference, compiled) is not None


def trial(reference, compiled, index=0):
    proposal = _proposal(reference, compiled)
    if not proposal or type(index) is not int or index < 0:
        raise ValueError("invalid count trial")
    _, param, data, plan = proposal
    options = "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
    return options + solver_witness.trial(reference, (param, data), index, plan="exact " + plan)
