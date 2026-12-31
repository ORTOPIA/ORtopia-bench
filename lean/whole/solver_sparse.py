"""Vary a single public field of a projected plan at a time.

An input case split can remove an equation on a public coordinate even
when the balance equation looks correct. The zero private lift below is
used only on the attainable side of a Lean counterexample.
"""
import re

from whole import solver_inputs as inputs


def _alternatives(reference, data):
    """Use nullary cases explicitly declared in a trusted, closed enum."""
    if "(by constructor)" not in data:
        return
    enums = re.findall(
        r"(?m)^inductive ([A-Za-z]\w*) where[ \t]*\n?((?:\s*\|[ \t]*[A-Za-z]\w*[ \t]*)+)$",
        reference)
    if len(enums) != 1:
        return
    name, cases = enums[0]
    choices = re.findall(r"\|[ \t]*([A-Za-z]\w*)", cases)
    for case in reversed(choices[1:]):
        if all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", n) for n in (name, case)):
            yield data.replace("(by constructor)", "WholeReference." + name + "." + case, 1)


def _single(field, active):
    if field.result == "Bool":
        term = "true" if active else "false"
    else:
        term = "1" if active else "0"
    if field.args:
        term = "(fun " + "_ " * len(field.args) + "=> " + term + ")"
    return term


def proposals(reference, compiled, param, data):
    if (compiled.get("observe") != "(Prod.fst x)"
            or not compiled.get("raw_type", "").startswith("((GPlan p) × ")
            or not re.search(r"Raw\s*:=\s*fun _ => Plan p\b", reference)):
        return
    source = re.sub(r"--[^\n]*", "", reference)
    fields = inputs._fields(source, "Plan", "x")
    kinds = inputs._REAL + inputs._NAT + inputs._INT + ("Bool",)
    if not fields or any(f.result not in kinds for f in fields):
        return
    # Prioritize fields pinned to zero in at least one branch. Only the
    # reference determines the constants and field positions in the term.
    guards = " ".join(re.sub(r"[()]", " ", source.partition("structure Plan")[2]).split())
    def order(i):
        f = fields[i]
        zero = re.search(re.escape(f.name) + r"(?: [\w.]+){0,4} = 0\b", guards)
        return (not bool(zero), len(f.args), i)

    slots = sorted(range(len(fields)), key=order)
    alt = next(_alternatives(source, data), None)
    for i in slots:
        public = ", ".join(_single(f, j == i) for j, f in enumerate(fields))
        term = "exact ⟨⟨" + public + "⟩, 0⟩"
        if alt is not None:
            yield (param, alt), term, "branch-coordinate"
        yield (param, data), term, "single-coordinate"
