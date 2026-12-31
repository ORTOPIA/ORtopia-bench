"""Probe omitted observations in temporal models.

Use a singleton probability space, and interpret the public modality as
evaluation at that point. All free model primitives still have to meet the
original admission condition. No assumptions about a clock's origin are
added to either side.
"""
import re

from whole import solver_feedback, solver_inputs, solver_witness


IMPORTS = solver_witness.IMPORTS


def _constant(f, value):
    return "(fun " + "_ " * len(f.args) + "=> " + value + ")" if f.args else value


def _event(reference, compiled):
    if (compiled.get("observe") != "x" or solver_witness._private_domain(reference)
            or " = " not in compiled.get("feasible", "")):
        return None
    params = solver_inputs._fields(reference, "Parameter", "p")
    if not params or params[0].result != "Type":
        return None
    world = params[0].name
    inputs = solver_inputs._fields(reference, "Input", "d")
    plans = solver_inputs._fields(reference, "Plan", "x")
    if not plans or any(f.result != "ℝ" for f in plans):
        return None
    modal = [i for i, f in enumerate(inputs)
             if f.args == (world + " → Prop",) and f.result == "Prop"]
    states = [i for i, f in enumerate(inputs)
              if len(f.args) == 4 and "→" in f.args[0] and f.args[1] == world
              and f.args[-1] == "ℝ" and f.result == "ℝ"]
    rows = reference.partition("feasible :=")[2].partition("observe :=")[0]
    clocks = re.findall(r"(d\.\w+) \w+ \w+ \(d\.\w+\b", rows)
    if len(modal) != 1 or len(states) != 1 or not clocks:
        return None
    arrival = [i for i, f in enumerate(inputs)
               if f.name == clocks[0] and f.args[:1] == (world,) and f.result == "ℝ"]
    if not arrival:
        return None
    for param, data in solver_inputs.candidates(reference):
        values = solver_feedback._record(data)
        if len(values) != len(inputs) or not param.startswith("⟨Unit,"):
            continue
        values[modal[0]] = "(fun event => event ())"
        for i in (states[0], arrival[0]):
            values[i] = _constant(inputs[i], "1")
        point = "exact ⟨" + ", ".join(_constant(f, "0") for f in plans) + "⟩"
        return (param, "⟨" + ", ".join(values) + "⟩"), point


def applicable(reference, compiled):
    return _event(reference, compiled) is not None


def trial(reference, compiled, index=0):
    result = _event(reference, compiled)
    if not result or type(index) is not int or index < 0:
        raise ValueError("invalid time-origin trial")
    pair, plan = result
    return solver_witness.trial(reference, pair, index, plan=plan)
