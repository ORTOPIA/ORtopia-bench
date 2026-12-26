"""Run each proof branch as a separate theorem. No unknown fallback, no verdict by identifier."""

import re, textwrap
from whole import transfer_extensions as tr, graph_arithmetic as ar
from whole.open_helpers import TACTIC


def branches(k, prefix, gold):
    imp, helper, body = tr.alternatives(k)
    if "ortopia_open " in helper + body:
        helper = TACTIC + helper
    if "GraphSteps." in body and "namespace GraphSteps" not in helper:
        helper += ar.STEPS
    top = prefix(k, gold) + helper + "\n"
    chunks = re.split(r"(?m)^  \| ortopia_try \d+ =>\s*\n", body)
    for j, ch in enumerate(chunks):
        if not ch.strip():
            continue
        cm = re.match(r"\s*apply Pilot\.Finding\.(different|equivalent)\s*\n", ch)
        if not cm:
            continue
        bad = cm[1] == "different"
        sig = ("¬ " if bad else "") + "(∀ p, PlanGraph.Equivalent (gold p) (submitted p))"
        body = textwrap.indent(textwrap.dedent(ch[cm.end() :]), "  ")
        body = re.sub(r"ortopia_try (\d+)", lambda m: "ortopia_try " + str(3 * int(m[1])), body)
        yield ("Negative" if bad else "Positive") + str(
            j
        ), top + "theorem fullClaim : " + sig + " := by\n" + body + "\nend\n#print axioms fullClaim\n#check fullClaim\n"
