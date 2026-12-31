"""Bounded retries for pinned whole-model proofs, never for submitter tactics.

Use only the *shape* of the evaluator's generated Submission.lean.  No part of
it (or of a compiler diagnostic) is copied into a proof.  The witness, proof
prefix and any names used for simplification come from the checked registry.
All attempts must be re-elaborated against the live models by continuation.
"""

import re


def _imports(source, names):
    return "".join("import " + n + "\n" for n in sorted(names)
                   if "import " + n not in source.splitlines()) + source


def _projections(expr):
    """Paths in the right-associative conjunctions produced by general_terms."""
    todo = [("", expr)]
    found = []
    while todo and len(found) < 48:
        path, part = todo.pop()
        if len(path) > 132:
            continue
        part = part.strip()
        # Each n-ary 'and' has its own parentheses. In particular, never split
        # the body of a quantifier/implication, nor arguments of other calls.
        if part.startswith("(") and part.endswith(")"):
            depth = 0
            start = 1
            pieces = []
            for i in range(1, len(part) - 1):
                ch = part[i]
                if ch in "([{⟨":
                    depth += 1
                elif ch in ")]}⟩":
                    depth -= 1
                elif ch == "∧" and depth == 0:
                    pieces.append(part[start:i])
                    start = i + 1
            if pieces:
                pieces.append(part[start:-1])
                for i in reversed(range(min(len(pieces), 48))):
                    todo.append((path + ".2" * i + (".1" if i + 1 < len(pieces) else ""),
                                 pieces[i]))
                continue
        # Check public-only rows before attempting elimination of auxiliaries.
        found.append(("Prod.snd x" in part, len(part), path))
    return [p for _, _, p in sorted(found)]


def _layout(submission):
    raw = re.search(r"(?m)^  Raw := fun d => (.+)$", submission)
    rows = re.search(r"(?m)^  feasible := fun d x => (.+)$", submission)
    obs = re.search(r"(?m)^  observe := fun d x => (.+)$", submission)
    if not raw or not rows or not obs:
        return None
    if raw[1] == "(GPlan p)" and obs[1] == "x":
        pair = False
    elif raw[1].startswith("((GPlan p) × ") and obs[1] == "(Prod.fst x)":
        pair = True
    else:
        return None
    return pair, _projections(rows[1])


def _simp_names(prefix):
    # Only nullary data definitions from the pinned proof, not theorem names
    # or presentation labels. These are never taken from Submission.lean.
    names = re.findall(
        r"(?m)^(?:private +)?(?:def|abbrev) +([A-Za-z]\w*) *: *(?:WholeReference\.)?"
        r"(?:Parameter|Input|Plan|Decision)\b", prefix)
    return ", ".join(dict.fromkeys([
        *names, "Fin.forall_fin_succ", "Fin.exists_fin_succ", "Fin.sum_univ_succ",
    ]))


_INTRO = re.compile(
    r"(?m)^(?P<pad> +)(?P<bullet>· )?(?P<kind>obtain|rintro) +⟨[^\n]+?⟩"
    r"(?P<rhs> *:= *\(\([^\n]+?\)\.2 [^\n]+?(?:\n +[^\n]+?)?\.mp *(?:\n +)?⟨[^\n]+⟩)? *$"
)


def _refutation(source, pair, paths):
    """Keep the certified input and reference decision. Reprove nonreachability.

    Specialize the public observation by substitution *only when Lean proves
    that substitution valid*. The private coordinates remain arbitrary. An
    impossible objective or even a single contradictory row suffices.
    """
    if not re.search(r"(?m)^theorem verified\s*:\s*¬", source):
        return None
    for m in reversed(list(_INTRO.finditer(source))):
        prefix = source[:m.start()]
        if m["kind"] == "obtain":
            if not m["rhs"]:
                continue
        elif not ("PlanGraph.refOnly" in prefix or "¬ PlanGraph.Reachable (submitted" in prefix):
            continue
        # Replace the final elimination only. Never remove subsequent lemmas.
        end = re.search(r"(?m)^\S", source[m.end():])
        if not end:
            continue
        after = source[m.end()+end.start():]
        if not re.match(r"(?:#print|end\b|(?:private )?(?:theorem|lemma)\b)", after):
            continue
        # An explicit expansion of Reachable may have hard-coded the *old*
        # private type. Let rintro infer it from the theorem statement instead.
        prefix = re.sub(r"(?ms)^  change ¬ ∃ [^\n]+(?:\n    [^\n]+)*\n\Z", "", prefix)
        # Some proofs factored the old projection into a local lemma 'bad'.
        # Do not retain an ill-typed unused lemma when replacing its sole use.
        if re.search(r"(?m)^ +exact bad \w+", source[m.end():m.end()+end.start()]):
            prefix = re.sub(r"(?ms)^theorem bad [^\n]+:= by\n(?: +[^\n]*\n)+(?=end\b)",
                            "", prefix)
        args = _simp_names(prefix)
        raw = "⟨retryPlan, retryAux⟩" if pair else "retryPlan"
        indent = m["pad"] + ("  " if m["bullet"] else "")
        intro = (m["pad"] + (m["bullet"] or "") + m["kind"] + " ⟨" + raw +
                 ", retryRows, retryObs, retryValue⟩" + (m["rhs"] or ""))
        lines = [
            "try dsimp only [submitted, WholeReference.model] at retryObs",
            "try subst retryPlan",
            "first",
            "| ortopia_try 150000 => norm_num [submitted, WholeReference.model, " +
            args + "] at retryValue",
            "| ortopia_try 230000 => norm_num [submitted, " + args + "] at retryRows",
        ]
        # ortopia_try rolls back unless **all** goals have actually closed.
        for path in paths[:32]:
            lines.append("| ortopia_try 90000 => (have retryCell := retryRows" +
                         path + "; norm_num [" + args + "] at retryCell)")
        # Separately true-looking inequalities may conflict once private
        # coordinates are shared. Keep this more expensive check for last.
        lines.append("| ortopia_try 280000 => (norm_num [submitted, " + args +
                     "] at retryRows; first | omega | linarith only [retryRows])")
        lines.append('| fail "no contradiction on the current observation fibre"')
        return prefix + intro + "\n" + "".join(indent + s + "\n" for s in lines) + "\n" + after
    return None


def alternatives(source, submission, error):
    """At most one import repair and one witness repair; no recursive retries."""
    dependencies = set()
    if re.search(r"(?:SupSet|InfSet|ConditionallyCompleteLinearOrder) ℝ|"
                 r"unknown (?:constant|identifier) '(?:le_csSup|csSup_le|csInf_le|le_csInf)'", error):
        dependencies.add("Mathlib.Data.Real.Archimedean")
    if re.search(r"unknown (?:constant|identifier) 'Finset.sum_(?:nonneg|le_sum|pos)'", error):
        dependencies.add("Mathlib.Algebra.Order.BigOperators.Group.Finset")
    repaired = _imports(source, dependencies)
    if repaired != source:
        yield "mathlib-dependencies", repaired
    layout = _layout(submission)
    if layout is None:
        return
    pair, paths = layout
    current = _refutation(repaired, pair, paths)
    if current:
        yield "current-observation-fibre", _imports(current, {
            "GraphTransfer", "Mathlib.Algebra.BigOperators.Fin",
            "Mathlib.Tactic.NormNum", "Mathlib.Tactic.Linarith",
        })
    elif not pair and "PlanGraph.candOnly" in repaired:
        # A former (publicPlan, auxiliary, ...) candidate can be tested as a
        # direct public plan. Its entire feasibility proof must still succeed.
        direct = re.sub(r"(?m)^(def \w+ : \(submitted \w+\)\.Raw \w+ := )"
                        r"\(([A-Za-z]\w*),[^\n]+\)$", r"\1\2", repaired)
        if direct != repaired:
            yield "direct-candidate", direct
