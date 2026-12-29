"""Proof extensions use the same deadline and the freshly elaborated submission."""

import subprocess
import proof_limits


def prove(pid, work, compiler, module, *, interface="default"):
    from . import r9

    notes = []
    if module != "WholeReference":
        return None, notes
    # Semantic lifts use a pinned interpretation of the default contract.
    # They must never silently replace an explicitly selected R20 definition.
    if interface == "default":
        if pid == "P0491":
            from . import r20_evidence

            notes.extend(r20_evidence.diagnostics_default(pid, work, compiler))
        try:
            with proof_limits.attempt_window(900):
                semantic = r9.check_ready(pid, work, compiler)
            if semantic:
                return semantic, notes
        except subprocess.TimeoutExpired:
            notes.append({"route": "semantic", "status": "timeout"})
    from . import templates, late_adapter, indices, history

    if interface == "default":
        from . import direct30, rebind30, separate30, rail30, extras30, typed30, adapt30

        early = (adapt30,) if pid == "P0500" else ()
        for driver in (direct30, rebind30, extras30, typed30, rail30, separate30, *early):
            out = driver.check_ready(pid, work, compiler)
            if not out:
                continue
            notes.extend(out.get("specialized", []))
            if out.get("whole") == "equivalent":
                return out, notes
            if out.get("whole") == "different":
                if out.get("business_status") in {"separated-feasibility", "separated-cost"}:
                    return out, notes
                # Do not turn a disagreement in the observation map into a
                # business verdict. The caller continues with valid decoders.
                notes.append({"graph_refutation": out})
                return None, notes

    difference = indices.check_ready(pid, work, compiler)
    if difference and difference.get("business_status") == "separated-cost":
        return difference, notes
    historical = history.check_ready(pid, work, compiler)
    if historical:
        if historical.get("business_status") in {"separated-cost", "separated-feasibility"}:
            return historical, notes
        if historical.get("whole") == "different":
            difference = historical
        else:
            notes.extend(historical.get("specialized", []))
    rebound = templates.prove(pid, work, compiler, notes)
    if rebound and rebound.get("whole") == "equivalent":
        return rebound, notes
    for bound in (difference, rebound):
        if bound:
            notes.append({"graph_refutation": bound})
    if interface == "default" and not (difference or rebound):
        from . import fixed_transfer

        additional = fixed_transfer.check_ready(pid, work, compiler)
        if additional:
            if additional.get("whole") == "equivalent":
                return additional, notes
            if additional.get("whole") == "different":
                notes.append({"graph_refutation": additional})
            notes.extend(additional.get("specialized", []))
    extra = late_adapter.check_ready(pid, work, compiler)
    if extra and extra.get("whole") == "equivalent":
        return extra, notes
    if extra:
        notes.extend(extra.get("specialized", []))
    return None, notes


def search(pid, work, compiler, interface, compiled, rule, gold, *, scope="default"):
    from . import r10

    if interface[0] == "AllocationVariants":
        from . import fixed_transfer

        evidence = fixed_transfer.check_ready(pid, work, compiler, rule=rule, gold=gold)
        if evidence and evidence.get("whole") in ("equivalent", "different"):
            return evidence["whole"], evidence
    previous = []
    if (
        scope == "default"
        and pid != "P0500"
        and interface[0] in ("AllocationVariants", "WholeReference")
    ):
        from . import adapt30

        richer = adapt30.check_ready(pid, work, compiler, rule=rule, gold=gold)
        if richer:
            if richer.get("whole") == "equivalent":
                return "equivalent", richer
            previous = richer.get("specialized", [])
    try:
        with proof_limits.attempt_window(600):
            verdict, note = r10.search(pid, work, compiler, interface, compiled, rule, gold)
            if previous:
                note["additional_rules"] = previous
            return verdict, note
    except (subprocess.TimeoutExpired, ValueError) as exc:
        return "unknown", {"status": type(exc).__name__}


def capabilities(pid=None):
    """List available proof attempts separately from checks of fixed propositions."""
    import judge
    from pathlib import Path
    from . import r9, r20, templates, library, late_adapter, indices, witnesses, history
    from .r10lib.arithmetic import dims
    from . import (
        field_trials,
        fixed_transfer,
        adapt30,
        direct30,
        rebind30,
        separate30,
        rail30,
        extras30,
        typed30,
    )

    from . import gap31, observables31, real31_extra, r20_evidence, scoped31, semantic32, revised32
    from . import recovery35, domain36, real36, standard36, separation37, reform38
    from . import native39, r20semantic39, scoped39, transfer39
    from . import business, business_proofs
    business_routes = business_proofs.obligations()
    from whole import reviewed_proofs
    math_routes = {p: "numeric-domain" for p in real36.supported()}
    math_routes.update({p: "standard-operators" for p in standard36.supported()})
    math_routes.update({p: "domain-transfer" for p in domain36.supported()})
    math_routes["P0190"] = "r20-same-input-separation"

    derived = adapt30.catalog()
    direct = direct30.routes()
    raw_bridges = rebind30.routes()
    adapters = {(p, rd) for p, v in direct.items() for rd in v}
    registry = {(p, r["round"]) for p, items in fixed_transfer.routes().items() for r in items}
    if adapters.intersection(adapt30.plans()) or (adapters | set(adapt30.plans())) != registry:
        raise ValueError("Proof source registry is incomplete")
    rows = [s for d in derived.values() for li in d.values() for s in li]

    extracted = fixed_transfer.routes()
    field_cases = (set(field_trials.PROFILES) | set(field_trials._VARIANTS)) - set(
        field_trials._SYMBOLIC
    )

    ids = sorted(judge.problem_folders())
    routes = templates.index()
    late = late_adapter.routes()
    fixed = {}
    bridges = {}
    for plan in library.plans():
        key, label = plan.parent.name, plan.parent.parent.name
        fixed.setdefault(key, []).append(label)
        if label == "r20" and label in late.get(key, {}):
            import json

            mode = json.loads(late_adapter._read(plan, late[key][label]))["criterion"]
            if mode in {"strict", "graph"}:
                bridges[key] = mode
    base = Path(__file__).resolve().parent
    r9ids = r9.supported()
    r20ids = r20.supported()
    existing = {"P0431": "whole.business_graph.boundedness", "P0353": "whole.graph_formula"}
    result = {}
    analytic = {
        "P0039": "feasible-domain-graph", "P0059": "positive-time-dispatch",
        "P0347": "delivery-threshold", "P0353": "train-objective",
        "P0432": "binary-flag-transfer",
        "P0475": "joint-equilibrium", "P0491": "marked-arrival-renewal",
        "P0494": "indexed-route-transfer", "P0502": "replacement-counterexample",
    }
    for key in ids:
        attempts = gap31.candidate_scopes(key, routes.get(key, [])) if not pid or pid == key else []
        if key in analytic:
            attempts.append(analytic[key])
        if key in scoped31._TRIGGERS:
            attempts.append("reference-separation")
        if key in real31_extra.EXTRA:
            attempts.append("threshold-witness")
        if key in dims:
            attempts.append("real-graph")
        if key in observables31.TESTS:
            attempts.append("observable-projection")
        recovery = set()
        for probe in attempts:
            route = recovery35.strategy(key, "vehicle-permutation" if probe == "vehicle" else probe)
            if route:
                recovery.add(route[1])
        if key in semantic32._ENCODINGS:
            recovery.add("lossless-decoder")
        if key in reviewed_proofs.COMPLETIONS:
            recovery.add("auxiliary-completion")
        if key == "P0448":
            recovery.add("reversible-objective-sign")
        # A probe advertises a theorem to try, never a grade. The two
        # interfaces need not have the same mathematical input operators.
        default_checks = set()
        if key in native39.SPECS:
            default_checks.add(native39.SPECS[key][0])
        if key in scoped39._ROUTES:
            default_checks.add(scoped39._ROUTES[key][0])
        for probe in attempts:
            scope = "positive-time-policy-separation" if probe == "first-sale" else probe
            if transfer39.applicable(key, scope):
                default_checks.add(transfer39._ROUTES[scope][1])
        r20_checks = set()
        if key in r20semantic39._PHYSICAL:
            r20_checks.add(r20semantic39._PHYSICAL[key][0])
        if key in r20semantic39._EXISTENCE:
            r20_checks.add("feasibility")
        if key in r20semantic39._COST:
            r20_checks.add("strict-bound")
        a = {
            "optimization_probes": {"default": sorted(default_checks), "r20": sorted(r20_checks)},
            "current_probes": sorted(set(attempts)),
            "mathematical_probe": math_routes.get(key),
            "reformulation_probe": reform38.obligation(key) if key in reform38.supported() else None,
            "same_input_separation_probe": (
                key in separation37.supported() or key == "P0190" or
                bool((default_checks | r20_checks) & {"feasibility", "strict-bound", "threshold",
                                                     "attainment", "unbounded"})),
            "full_recovery_probes": sorted(recovery),
            "r20_full_recovery_probes": ["auxiliary-completion"] if key == "P0174" else [],
            "interpreted_graph_probe": key in semantic32.supported(),
            "r20_interpreted_graph_probe": key in revised32._GATES,
            "r20_current_probe": key in r20_evidence._ROUTES,
            "default": True,
            "derived_rounds": sorted(derived.get(key, {})),
            "derived_lemmas": sum(map(len, derived.get(key, {}).values())),
            "operation_generalizations": sum(
                bool(x["generalized"]) for l in derived.get(key, {}).values() for x in l
            ),
            "retargeted_rounds": direct.get(key, []),
            "paper_transfers": raw_bridges.get(key, {}).get("rounds", []),
            "live_separation": key in separate30.CASES or key in rail30.CASES,
            "specific_analytic_transfer": key == "P0500" or key in typed30.routes(),
            "extra_transfers": extras30.routes().get(key, []),
            "current_submission": "whole-model-1",
            "graph_transfer": "bidirectional",
            "reference_rules": ["divisible", "wholeUnits"] if key == "P0462" else ["fixed"],
            "existing_specialization": existing.get(key),
            "r20": key in r20ids,
            "r9_semantic": key in r9ids,
            "history_separation": key in history.CASES - history.REFERENCE_ONLY,
            "history_reference_only": key in history.REFERENCE_ONLY,
            "extra_real_arithmetic": key in dims,
            "candidate_template": key in templates.PILOT,
            "index_separation": key in indices._CASES,
            "targeted_search": [
                r
                for r, path in [("r10", base / "r10lib"), ("r11", base / "r10lib" / "r11")]
                if (path / (key + ".lean")).is_file()
            ],
            "proof_imports": sorted({m["source"] for m in routes.get(key, [])}),
            "proof_origins": sorted({i for m in routes.get(key, []) for i in m["origins"]}),
            "late_rebinding": sorted(late.get(key, {})),
            "late_whole_bridge": bridges.get(key),
            "fixed_source_rounds": sorted(set(fixed.get(key, ())) - set(late.get(key, {}))),
            "live_proof_strategies": [item["round"] for item in extracted.get(key, ())],
            "direct_specialization": fixed_transfer.SCOPES.get(key),
            "field_trials": key in field_cases,
            "symbolic_transfer": key in field_trials._SYMBOLIC,
            "fixed_lemmas": fixed.get(key, []),
            "witness_rounds": (
                (witnesses.hints(key) or {}).get("rounds", []) if not pid or pid == key else []
            ),
        }
        if key in business_routes:
            spec = business_routes[key]
            a["business_obligation"] = dict(interface=spec["interface"], claim=spec["claim"],
                                            required=list(dict.fromkeys(spec["required"])))
        result[key] = a
    return {
        "schema": "ortopia-r30-v1",
        "business_edition": business.EDITION,
        "business_obligations": len(business_routes),
        "specialized_current_problems": len(
            set(direct)
            | set(raw_bridges)
            | set(separate30.CASES)
            | set(rail30.CASES)
            | set(extras30.routes())
            | set(typed30.routes())
            | set(fixed_transfer.SCOPES)
            | {"P0500"}
        ),
        "adaptation_source_groups": len(registry),
        "derived_rule_groups": len(adapt30.plans()),
        "derived_source_targets": len(rows),
        "retargeted_groups": len(adapters),
        "retargeted_problems": len(direct),
        "operation_generalizations": sum(bool(r["generalized"]) for r in rows),
        "operation_generalization_groups": sum(
            any(r["generalized"] for r in li) for d in derived.values() for li in d.values()
        ),
        "projected_rules": sum(r["parts"] for r in rows),
        "paper_transfer_problems": len(raw_bridges),
        "fresh_separation_problems": len(set(separate30.CASES) | set(rail30.CASES)),
        "extra_transfer_problems": len(extras30.routes()),
        "live_transfer_problems": len(ids),
        "mathematical_probes": len(math_routes),
        "proof_required": True,
        "graph_mismatch_alone_refutes_reformulation": False,
        "timeout_seconds": proof_limits.PROOF_SECONDS,
        "default_problems": len(ids),
        "alternate_problems": len(r20ids),
        "template_problems": len(routes),
        "late_rebinding_problems": len(late),
        "fixed_lemma_groups": sum(map(len, fixed.values())),
        "fixed_lemma_problems": len(fixed),
        "late_rebinding_groups": sum(map(len, late.values())),
        "late_whole_bridges": len(bridges),
        "fixed_form_groups": sum(map(len, fixed.values())) - sum(map(len, late.values())),
        "live_strategy_groups": sum(map(len, extracted.values())),
        "live_strategy_problems": len(extracted),
        "field_trial_problems": len(field_cases),
        "symbolic_transfer_problems": len(field_trials._SYMBOLIC),
        "direct_specializations": len(fixed_transfer.SCOPES),
        "fixed_lemmas_are_submission_verdicts": False,
        "history_separation_problems": len(history.CASES - history.REFERENCE_ONLY),
        "index_separation_problems": len(indices._CASES),
        "problems": result if pid is None else {pid: result[pid]},
    }
