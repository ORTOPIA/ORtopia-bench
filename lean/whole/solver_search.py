"""Optional bounded proof search for a typechecked whole-model pair.

The caller supplies the standard kernel runner. Even on a timeout no trace
from an unsuccessful Lean process may be used as a certificate.
"""
from hashlib import sha256
from itertools import islice
from whole import solver_new_transfer, solver_scope_transfer
from whole import solver_stage_bounds, solver_stage_flow, solver_stage_policy

import proof_limits
from whole import (solver_access, solver_adapted, solver_advance_cost, solver_advertising,
                   solver_allocation, solver_auxiliary,
                   solver_binary_product,
                   solver_before_dispatch, solver_berth, solver_boundary_rows, solver_capacity, solver_cardinality,
                   solver_complex, solver_conic, solver_credit, solver_cut, solver_derive, solver_deviation,
                   solver_depot_image, solver_dirac, solver_dispatch, solver_distribution, solver_dynamics,
                   solver_eligibility, solver_empty_mask, solver_endpoint_ray, solver_endpoint_share,
                   solver_event_clock, solver_exhausted, solver_feedback, solver_fleet_power,
                   solver_flight_slots, solver_fold, solver_gaps, solver_gates,
                   solver_gaussian_menu, solver_grid_envelopes, solver_hinge, solver_history, solver_inactive,
                   solver_initial_wait, solver_inputs, solver_instant,
                   solver_journey,
                   solver_lag, solver_lane_guard, solver_law, solver_linked, solver_market,
                   solver_maskcost, solver_masked_rows, solver_network, solver_normalize, solver_null_type,
                   solver_offer_value, solver_offline_dispatch, solver_onehot, solver_optional,
                   solver_operations, solver_order_domain, solver_ordered_service, solver_orientation,
                   solver_parcel, solver_partition,
                   solver_partition_count, solver_passes, solver_path_pricing, solver_paths,
                   solver_piecewise_path, solver_pilot, solver_platoon, solver_policy, solver_precedence, solver_profiles,
                   solver_projected_rows, solver_projection, solver_projection_edge, solver_recursion,
                   solver_ramp, solver_rates, solver_resource, solver_return_wait, solver_rewrite, solver_road_capacity,
                   solver_routes, solver_rows, solver_sections,
                   solver_service_mode, solver_slots, solver_spec_lane, solver_staff, solver_startup, solver_stopping,
                   solver_storage, solver_successor,
                   solver_tables, solver_terminal, solver_totals,
                   solver_transfer, solver_transit, solver_transport, solver_tree, solver_triangular,
                   solver_trips, solver_truncated, solver_uncertainty, solver_unload,
                   solver_vertices, solver_wait_arc, solver_window, solver_witness, solver_zero_distance)


def _header(prefix, imports):
    return ("".join(f"import {i}\n" for i in dict.fromkeys(imports)) + prefix
            + "def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := "
              "WholeReference.model p\n")


def _run(check, compiler, work, source, samples=0):
    # A local timeout is recoverable. Never reset the evaluator's outer clock.
    with proof_limits.attempt_window(45):
        status, detail, issue = check(compiler, work, source, samples)
    if issue == "timeout" and not proof_limits.expired():
        issue = "attempt-timeout"
    trace = {"status": status, "source_sha256": sha256(source.encode()).hexdigest()}
    if issue:
        trace["issue"] = issue
        trace["status"] = status = "unknown"
        detail = None
    return status, detail, trace


def separate_allocation(check, compiler, work, prefix, compiled):
    """Refute an existential over the conventions. Never infer agreement."""
    if not solver_allocation.applicable(compiled) or proof_limits.expired():
        return "unknown", {}
    proof_limits.mark_phase("solver-allocation")
    status, _, entry = _run(check, compiler, work, solver_allocation.source(prefix))
    return ("different" if status == "different" else "unknown"), {"allocation": entry}


def prove_contract(check, compiler, work, prefix):
    """Use the pilot's original operations and pinned reference definitions."""
    proof_limits.mark_phase("solver-contract")
    status, _, entry = _run(check, compiler, work, solver_pilot.source(prefix))
    trace = {"pilot": entry}
    if status == "unknown" and not audit_error(trace) and not proof_limits.expired():
        contract, reference = work / "Contract.lean", work / "Reference.lean"
        if contract.is_file() and reference.is_file():
            laws, ref = contract.read_text(encoding="utf-8"), reference.read_text(encoding="utf-8")
            for name, generator in (("masked-sum", solver_pilot.masked_transfer),
                                    ("indicator-domain", solver_pilot.indicator_transfer)):
                body = generator(laws, ref)
                if not body:
                    continue
                proof_limits.mark_phase("solver-" + name)
                status, _, trace[name] = _run(check, compiler, work, prefix + body)
                if status != "unknown" or audit_error(trace) or proof_limits.expired():
                    return status, trace
            proposal = solver_operations.propose(laws, ref)
            if proposal:
                name, body = proposal
                proof_limits.mark_phase("solver-" + name)
                status, _, trace[name] = _run(check, compiler, work, prefix + body)
    return status, trace


def prove(check, compiler, work, prefix, reference, compiled):
    """Presolve candidates must prove equality of both *entire* graphs."""
    trace = {}
    for name, strategy, applicable in (
            ("assignment-bits", solver_new_transfer, solver_new_transfer.applicable),
            ("scope-separation", solver_scope_transfer, solver_scope_transfer.applicable),
            ("endpoint-bounds", solver_stage_bounds, solver_stage_bounds.applicable),
            ("completion-bound", solver_stage_flow, solver_stage_flow.applicable),
            ("policy-domain", solver_stage_policy, solver_stage_policy.applicable),
            ("fold", solver_fold, solver_fold.applicable),
            ("projected_rows", solver_projected_rows, solver_projected_rows.applicable),
            ("conic", solver_conic, solver_conic.applicable),
            ("complex", solver_complex, solver_complex.applicable),
            ("route-fold", solver_routes, solver_routes.applicable),
            ("trip-chain", solver_trips, solver_trips.applicable),
            ("journey", solver_journey, solver_journey.applicable),
            ("empty-mask", solver_empty_mask, solver_empty_mask.applicable),
            ("parcel-support", solver_parcel, solver_parcel.applicable),
            ("hinge", solver_hinge, solver_hinge.applicable),
            ("lag", solver_lag, solver_lag.applicable),
            ("dynamics", solver_dynamics, solver_dynamics.applicable),
            ("platoon", solver_platoon, solver_platoon.applicable),
            ("successor", solver_successor, solver_successor.applicable),
            ("resource-order", solver_resource, solver_resource.applicable),
            ("block-index", solver_precedence, solver_precedence.applicable),
            ("stopping", solver_stopping, solver_stopping.applicable),
            ("transit", solver_transit, solver_transit.applicable),
            ("tree-mass", solver_tree, solver_tree.applicable),
            ("room-slots", solver_slots, solver_slots.applicable),
            ("staffing", solver_staff, solver_staff.applicable),
            ("piecewise-path", solver_piecewise_path, solver_piecewise_path.applicable),
            ("before-dispatch", solver_before_dispatch, solver_before_dispatch.applicable),
            ("partition-count", solver_partition_count, solver_partition_count.applicable),
            ("order-domain", solver_order_domain, solver_order_domain.applicable),
            ("uncertainty", solver_uncertainty, solver_uncertainty.applicable),
            ("passes", solver_passes, solver_passes.applicable),
            ("path-pricing", solver_path_pricing, solver_path_pricing.applicable),
            ("exhausted", solver_exhausted, solver_exhausted.applicable),
            ("depot-image", solver_depot_image, solver_depot_image.applicable),
            ("flight-slots", solver_flight_slots, solver_flight_slots.applicable),
            ("spec-lane", solver_spec_lane, solver_spec_lane.applicable),
            ("fleet-power", solver_fleet_power, solver_fleet_power.applicable),
            ("advertising", solver_advertising, solver_advertising.applicable),
            ("grid-envelopes", solver_grid_envelopes, solver_grid_envelopes.applicable),
            ("offline-dispatch", solver_offline_dispatch, solver_offline_dispatch.applicable),
            ("return-wait", solver_return_wait, solver_return_wait.applicable),
            ("advance-cost", solver_advance_cost, solver_advance_cost.applicable),
            ("gaussian-menu", solver_gaussian_menu, solver_gaussian_menu.applicable),
            ("inactive", solver_inactive, solver_inactive.applicable),
            ("credit", solver_credit, solver_credit.applicable),
            ("access", solver_access, solver_access.applicable),
            ("startup", solver_startup, solver_startup.applicable),
            ("ramp", solver_ramp, solver_ramp.applicable),
            ("event-budget", solver_distribution, solver_distribution.applicable),
            ("adapted", solver_adapted, solver_adapted.applicable),
            ("stream-law", solver_law, solver_law.applicable),
            ("partition", solver_partition, solver_partition.applicable),
            ("storage", solver_storage, solver_storage.applicable),
            ("policy", solver_policy, solver_policy.applicable),
            ("totals", solver_totals, solver_totals.applicable),
            ("binary-product", solver_binary_product, solver_binary_product.applicable),
            ("auxiliary", solver_auxiliary, solver_auxiliary.equivalence_applicable)):
        if applicable(reference, compiled):
            proof_limits.mark_phase("solver-" + name)
            source = _header(prefix, strategy.IMPORTS) + strategy.source(reference, compiled)
            status, _, trace[name] = _run(check, compiler, work, source)
            if status != "unknown" or audit_error(trace) or proof_limits.expired():
                return status, trace
    # Both spellings occur in elaborated public plans. This only selects a
    # tactic. A projection or an unrelated raw type must not take this path.
    if (compiled.get("raw_type") in ("(GPlan p)", "(WholeReference.Plan p)")
            and compiled.get("observe") == "x"):
        proof_limits.mark_phase("solver-transfer")
        body = solver_transfer.source(["WholeReference.model"], solver_transfer.helpers(reference), compiled)
        source = _header(prefix, solver_transfer.IMPORTS) + body
        status, _, trace["transfer"] = _run(check, compiler, work, source)
        if status != "unknown" or audit_error(trace) or proof_limits.expired():
            return status, trace
        for name, strategy in (("recursion", solver_recursion), ("vertices", solver_vertices),
                               ("guarded_rows", solver_rows), ("maskcost", solver_maskcost),
                               ("linked", solver_linked), ("deviation", solver_deviation),
                               ("window", solver_window), ("capacity", solver_capacity),
                               ("gaps", solver_gaps), ("transport", solver_transport),
                               ("indicators", solver_normalize), ("assignment", solver_cardinality),
                               ("onehot", solver_onehot), ("rewrite", solver_rewrite),
                               ("arithmetic", solver_derive), ("sections", solver_sections)):
            if strategy.applicable(reference, compiled):
                proof_limits.mark_phase("solver-" + name)
                source = _header(prefix, strategy.IMPORTS) + strategy.source(reference, compiled)
                status, detail, trace[name] = _run(check, compiler, work, source)
                if name == "sections" and detail is not None:
                    trace[name]["components"] = detail
                if status != "unknown" or audit_error(trace) or proof_limits.expired():
                    return status, trace
    return "unknown", trace


def audit_error(trace):
    for attempt in trace.values():
        issue = attempt.get("issue", "")
        if issue.startswith("certificate-audit-error:"):
            return issue
    return None


def _selected_reference(work, reference):
    """Expose the pinned implementation of an alias to a proposal generator.

    This is only for recognizing field layouts. No text is added to the
    Lean imports, which continue to bind the original wrapper.
    """
    if work is not None and "import SelectedModel" in reference.splitlines():
        selected = work / "SelectedModel.lean"
        if selected.is_file():
            return reference + "\n" + selected.read_text(encoding="utf-8")
    return reference


_STRUCTURED_PROBES = (solver_terminal, solver_rates, solver_paths, solver_network, solver_tables,
                      solver_masked_rows, solver_history, solver_market, solver_berth,
                      solver_event_clock, solver_null_type, solver_endpoint_share, solver_offer_value,
                      solver_road_capacity, solver_initial_wait, solver_lane_guard, solver_unload,
                      solver_ordered_service)


def prioritize(work, reference, compiled):
    """Prefer a bounded search when the model has a known structured formulation.

    The selector changes order only. No status or proof is taken from the
    selector, a previous run, or the identity of the problem.
    """
    transfers = (solver_new_transfer, solver_scope_transfer,
                 solver_stage_bounds, solver_stage_flow, solver_stage_policy,
                 solver_tree, solver_slots, solver_staff, solver_piecewise_path, solver_before_dispatch,
                 solver_partition_count, solver_order_domain, solver_uncertainty, solver_passes,
                 solver_path_pricing, solver_exhausted, solver_depot_image,
                 solver_flight_slots, solver_spec_lane, solver_fleet_power, solver_advertising,
                 solver_grid_envelopes, solver_offline_dispatch, solver_return_wait, solver_advance_cost,
                 solver_gaussian_menu,
                 solver_ramp, solver_stopping, solver_credit, solver_inactive,
                 solver_access, solver_precedence, solver_transit)
    return (any(s.applicable(reference, compiled) for s in (*transfers, *_STRUCTURED_PROBES))
            or solver_gates.applicable(_selected_reference(work, reference), compiled))


def search_fixed(check, compiler, work, prefix, reference, compiled, budget, counts):
    """Run each bounded block once, sharing the referee's budget and audit trail."""
    status, trace = prove(check, compiler, work, prefix, reference, compiled)
    for name in ("separation", "profiles", "feedback"):
        if status != "unknown" or audit_error(trace) or proof_limits.expired():
            break
        status, block = separate(
            check, compiler, work, prefix, reference, compiled, budget // 8,
            diversify=name == "profiles", previous=trace if name == "feedback" else None)
        if block:
            trace[name] = block
            for key in ("attempted", "completed", "constructible_inputs", "admitted_inputs"):
                counts[key] += block.get(key, 0)
    if trace:
        counts["solver_search"] = trace
    return status, audit_error(trace)


def separate(check, compiler, work, prefix, reference, compiled, limit, *, diversify=False, previous=None):
    """An optional block of targeted samples, charged to the seed budget."""
    if limit <= 0 or proof_limits.expired():
        return "unknown", {}
    pairs = solver_inputs.candidates(reference)
    gate_reference = reference
    extra = []
    if previous is not None:
        if audit_error(previous) or not previous.get("separation", {}).get("completed"):
            return "unknown", {}
        for name, strategy, applicable in (
                ("masked-coordinate", solver_projection, solver_projection.applicable),
                ("empty-codomain", solver_auxiliary, solver_auxiliary.applicable),
                ("truncated-count", solver_truncated, solver_truncated.applicable),
                ("time-origin", solver_instant, solver_instant.applicable),
                ("resource-ceiling", solver_dispatch, solver_dispatch.applicable),
                ("reverse-edge", solver_orientation, solver_orientation.applicable),
                ("projected-cost", solver_projection_edge, solver_projection_edge.applicable),
                ("triangular-domain", solver_triangular, solver_triangular.applicable)):
            if len(extra) < limit and applicable(reference, compiled):
                extra.append((name, strategy))
        if len(extra) < limit and solver_boundary_rows.applicable(reference, compiled):
            extra.append((solver_boundary_rows.profile(reference, compiled), solver_boundary_rows))
        cases = list(islice(solver_feedback.proposals(reference, compiled, previous), limit - len(extra)))
    elif diversify:
        # This proposal supplies its own domain proof. It remains useful
        # even if the earlier scalar block exhausted its local time window.
        if solver_capacity.witness_applicable(reference, compiled):
            extra.append(("fractional-count", solver_capacity))
        if len(extra) < limit and solver_eligibility.applicable(reference, compiled):
            extra.append(("eligibility-switch", solver_eligibility))
        if len(extra) < limit and solver_dirac.applicable(reference, compiled):
            extra.append(("initial-action", solver_dirac))
        if len(extra) < limit and solver_cut.applicable(reference, compiled):
            extra.append(("nonedge-loop", solver_cut))
        if len(extra) < limit and solver_zero_distance.applicable(reference, compiled):
            extra.append(("zero-distance", solver_zero_distance))
        if len(extra) < limit and solver_endpoint_ray.applicable(reference, compiled):
            extra.append(("endpoint-ray", solver_endpoint_ray))
        if len(extra) < limit and solver_wait_arc.applicable(reference, compiled):
            extra.append(("waiting-platform", solver_wait_arc))
        if len(extra) < limit and solver_service_mode.applicable(reference, compiled):
            extra.append(("inactive-service", solver_service_mode))
        for strategy in _STRUCTURED_PROBES:
            if len(extra) < limit and strategy.applicable(reference, compiled):
                extra.append((strategy.profile(reference, compiled), strategy))
        if len(extra) < limit:
            gate_reference = _selected_reference(work, reference)
            if solver_gates.applicable(gate_reference, compiled):
                extra.append((solver_gates.profile(gate_reference, compiled), solver_gates))
        cases = list(islice(solver_profiles.proposals(reference, pairs), limit - len(extra)))
    elif not pairs and solver_optional.applicable(reference, compiled):
        # A nested record may not have scalar input proposals. Charge a
        # single explicit witness against this block's existing limit.
        extra.append(("optional-diagonal", solver_optional))
        cases = []
    else:
        cases = [(pair, None, "constant") for pair in pairs[:limit]]
    if not cases and not extra:
        return "unknown", {}
    proof_limits.mark_phase("solver-counterexamples")
    extra_imports = [m for _, strategy in extra for m in getattr(strategy, "TRIAL_IMPORTS", ())]
    source = _header(prefix, (*solver_witness.IMPORTS, *extra_imports))
    source += "set_option linter.unnecessarySeqFocus false\nset_option linter.unreachableTactic false\n"
    source += "".join(solver_witness.trial(reference, pair, i, plan=plan,
                        finite_bool=kind in ("state-event", "transition"),
                        evaluate=kind == "evaluate-function")
                      for i, (pair, plan, kind) in enumerate(cases))
    profiles = [case[2] for case in cases]
    for name, strategy in extra:
        evidence = gate_reference if strategy is solver_gates else reference
        source += strategy.trial(evidence, compiled, len(profiles))
        profiles.append(name)
    status, detail, trace = _run(check, compiler, work, source + "end\n", len(profiles))
    trace["attempted"] = len(profiles)
    if diversify or previous is not None or extra:
        trace["profiles"] = profiles
    if detail is not None:
        constructed, admitted, witness = detail
        trace.update(completed=len(profiles), constructible_inputs=constructed, admitted_inputs=admitted)
        if hasattr(detail, "admitted_indices"):
            trace["admitted_indices"] = detail.admitted_indices
        if witness is not None:
            trace["witness_index"] = witness
    return status, trace
