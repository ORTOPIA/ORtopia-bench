"""Train staffing and reservations using the original continuous-time population process."""
import math
import numpy as np

from policy_fit import actual_staffing, fit_policy
from table_events import evaluate, source


def _records(staff, price, lost, compensator):
    paid = float(np.dot(staff, price))
    counted = paid + np.asarray(lost)
    integrated = paid + np.asarray(compensator)
    combined = .15 * counted + .85 * integrated
    return dict(staffing=list(map(float, staff)), personnel_cost=paid,
                score=float(combined.mean()), counted_cost=float(counted.mean()),
                compensator_cost=float(integrated.mean()),
                score_standard_error=float(combined.std(ddof=1) / math.sqrt(len(combined))))


def _observed_population(data, staff, order, seeds):
    """Sample the incumbent's class populations on a fixed within-horizon quadrature grid."""
    T = data[0][-1]
    times = (np.arange(64) + .5) * T / 64
    m = len(data[6])
    states = []
    for seed in seeds:
        _, _, _, events = source.simulate(*data, staff, order, seed, True)
        # Arrival increments the population. Both completion and abandonment decrement it.
        changes = np.asarray(events, dtype=float).reshape((-1, 3))
        z = np.zeros((len(changes) + 1, m), dtype=np.int32)
        z[np.arange(1, len(changes) + 1), changes[:, 2].astype(int)] = np.where(changes[:, 1] == 0, 1, -1)
        np.cumsum(z, axis=0, dtype=np.int32, out=z)
        states.append(z[np.searchsorted(changes[:, 0], times, side="right")])
    return np.concatenate(states), np.tile(times, len(seeds))


def _staff_proposals(data, prior, order, seeds):
    """Rank and refine staffing on observed states, then submit it to genuine path simulation."""
    z, times = _observed_population(data, prior, order, seeds)
    T = float(data[0][-1])
    cls, pool, mu, gamma, penalty, price = data[3:]
    # Conditional service reward in the exact integrated class-balance identity.
    # Here the distribution of z is fixed solely to propose configurations.
    weight = penalty[cls] * (mu + (gamma[cls] - mu) * np.exp(-np.outer(T - times, gamma[cls])))

    def proxy(staff):
        queue = z.astype(float)
        free = np.broadcast_to(staff, (len(z), len(staff))).copy()
        benefit = 0.
        for j in order:
            i, k = cls[j], pool[j]
            served = np.minimum(queue[:, i], free[:, k])
            queue[:, i] -= served
            free[:, k] -= served
            benefit += np.dot(weight[:, j], served)
        return float(np.dot(price, staff) - T * benefit / len(z))

    # Consider transfers between pools capable of serving a common class.
    pairs = sorted({tuple(sorted((int(a), int(b)))) for i in np.unique(cls)
                    for a in pool[cls == i] for b in pool[cls == i] if a != b})
    directions = list(np.eye(len(prior)))
    for a, b in pairs:
        shift = np.zeros(len(prior))
        shift[a], shift[b] = 1., -1.
        directions.append(shift)
    stores = {}

    def keep(name, staff):
        b = actual_staffing(np.maximum(0., staff))
        stores.setdefault(tuple(b), name)
        return b

    base = keep("rounded_incumbent", prior)
    best = base.copy()
    best_val = proxy(best)
    for step in (6., 3., 1.5, .5):
        for _ in range(2):
            changed = False
            for d in directions:
                local = np.maximum(1 / 16., best + np.array([-step, step])[:, None] * d)
                vals = [proxy(b) for b in local]
                k = int(np.argmin(vals))
                if vals[k] < best_val - 1e-8:
                    best, best_val = local[k], vals[k]
                    changed = True
            if not changed:
                break
        keep("observed_state_step_" + str(step), best)
    winner = keep("observed_state_optimum", best)
    for f in (.5, .8, 1.2):
        keep("interpolate_" + str(f), base + f * (winner - base))
    for f in (.93, 1.07):
        keep("global_scale_" + str(f), base * f)
        keep("adjusted_global_scale_" + str(f), winner * f)
    return stores, tuple(winner)


def find_policy(instance, prior_staff, order, stage="explicit-improve-v2"):
    """Return (frozen_table, JSON_selection_summary, three_seed_panels); never reads held-out scores."""
    if not stage.startswith("explicit-") or "heldout" in stage.lower():
        raise ValueError("Selection requires a distinct explicit-* training namespace")
    data = source.prepare(instance)
    order = np.ascontiguousarray(order, dtype=np.int64)
    prior = np.ascontiguousarray(prior_staff, dtype=float)
    stages = {key:stage + "-" + key.replace("_", "-") for key in ("staff_screen", "table_screen", "table_select")}
    counts = {"staff_screen":32, "table_screen":24, "table_select":96}
    seeds = {key:source.seed_sequence(instance, tag, counts[key]) for key, tag in stages.items()}
    flat = sum(seeds.values(), [])
    if len(set(flat)) != len(flat):
        raise ValueError("The staff and table selection panels overlap")
    proposals, proxy_winner = _staff_proposals(data, prior, order, seeds["staff_screen"][:16])
    staff_screen = []
    price = data[-1]
    for b, name in proposals.items():
        loss, comp, _, _ = source.run_panel(data, b, order, seeds["staff_screen"])
        staff_screen.append(dict(proposal=name, **_records(b, price, loss, comp)))
    staff_screen.sort(key=lambda row:row["score"])
    staff_best = tuple(staff_screen[0]["staffing"])
    prior_fit = tuple(actual_staffing(prior))
    # Keep distinct staff choices near the local optimum as well as the paid incumbent.
    staff_choices = list(dict.fromkeys([staff_best, proxy_winner, prior_fit]))
    for row in staff_screen:
        if len(staff_choices) >= 3:
            break
        b = tuple(row["staffing"])
        if b not in staff_choices:
            staff_choices.append(b)
    configs = [(staff, "marginal") for staff in staff_choices] + [(staff_best, "pressure")]
    tables = [fit_policy(instance, staff, variant) for staff, variant in configs]
    fractions = (1/16, 1/8, 1/4, 1.)

    def table_record(key, f, panel):
        t = tables[key]
        outcome = evaluate(instance, dict(t, reserve_fraction=f), order, paths=counts[panel],
                           stage=stages[panel], capture=False)
        ev = outcome["evaluation"]
        if ev["seeds"] != seeds[panel]:
            raise RuntimeError("Candidate used different random numbers from its peers")
        return dict(table_id=key, variant=t["variant"], reserve_fraction=f,
                    sampled_distinct_rows=outcome["visits"]["distinct_rows"],
                    changed_lookups=outcome["visits"]["different_from_priority_lookups"],
                    **_records(t["staffing"], price, ev["abandonment_costs"], ev["compensator_costs"]))

    screen = sorted((table_record(k, f, "table_screen") for k in range(len(tables)) for f in fractions),
                    key=lambda row:row["score"])
    # Preserve independent staffing alternatives in the final panel rather than only adjacent fractions.
    shortlist = {(row["table_id"], row["reserve_fraction"]) for row in screen[:3]}
    for k in range(len(tables)):
        leader = next(row for row in screen if row["table_id"] == k)
        shortlist.add((k, leader["reserve_fraction"]))
    final = sorted((table_record(k, f, "table_select") for k, f in sorted(shortlist)),
                   key=lambda row:row["score"])
    selected = final[0]
    table = dict(tables[selected["table_id"]], reserve_fraction=selected["reserve_fraction"])
    baseline = {}
    for panel, panel_seeds in seeds.items():
        loss, comp, _, _ = source.run_panel(data, prior, order, panel_seeds)
        baseline[panel] = _records(prior, price, loss, comp)
    summary = dict(selected=selected, stages=stages, path_counts=counts, staff_screen=staff_screen,
                   table_screen=screen, table_select=final, prior_priority_baseline=baseline,
                   estimated_difference_on_selection=selected["score"]-baseline["table_select"]["score"],
                   score_definition="Personnel plus 15% counted abandonment charges and 85% integrated abandonment intensities. Both path estimators have the same population expectation.",
                   operational_fraction="Fraction of the certified full table reserved before priority dispatch; the LP primal and dual arrays retain their full values.")
    return table, summary, seeds
