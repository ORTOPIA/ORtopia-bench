"""Replay P0278 decisions without solving or relying on the submitted objective.

The event trace is the model. The original two-stop blocks encode a subset of
those traces. Release and dispatch timestamps are observable in a trace, while
the information a policy used internally to choose them is not.
"""
import math
from collections import defaultdict


class InfeasiblePlan(ValueError):
    """A mathematical constraint was violated."""


class PlanFormatError(ValueError):
    """The submitted JSON does not describe an unambiguous plan."""
    category = "format_error"


class ObjectiveMismatch(InfeasiblePlan):
    """The physical plan was feasible, but the supplied score was incorrect."""

    def __init__(self, value):
        super().__init__("Reported objective differs from the full parent-level objective")
        self.value = value


def assess_plan(data, candidate):
    try:
        return check_plan(data, candidate)
    except ObjectiveMismatch as exc:
        return dict(passed=False, complete_for_selected_tex=True, feasibility_passed=True,
                    objective_verified=False, recomputed_objective=exc.value, violation=str(exc))
    except InfeasiblePlan as exc:
        return dict(passed=False, complete_for_selected_tex=True, feasibility_passed=False,
                    violation=str(exc))


def _number(value, field):
    if type(value) in (int, float):
        try:
            if math.isfinite(value):
                return value
        except OverflowError:
            pass
    raise PlanFormatError(f"Expected a finite number for {field}")


def _integer(value, field):
    n = _number(value, field)
    if n != int(n):
        raise InfeasiblePlan(f"Noninteger {field}")
    return int(n)


def _record(obj, fields, label):
    if not isinstance(obj, dict):
        raise PlanFormatError(f"Expected an object for {label}")
    for key in fields:
        if key not in obj:
            raise PlanFormatError(f"Missing {label}.{key}")
    return obj


def _list(value, label):
    if not isinstance(value, list):
        raise PlanFormatError(f"Expected a list for {label}")
    return value


def _require(condition, label):
    if not condition:
        raise InfeasiblePlan(label)


def _index(records):
    by_id = {row["id"]: row for row in records}
    if len(by_id) != len(records):
        raise ValueError("Duplicate input ID")
    return by_id


_VISIT = ("location", "arrival_seconds", "start_seconds", "end_seconds", "dock", "events")
_BLOCK = ("from", "pickup", "delivery", "epoch", "departure_seconds",
          "pickup_arrival", "pickup_service_start", "pickup_service_end", "pickup_dock",
          "delivery_arrival", "delivery_service_start", "delivery_service_end", "delivery_dock",
          "pickup_order", "delivery_order", "distance_km", "load")
_ASSIGN = ("vehicle_id", "parent_id", "dispatch_period", "pickup_visit_index",
           "delivery_visit_index", "pickup_seconds", "completion_seconds")
_LEGACY_ASSIGN = ("vehicle", "epoch", "completion_seconds")


def _visits(route, blocks, vehicle, d, lots, tolerance):
    """Expand one original block at a time. Keep its redundant checks intact."""
    if not blocks:
        for visit in route:
            _record(visit, _VISIT, "visit")
            if any(k in visit for k in _BLOCK):
                raise PlanFormatError("Mixed block and visit fields")
            yield visit, None
        return

    loc, last = vehicle["location"], vehicle["available_seconds"]
    for block in route:
        _record(block, _BLOCK, "block")
        if any(k in block for k in _VISIT):
            raise PlanFormatError("Mixed block and visit fields")
        epoch = _integer(block["epoch"], "epoch")
        pp, dd = block["pickup"], block["delivery"]
        _require(block["from"] == loc, "Vehicle location continuity")
        for site in (pp, dd):
            _require(isinstance(site, str) and site in d["dock_capacity"], "Unknown block site")
        departure = _number(block["departure_seconds"], "departure_seconds")
        arrival = _number(block["pickup_arrival"], "pickup_arrival")
        _require(departure >= last - tolerance, "Departure before vehicle availability")
        _require(arrival >= departure + d["travel_seconds"][loc][pp] - tolerance,
                 "Travel from departure to pickup")
        pickups = _list(block["pickup_order"], "pickup_order")
        deliveries = _list(block["delivery_order"], "delivery_order")
        _require(pickups and deliveries == pickups[::-1], "Block LIFO or missing delivery")
        _require(all(isinstance(key, str) and key in lots for key in pickups), "Unknown lot")
        load = sum(lots[key]["quantity"] for key in pickups)
        distance = d["distance"][loc][pp] + d["distance"][pp][dd]
        for field, value in (("load", load), ("distance_km", distance)):
            _require(abs(_number(block[field], field) - value) <= tolerance, f"Incorrect block {field}")
        for kind, keys in (("pickup", pickups), ("delivery", deliveries)):
            # The original wire format numbered docks from zero.
            yield dict(location=block[kind], arrival_seconds=block[kind + "_arrival"],
                       start_seconds=block[kind + "_service_start"], end_seconds=block[kind + "_service_end"],
                       dock=_integer(block[kind + "_dock"], kind + "_dock") + 1,
                       events=[dict(type=kind, order_id=key) for key in keys]), epoch
        loc, last = dd, block["delivery_service_end"]


def check_plan(data, result, checkpoint=lambda: None, tolerance=1e-6):
    d = data["model_data"]
    lots = _index(d["orders"])
    parents = _index(d["parent_orders"])
    fleet = _index(d["vehicles"])
    step, gate = d["decision_seconds"], d["gate_seconds"]
    if not fleet or step != 600 or not math.isfinite(gate) or gate < 0:
        raise ValueError("Invalid fleet, decision interval or gate duration")
    quantities = defaultdict(float)
    for lot in lots.values():
        pid = lot["parent_id"]
        parent = parents[pid]
        if any(lot[k] != parent[k] for k in ("pickup", "delivery", "deadline_seconds")):
            raise ValueError("Inconsistent parent order and lot")
        if not (lot["quantity"] > 0 and lot["load_seconds"] >= 0 and lot["unload_seconds"] >= 0):
            raise ValueError("Invalid lot quantity or handling time")
        quantities[pid] += lot["quantity"]
    if any(not math.isclose(quantities[k], p["quantity"], rel_tol=0, abs_tol=tolerance)
           for k, p in parents.items()):
        raise ValueError("Parent quantity conservation")

    _record(result, ("routes", "assignments", "parent_completion_seconds", "objective_value"), "decisions")
    for key, expected in (("routes", fleet), ("assignments", lots), ("parent_completion_seconds", parents)):
        actual = _record(result[key], (), key)
        _require(actual.keys() == expected.keys(), f"Missing or extra IDs in {key}")
    routes, assignments = result["routes"], result["assignments"]
    first = next((r[0] for r in routes.values() if _list(r, "vehicle route")), None)
    blocks = isinstance(first, dict) and "pickup_order" in first
    picked, delivered, completion = set(), set(), {}
    calendars = defaultdict(list)
    distance, peak, count = 0, 0, 0
    for vid, vehicle in fleet.items():
        checkpoint()
        route = _list(routes[vid], "vehicle route")
        site, last = vehicle["location"], vehicle["available_seconds"]
        stack, load, final_event = [], 0, None
        visits = _visits(route, blocks, vehicle, d, lots, tolerance)
        for index, (visit, block_epoch) in enumerate(visits):
            checkpoint()
            count += 1
            loc = visit["location"]
            _require(isinstance(loc, str) and loc in d["dock_capacity"], "Unknown visit site")
            arrival = _number(visit["arrival_seconds"], "arrival_seconds")
            start = _number(visit["start_seconds"], "start_seconds")
            end = _number(visit["end_seconds"], "end_seconds")
            _require(arrival >= last + d["travel_seconds"][site][loc] - tolerance, "Travel or availability")
            _require(start >= arrival - tolerance, "Service before arrival")
            dock = _integer(visit["dock"], "dock")
            _require(1 <= dock <= d["dock_capacity"][loc], "Dock index domain")
            calendars[loc, dock].append((start, end))
            distance += d["distance"][site][loc]
            duration, final_event = gate, None
            for event in _list(visit["events"], "events"):
                _record(event, ("type", "order_id"), "event")
                oid, kind = event["order_id"], event["type"]
                if kind not in ("pickup", "delivery"):
                    raise PlanFormatError("Expected a pickup or delivery event")
                _require(isinstance(oid, str) and oid in lots, "Unknown lot")
                lot = lots[oid]
                pid = lot["parent_id"]
                _require(loc == lot[kind], f"Wrong {kind} location for lot {oid}")
                a = _record(assignments[oid], _LEGACY_ASSIGN if blocks else _ASSIGN, "assignment")
                if blocks:
                    _require(a["vehicle"] == vid, "Assignment vehicle")
                    epoch = _integer(a["epoch"], "epoch")
                    _require(epoch == block_epoch, "Assignment epoch")
                    if "vehicle_id" in a or "dispatch_period" in a:
                        raise PlanFormatError("Mixed block and visit assignment fields")
                else:
                    if "vehicle" in a or "epoch" in a:
                        raise PlanFormatError("Mixed block and visit assignment fields")
                    _require(a["vehicle_id"] == vid and a["parent_id"] == pid, "Assignment vehicle or parent")
                    field = kind + "_visit_index"
                    _require(_integer(a[field], field) == index, f"Wrong {field}")
                    epoch = _integer(a["dispatch_period"], "dispatch_period")
                if kind == "pickup":
                    _require(oid not in picked, f"Duplicate pickup of lot {oid}")
                    # A vehicle may reposition and wait before this lot is released.
                    _require(epoch >= math.ceil(lot["release_seconds"] / step), "Dispatch before release")
                    _require(start + tolerance >= max(lot["release_seconds"], epoch * step),
                             "Pickup before release or dispatch")
                    if not blocks:
                        _require(abs(_number(a["pickup_seconds"], "pickup_seconds") - start) <= tolerance,
                                 "Pickup time differs from service start")
                    picked.add(oid)
                    stack.append(oid)
                    load += lot["quantity"]
                    duration += lot["load_seconds"]
                else:
                    _require(stack and stack[-1] == oid, f"Delivery violates LIFO or vehicle identity for {oid}")
                    _require(oid not in delivered, f"Duplicate delivery of lot {oid}")
                    _require(abs(_number(a["completion_seconds"], "completion_seconds") - end) <= tolerance,
                             "Lot completion differs from delivery visit end")
                    delivered.add(oid)
                    stack.pop()
                    load -= lot["quantity"]
                    duration += lot["unload_seconds"]
                    completion[pid] = max(completion.get(pid, -math.inf), end)
                _require(-tolerance <= load <= vehicle["capacity"] + tolerance, "Vehicle capacity")
                peak = max(peak, load)
                final_event = kind
            _require(abs(end - start - duration) <= tolerance, "Service duration")
            site, last = loc, end
        _require(not stack and abs(load) <= tolerance, "Vehicle ends with cargo")
        _require(not route or final_event == "delivery", "Route must end at its final delivery")

    _require(picked == delivered == lots.keys(), "Exactly one pickup and delivery per lot")
    for intervals in calendars.values():
        checkpoint()
        intervals.sort()
        for i in range(1, len(intervals)):
            _require(intervals[i][0] >= intervals[i - 1][1] - tolerance, "Overlapping dock services")
    _require(completion.keys() == parents.keys(), "Parent completion coverage")
    for pid, end in completion.items():
        claimed = _number(result["parent_completion_seconds"][pid], "parent_completion_seconds")
        _require(abs(claimed - end) <= tolerance, "Parent completion differs from latest lot completion")
    late = math.fsum(max(0, completion[p] - parent["deadline_seconds"]) for p, parent in parents.items())
    objective = d["lambda"] * late / 3600 + distance / len(fleet)
    submitted = _number(result["objective_value"], "objective_value")
    if not math.isclose(submitted, objective, rel_tol=1e-11, abs_tol=tolerance):
        raise ObjectiveMismatch(objective)
    return dict(passed=True, complete_for_selected_tex=True, lots_checked=len(lots),
                parents_checked=len(parents), vehicles_checked=len(fleet), service_intervals_checked=count,
                maximum_load=peak, total_distance_km=distance, total_late_seconds=late,
                recomputed_objective=objective)
