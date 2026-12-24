from itertools import accumulate, permutations
from math import ceil


_SPEED_PAIRS = ((0, 3), (2, 5), (1, 4), (0, 4), (1, 5), (0, 5))
_INSTANCE_SHA256 = "d96af28dc714a47e4c9346439d91141b872ef8e80edb64a0d107f36fbe32a815"
_EPS = 1e-9


def _speed_flags(entry, cruise, exit_speed):
    return [int(entry <= cruise), int(entry == cruise), int(entry >= cruise),
            int(cruise <= exit_speed), int(cruise == exit_speed), int(cruise >= exit_speed)]


def _profile(durations, lengths, limits, averages, acceleration, braking, ratio, remaining):
    """For chosen boundary speeds, select integer rise/fall times and solve the distance equality."""
    boundaries = [0.0]
    boundaries.extend(ratio * min(averages[index - 1], averages[index], limits[index - 1], limits[index])
                      for index in range(1, len(durations)))
    boundaries.append(0.0)
    profile = []
    for index, (duration, distance, limit, average) in enumerate(zip(durations, lengths, limits, averages)):
        entry, exit_speed = boundaries[index:index + 2]
        first_rise = max(1, ceil((average - entry) / acceleration))
        first_fall = max(1, ceil((average - exit_speed) / braking))
        best = None
        best_peak = limit
        for rise in range(first_rise, duration - first_fall + 1):
            if rise % 32 == 0 and remaining() <= 0:
                return None
            for fall in range(first_fall, duration - rise + 1):
                cruise = (2 * distance - rise * entry - fall * exit_speed) / (2 * duration - rise - fall)
                if cruise > best_peak or (best is not None and cruise == best_peak):
                    break
                acc, dec = (cruise - entry) / rise, (exit_speed - cruise) / fall
                if 0 <= acc <= acceleration and -braking <= dec <= 0:
                    best_peak = cruise
                    best = (rise, fall, entry, cruise, exit_speed, acc, dec)
                    break
        if best is None:
            return None
        profile.append(best)
    return profile


def _headway_allowed(gap, offsets, checks, peaks, braking, delta):
    """With a fixed chronological order, test its active overlap inequalities."""
    for leading_section, following_section in checks:
        leading_exit = offsets[leading_section + 1]
        following_entry = gap + offsets[following_section]
        following_exit = gap + offsets[following_section + 1]
        if following_entry <= leading_exit <= following_exit:
            if following_exit - leading_exit + _EPS < delta + peaks[following_section] / braking:
                return False
    return True


def _choose_order(roster):
    for order in permutations(roster):
        services = [train[1] for train in order]
        if all(sum(services[index + 1:index + 3]) <= 1 if is_through
               else sum(services[index + 1:index + 3]) == int(index + 1 < len(order))
               for index, is_through in enumerate(services)):
            return order
    raise ValueError("No order satisfies the through-service rule")


def _draw_train(train_id, direction, through, ordinal, departure, offsets, profile):
    sections = []
    for index, (rise, fall, entry, cruise, exit_speed, acceleration, deceleration) in enumerate(profile):
        start = departure + offsets[index]
        end = departure + offsets[index + 1]
        sections.append({
            "section": index + 1,
            "t": start,
            "t_bc": start + rise,
            "t_ec": end - fall,
            "t_exit": end,
            "v_entry": entry,
            "v_cruise": cruise,
            "v_exit": exit_speed,
            "a": acceleration,
            "d": deceleration,
            "iota": _speed_flags(entry, cruise, exit_speed),
            "lambda": [],
        })
    return {"train_id": train_id, "direction": direction, "type": "through" if through else "common",
            "through": through, "type_ordinal": ordinal, "departure": departure,
            "arrival": departure + offsets[-1], "sections": sections, "B": 0, "safety_checks": []}


def _replay_group(trains, durations, lengths, limits, moving, checks, delta, emergency, acceleration,
                  braking, headway_min, headway_max, horizon, big_m):
    """Check all families and record the pairwise and direct-successor variables."""
    links = []
    for rank, train in enumerate(trains):
        sections = train["sections"]
        assert sections[0]["t"] == train["departure"] and sections[-1]["t_exit"] == train["arrival"]
        assert sections[0]["v_entry"] == sections[-1]["v_exit"] == 0
        for index, (section, duration, length, limit) in enumerate(zip(sections, durations, lengths, limits)):
            start, acceleration_end, brake_start, end = [section[key] for key in ("t", "t_bc", "t_ec", "t_exit")]
            entry, cruise, exit_speed = [section[key] for key in ("v_entry", "v_cruise", "v_exit")]
            assert all(isinstance(time, int) for time in (start, acceleration_end, brake_start, end))
            assert 0 <= start <= acceleration_end <= brake_start <= end <= horizon
            assert end - start == duration
            if index:
                assert sections[index - 1]["t_exit"] == start and sections[index - 1]["v_exit"] == entry
            assert 0 <= min(entry, cruise, exit_speed) <= max(entry, cruise, exit_speed) <= limit
            assert 0 <= section["a"] <= acceleration and -braking <= section["d"] <= 0
            assert abs(cruise - entry - section["a"] * (acceleration_end - start)) <= _EPS
            assert abs(exit_speed - cruise - section["d"] * (end - brake_start)) <= _EPS
            travel = ((entry + cruise) * (acceleration_end - start) / 2 + cruise * (brake_start - acceleration_end)
                      + (cruise + exit_speed) * (end - brake_start) / 2)
            assert abs(length - travel) <= _EPS
            assert section["iota"] == _speed_flags(entry, cruise, exit_speed)

        train["B"] = sum(next_train["through"] for next_train in trains[rank + 1:rank + 3])
        has_next = int(rank + 1 < len(trains))
        assert train["B"] <= 1 if train["through"] else train["B"] == has_next
        if has_next:
            successor = trains[rank + 1]
            links.append({"direction": train["direction"], "from_train_id": train["train_id"],
                          "to_train_id": successor["train_id"], "x": 1})

        for other_rank, other in enumerate(trains):
            if other_rank == rank:
                continue
            before = int(rank < other_rank)
            direct = int(other_rank == rank + 1)
            gap = other["departure"] - train["departure"]
            assert direct <= before
            assert gap >= headway_min - big_m * (1 - before)
            assert gap <= headway_max + big_m * (1 - before) + big_m * (1 - direct)
            for index, (leading, following) in enumerate(zip(sections, other["sections"])):
                leading["lambda"].append({"other_train_id": other["train_id"], "value": before})
                if index not in moving:
                    assert following["t"] >= leading["t_exit"] + delta - big_m * (1 - before)
            for leading_index, following_index in checks:
                leading_exit = sections[leading_index]["t_exit"]
                following = other["sections"][following_index]
                mark1 = int(leading_exit >= following["t"])
                mark2 = int(leading_exit <= following["t_exit"])
                zeta = mark1 * mark2 * before
                peak = max(following["v_entry"], following["v_cruise"], following["v_exit"])
                for flag1, flag2 in _SPEED_PAIRS:
                    relaxed = 3 - following["iota"][flag1] - following["iota"][flag2] - zeta
                    assert following["t_exit"] - leading_exit + _EPS >= peak / emergency + delta - big_m * relaxed
                train["safety_checks"].append({"other_train_id": other["train_id"], "check_section": leading_index + 1,
                                                "following_section": following_index + 1, "m": mark1, "n": mark2,
                                                "zeta": zeta})
    return links


def solution_value(data, answer):
    return sum(train["sections"][-1]["t_exit"] for train in answer["decisions"]["trains"])


def solve_algorithm(data, remaining):
    instance = data["completed_model"]
    durations = tuple(instance["durations"])
    lengths = tuple(instance["lengths"])
    limits = tuple(instance["speed_limits"])
    assert len(durations) == len(lengths) == len(limits) == instance["stations"] - 1
    moving = {section - 1 for section in instance["moving_sections"]}
    fixed = set(range(len(durations))) - moving
    checks = [(index, index) for index in sorted(moving)]
    checks.extend((index + 1, index) for index in sorted(fixed) if index + 1 in fixed)
    offsets = tuple(accumulate(durations, initial=0))
    averages = tuple(length / duration for length, duration in zip(lengths, durations))
    headway_min, headway_max, delta = (instance[key] for key in ("hmin", "hmax", "delta"))
    emergency = instance["emergency_braking"]
    acceleration, braking = instance["acceleration_limit"], instance["deceleration_limit"]
    horizon = (max(group["common"] + group["through"] for group in instance["directions"]) - 1) * headway_max + offsets[-1]
    big_m = horizon + max(durations) + delta + ceil(max(limits) / emergency)
    base_gap = max([headway_min] + [durations[index] + delta for index in fixed])
    candidate_gaps = [gap for gap in range(base_gap, headway_max + 1)
                      if _headway_allowed(gap, offsets, checks, averages, emergency, delta)]
    if not candidate_gaps:
        return None

    best_gap, best_profile = None, None
    for ratio in (0.97, 0.9, 0.75, 0.5, 0.25, 0.0, 0.99):
        if best_profile is not None and remaining() <= 0:
            break
        profile = _profile(durations, lengths, limits, averages, acceleration, braking, ratio, remaining)
        if profile is None:
            continue
        peaks = tuple(max(section[2:5]) for section in profile)
        for gap in candidate_gaps:
            if best_gap is not None and gap >= best_gap:
                break
            if all(_headway_allowed(gap * step, offsets, checks, peaks, emergency, delta)
                   for step in range(1, max(group["common"] + group["through"] for group in instance["directions"]))):
                best_gap, best_profile = gap, profile
                break
        if best_gap == candidate_gaps[0]:
            break
    if best_profile is None:
        return None

    trains, links = [], []
    next_train_id = 1
    for direction, counts in enumerate(instance["directions"], 1):
        roster = []
        for through, key in enumerate(("common", "through")):
            for ordinal in range(1, counts[key] + 1):
                roster.append((next_train_id, through, ordinal))
                next_train_id += 1
        order = _choose_order(roster)
        timetable = [_draw_train(train_id, direction, through, ordinal, rank * best_gap, offsets, best_profile)
                     for rank, (train_id, through, ordinal) in enumerate(order)]
        links.extend(_replay_group(timetable, durations, lengths, limits, moving, checks, delta, emergency,
                                   acceleration, braking, headway_min, headway_max, horizon, big_m))
        trains.extend(timetable)

    decisions = {"consecutive_order_links": links, "objective": None,
                 "trains": sorted(trains, key=lambda train: train["train_id"])}
    answer = {"problem_id": "P0154", "schema_version": "benchmark.template.v1",
              "instance_sha256": _INSTANCE_SHA256, "decisions": decisions}
    answer["objective_value"] = decisions["objective"] = solution_value(data, answer)
    return answer
