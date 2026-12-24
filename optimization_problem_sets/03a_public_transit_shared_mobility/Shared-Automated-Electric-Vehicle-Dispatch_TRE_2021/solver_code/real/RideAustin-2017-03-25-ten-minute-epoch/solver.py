"""Solve single-epoch dispatch as an exact rectangular assignment."""

import hashlib
import json
import os
import sys
import time
from decimal import Decimal
from fractions import Fraction
from pathlib import Path


def rectangular_assignment(costs, deadline):
    """Run the Hungarian algorithm, keeping a matching after each augmentation."""
    row_count, col_count = len(costs), len(costs[0])
    row_potential = [0] * (row_count + 1)
    col_potential = [0] * (col_count + 1)
    col_match = [0] * (col_count + 1)
    predecessor = [0] * (col_count + 1)
    for row in range(1, row_count + 1):
        col_match[0] = row
        reached = [False] * (col_count + 1)
        slack = [None] * (col_count + 1)
        col = 0
        while True:
            if time.monotonic() >= deadline:
                return col_match
            reached[col] = True
            current_row = col_match[col]
            current_costs = costs[current_row - 1]
            offset = row_potential[current_row]
            delta = None
            for candidate in range(1, col_count + 1):
                if reached[candidate]:
                    continue
                reduced = current_costs[candidate - 1] - offset - col_potential[candidate]
                if slack[candidate] is None or reduced < slack[candidate]:
                    slack[candidate] = reduced
                    predecessor[candidate] = col
                if delta is None or slack[candidate] < delta:
                    delta = slack[candidate]
                    next_col = candidate

            for candidate in range(col_count + 1):
                if reached[candidate]:
                    row_potential[col_match[candidate]] += delta
                    col_potential[candidate] -= delta
                elif slack[candidate] is not None:
                    slack[candidate] -= delta
            col = next_col
            if col_match[col] == 0:
                break

        while col != 0:
            previous = predecessor[col]
            col_match[col] = col_match[previous]
            col = previous
    return col_match


def solve(cost_seconds, waits, penalty, deadline):
    """Clip nonbeneficial edges to zero and discard them after matching.

    The complete rectangular matrix lets any partial matching extend to one
    saturating the smaller side, without increasing its clipped cost. In the
    other direction, discarding zero edges preserves the clipped cost exactly.
    """
    vehicle_count = len(cost_seconds)
    customer_count = len(waits)
    if not vehicle_count or not customer_count or time.monotonic() >= deadline:
        return []

    numerator, denominator = penalty.numerator, penalty.denominator
    wait_terms = [denominator * wait for wait in waits]
    scaled = []
    for row in cost_seconds:
        if time.monotonic() >= deadline:
            return []
        scaled.append([
            min(0, numerator * duration - reward)
            for duration, reward in zip(row, wait_terms)
        ])
    transpose = customer_count < vehicle_count
    matrix = list(zip(*scaled)) if transpose else scaled
    matching = rectangular_assignment(matrix, deadline)
    return sorted(
        [col, row - 1] if transpose else [row - 1, col]
        for col, row in enumerate(matching[1:])
        if row and matrix[row - 1][col] < 0
    )


def main():
    start = time.monotonic()
    seconds_left = int(os.environ["ORTOPIA_SECONDS_LEFT"])
    deadline = start + seconds_left - 0.25

    instance_path, output_path = map(Path, sys.argv[1:])
    raw = instance_path.read_bytes()
    instance = json.loads(raw, parse_float=Decimal)
    costs = [
        [value if isinstance(value, int) else Fraction(value) for value in row]
        for row in instance["cost_seconds"]
    ]
    waits = [customer["wait_s"] for customer in instance["customers"]]
    penalty = Fraction(instance["V"])
    if len(costs) != len(instance["vehicles"]) or any(len(row) != len(waits) for row in costs):
        raise ValueError("cost_seconds must cover every vehicle-customer pair")
    assignments = solve(costs, waits, penalty, deadline)

    total_duration = sum(costs[vehicle][customer] for vehicle, customer in assignments)
    total_wait = sum(waits[customer] for _, customer in assignments)
    objective = penalty * total_duration - total_wait
    result = {
        "decisions": {"assignments": assignments},
        "instance_sha256": hashlib.sha256(raw).hexdigest(),
        "problem_id": "P0451",
        "schema_version": "benchmark.template.v1",
        "objective": objective.numerator if objective.denominator == 1 else float(objective),
    }
    output_path.write_text(json.dumps(result, separators=(",", ":")) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
