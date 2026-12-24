#!/usr/bin/env python3
import json
import os
import sys
from fractions import Fraction


def f(value):
    return Fraction(str(value))


def main():
    # Read the shared execution clock immediately, leaving time for serialization.
    seconds_left = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "3600"))
    instance_path, output_path = sys.argv[1:3]
    with open(instance_path, encoding="utf-8") as stream:
        data = json.load(stream)

    states = data["states"]
    cost = f(data["cost"])
    cash = f(data["cash"])
    xi = f(data["xi"])
    total_frequency = sum(int(row["frequency"]) for row in states)
    rows = []
    for row in states:
        probability = Fraction(int(row["frequency"]), total_frequency)
        forecast = f(row["conditional_A"])
        rows.append((row, probability, forecast))

    # Find the smallest phi >= 1 for which expected spending at
    # delta=phi*cost is no greater than the available expected budget.
    def spending(phi):
        delta = phi * cost
        return sum(probability * max(forecast * forecast - delta * delta, Fraction(0))
                   / (8 * xi) for _, probability, forecast in rows)

    low, high = Fraction(1), Fraction(2)
    while spending(high) > cash:
        high *= 2
    for _ in range(180):
        middle = (low + high) / 2
        if spending(middle) <= cash:
            high = middle
        else:
            low = middle
    phi = high
    delta = phi * cost

    menu = []
    expected_expenditure = Fraction(0)
    expected_profit = Fraction(0)
    for row, probability, forecast in rows:
        wholesale = (forecast + delta) / 2
        quantity = max(forecast - delta, Fraction(0)) / (4 * xi)
        payment = wholesale * quantity
        expected_expenditure += probability * payment
        expected_profit += probability * (wholesale - cost) * quantity
        menu.append({
            "signal": int(row["price_cents"]),
            "wholesale": float(wholesale),
            "quantity": float(quantity),
            "payment": float(payment),
            # Claim with zero expected value; contingent budget equals payment.
            "hedge": float(payment - expected_expenditure) if False else 0.0,
        })

    # Compute hedge only after aggregate expected expenditure is known.
    for entry, (_, _, forecast) in zip(menu, rows):
        wholesale = (forecast + delta) / 2
        quantity = max(forecast - delta, Fraction(0)) / (4 * xi)
        entry["hedge"] = float(wholesale * quantity - expected_expenditure)

    template_path = os.path.join(os.path.dirname(os.path.abspath(instance_path)), "solution_template.json")
    with open(template_path, encoding="utf-8") as stream:
        template = json.load(stream)
    result = {
        "schema_version": template["schema_version"],
        "problem_id": template["problem_id"],
        "instance_sha256": template["instance_sha256"],
        "decisions": {
            "menu": menu,
            "retailer_lambda": 0.0,
            "phi": float(phi),
            "threshold": float(delta),
            "expected_payment": float(expected_expenditure),
            "producer_profit": float(expected_profit),
        },
    }
    with open(output_path, "w", encoding="utf-8") as stream:
        json.dump(result, stream, separators=(",", ":"), allow_nan=False)
        stream.write("\n")


if __name__ == "__main__":
    main()
