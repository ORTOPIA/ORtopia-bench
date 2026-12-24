import os
import sys
import json
import math
import time
from fractions import Fraction


def solve(data):
    T = int(data["sessions"])
    spot = Fraction(str(data["spot"]))
    strike = Fraction(str(data["strike"]))
    law = data["law"]
    grid = int(law["grid"])
    discount = list(map(int, law["discount_ticks"]))
    jump = list(map(int, law["stock_jump_ticks"]))

    # A branch digit is 4*stock_direction + 2*rate_direction
    # + variance_direction. Each digit has probability weight/16.
    branches = []
    for digit in range(8):
        s = digit >> 2
        r = (digit >> 1) & 1
        v = digit & 1
        branches.append((s, r, v, 3 if s != v else 1))

    unit = math.lcm(spot.denominator, strike.denominator)
    spot_integer = int(spot * unit)
    strike_integer = int(strike * unit)

    # At depth t the Bellman value is represented with denominator
    # unit * grid**T * 16**(T-t). Discounted stock and the discount
    # factor are propagated as exact products of tick numerators.
    scales = [(grid * 16) ** (T - t) for t in range(T + 1)]
    exercise = [[0] * (8 ** t) for t in range(T + 1)]

    def backward(t, h, ri, vi, df, ds):
        immediate = (strike_integer * df - ds) * scales[t]
        continuation = 0
        if t < T:
            child_df = df * discount[ri]
            j = jump[vi]
            child_ds = (ds * (grid - j), ds * (grid + j))
            for digit, (s, r, v, weight) in enumerate(branches):
                continuation += weight * backward(
                    t + 1, 8 * h + digit, 2 * ri + r, 2 * vi + v,
                    child_df, child_ds[s]
                )
        if immediate > continuation:
            exercise[t][h] = 1
            return immediate
        return continuation

    backward(0, 0, 1, 1, 1, spot_integer)

    # Convert the conditional stopping decisions to actual actions and
    # independently sum the rewards of the resulting stopping policy.
    # The expectation numerator uses the single root denominator below.
    def realize(t, h, ri, vi, df, ds, probability_numerator, stopped):
        if stopped:
            exercise[t][h] = 0
        value = 0
        if exercise[t][h]:
            value = probability_numerator * (strike_integer * df - ds) * scales[t]
            stopped = True
        if t < T:
            child_df = df * discount[ri]
            j = jump[vi]
            child_ds = (ds * (grid - j), ds * (grid + j))
            for digit, (s, r, v, weight) in enumerate(branches):
                value += realize(
                    t + 1, 8 * h + digit, 2 * ri + r, 2 * vi + v,
                    child_df, child_ds[s], probability_numerator * weight,
                    stopped
                )
        return value

    numerator = realize(0, 0, 1, 1, 1, spot_integer, 1, False)
    objective = Fraction(numerator, unit * (grid * 16) ** T)
    return {
        "schema_version": "benchmark.template.v1",
        "problem_id": "P0534",
        "instance_sha256": "f8a10696501e725afcaba446a7e8f27513925c6a0dc128516ed610f3576b670b",
        "decisions": {
            "exercise": exercise,
            "indexing": (
                "exercise[t][h] is the action at date t. Start at h=0 "
                "and for each triple [stock_direction,rate_direction,"
                "variance_direction] in chronological order update "
                "h=8*h+4*stock_direction+2*rate_direction+variance_direction. "
                "Each direction is 0 for down and 1 for up. Action 1 means "
                "exercise; action 0 means continue, abandon at expiration, "
                "or take no action after a previous exercise."
            )
        },
        "objective": float(objective),
    }


def main():
    seconds_left = int(os.environ["ORTOPIA_SECONDS_LEFT"])
    deadline = time.monotonic() + seconds_left
    with open(sys.argv[1], "r", encoding="utf-8") as f:
        data = json.load(f)

    # The supplied five-step tree requires only 37,449 evaluations
    # per pass, with no time-dependent search or external dependencies.
    result = solve(data)
    with open(sys.argv[2], "w", encoding="utf-8") as f:
        json.dump(result, f, separators=(",", ":"), allow_nan=False)
        f.write("\n")


if __name__ == "__main__":
    main()
