"""Continuous-price dynamic programming and exact policy evaluation."""

import os
import time


def execution_deadline():
    return time.monotonic() + int(os.environ["ORTOPIA_SECONDS_LEFT"])


DEADLINE = execution_deadline() if __name__ == "__main__" else float("inf")
for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[variable] = "1"

import base64
import io
import json
from pathlib import Path
import sys

import numpy as np


class DeadlineReached(Exception):
    pass


def check_time(deadline):
    if time.monotonic() >= deadline:
        raise DeadlineReached


def make_tree(horizon, stock, upper, debt):
    """Each level lists sale children first, then rejection children."""
    tree = []
    sold = np.zeros(1, dtype=np.int16)
    for remaining in range(horizon, 0, -1):
        if not sold.size:
            break
        sale, reject = (np.empty(0, dtype=np.intp) for _ in range(2))
        if remaining > 1:
            def live(count):
                return ((count < stock) &
                        ((count + np.minimum(stock - count, remaining - 1)) * upper > debt))

            sale = np.flatnonzero(live(sold + 1))
            reject = np.flatnonzero(live(sold))
        tree.append((sold, sale, reject))
        sold = np.concatenate((sold[sale] + 1, sold[reject]))
    return tree


def revenue_dp(horizon, stock):
    value = np.zeros((horizon + 1, stock + 1))
    offer = np.ones_like(value)
    for remaining in range(1, horizon + 1):
        shadow = value[remaining - 1, 1:] - value[remaining - 1, :-1]
        offer[remaining, 1:] = (1 + shadow) * 0.5
        value[remaining, 1:] = value[remaining - 1, 1:] + (1 - offer[remaining, 1:]) ** 2
    return value, offer


def one_sale(remaining, debt):
    """Positive debt with a single unit left, or a single period left."""
    room = 1 - debt
    gap = room.copy()
    for _ in range(remaining - 1):
        gap *= 1 - gap * 0.25
    return room - gap + 0.25 * gap ** 2, 1 - 0.5 * gap


def chord_optimum(low, high, left, right, reject):
    """Maximize (1 - price) * (affine_sale_value(price) - reject)."""
    width = high - low
    slope = np.divide(right - left, width, out=np.zeros_like(left), where=width > 0)
    middle = np.clip((1 + low) * 0.5 - np.divide(
        left - reject, 2 * slope, out=np.zeros_like(left), where=slope > 0), low, high)
    middle = np.where(slope > 0, middle, np.where(left >= reject, low, high))
    value = (1 - middle) * ((left - reject) + slope * (middle - low))
    return np.maximum(value, np.maximum((1 - low) * (left - reject),
                                        (1 - high) * (right - reject))), middle


class Bellman:
    """Gridded debt values, not gridded price controls.

    Each interval is bounded by the chord of its sale continuation values.
    Convexity in debt follows from optimizing positive-part terminal receipts.
    Chords of upper bounds therefore bound the true continuation even when
    the endpoints are themselves interpolated upper bounds.
    """

    EPS = 4e-15
    BATCH = 16384

    def __init__(self, horizon, stock, debt, scale, revenue, deadline):
        self.horizon = horizon
        self.stock = stock
        self.debt = debt
        self.scale = scale
        self.revenue, self.rev_offer = revenue
        self.tables = {}
        self.deadline = deadline

    def at(self, remaining, stock, debt):
        if not remaining or not stock:
            return np.maximum(-debt, 0)
        start, table = self.tables[remaining, stock]
        index = np.clip(debt * self.scale - start, 0, len(table) - 1)
        lo = np.minimum(index.astype(np.intp), len(table) - 2)
        value = table[lo] + (index - lo) * (table[lo + 1] - table[lo])
        value = np.where(debt >= min(remaining, stock), 0, value)
        return np.where(debt <= 0, self.revenue[remaining, stock] - debt, value)

    def optimize(self, remaining, stock, debt, on_grid=False):
        """Return a global chord upper estimate and continuous greedy offers."""
        check_time(self.deadline)
        cap = min(remaining, stock)
        value = np.zeros_like(debt)
        price = np.ones_like(debt)
        secured = debt <= 0
        value[secured] = self.revenue[remaining, stock] - debt[secured]
        price[secured] = self.rev_offer[remaining, stock]
        live = np.flatnonzero((debt > 0) & (debt < cap))
        for offset in range(0, live.size, self.BATCH):
            index = live[offset:offset + self.BATCH]
            balances = debt[index]
            if cap == 1:
                value[index], price[index] = one_sale(remaining, balances)
            else:
                value[index], price[index] = self.search(remaining, stock, balances, on_grid)
        return value, price

    def search(self, remaining, stock, debt, on_grid):
        scale = self.scale
        reject = self.at(remaining - 1, stock, debt)

        def sale(price_rows, candidate):
            return self.at(remaining - 1, stock - 1, debt[price_rows] - candidate)

        def accept(rows, candidate, improvement):
            np.maximum.at(best, rows, improvement)
            chosen = (best[rows] == improvement) & (improvement > 0)
            offer[rows[chosen]] = candidate[chosen]

        rows = np.arange(debt.size, dtype=np.intp)
        offer = np.maximum(0.5, 0.5 + 0.5 * debt / min(remaining, stock))
        best = np.maximum(0, (1 - offer) * (sale(rows, offer) - reject))
        offer[best == 0] = 1
        lo = np.zeros(debt.size, dtype=np.int32)
        left = sale(rows, 0)
        right = sale(rows, 1)
        width = scale
        while rows.size:
            check_time(self.deadline)
            low = lo / scale
            high = (lo + width) / scale
            potential, candidate = chord_optimum(low, high, left, right, reject[rows])
            if width == 1 and on_grid:
                accept(rows, candidate, potential)
                break
            if width == 1:
                split = np.clip(debt[rows] - np.floor((debt[rows] - low) * scale) / scale,
                                low, high)
                knot = sale(rows, split)
                val_a, price_a = chord_optimum(low, split, left, knot, reject[rows])
                val_b, price_b = chord_optimum(split, high, knot, right, reject[rows])
                accept(rows, np.where(val_a >= val_b, price_a, price_b), np.maximum(val_a, val_b))
                break
            accept(rows, candidate, (1 - candidate) * (sale(rows, candidate) - reject[rows]))
            keep = potential > best[rows] + self.EPS
            rows, lo, left, right = rows[keep], lo[keep], left[keep], right[keep]
            width //= 2
            mid = sale(rows, (lo + width) / scale)
            rows = np.concatenate((rows, rows))
            lo = np.concatenate((lo, lo + width))
            left, right = np.concatenate((left, mid)), np.concatenate((mid, right))
        return reject + best + self.EPS, offer

    def build(self):
        scale = self.scale
        ceil_debt = int(np.ceil(self.debt * scale))
        for remaining in range(1, self.horizon):
            low_stock = max(1, self.stock - (self.horizon - remaining))
            for stock in range(low_stock, self.stock + 1):
                lo = max(0, int(np.floor(self.debt * scale)) - (self.stock - stock) * scale)
                hi = min(ceil_debt, min(remaining, stock) * scale)
                if hi <= lo:
                    self.tables[remaining, stock] = lo, np.zeros(2)
                    continue
                state_debt = np.arange(lo, hi + 1) / scale
                values, _ = self.optimize(remaining, stock, state_debt, on_grid=True)
                self.tables[remaining, stock] = lo, values

    def policy(self, tree):
        balances = np.array([self.debt])
        prices = []
        upper = None
        for elapsed, (sold, sale, reject) in enumerate(tree):
            remaining = self.horizon - elapsed
            action = np.ones_like(balances)
            for quantity in np.unique(sold):
                index = np.flatnonzero(sold == quantity)
                values, action[index] = self.optimize(remaining, self.stock - quantity, balances[index])
                if elapsed == 0:
                    upper = values[0]
            prices.append(action)
            balances = np.concatenate((balances[sale] - action[sale], balances[reject]))
        return prices, upper


def evaluate(tree, prices, debt):
    balance = np.array([debt])
    mass = np.ones(1)
    value = 0.0
    for (_, sale, reject), offer in zip(tree, prices):
        after_sale, after_reject = balance - offer, balance
        prob_sale, prob_reject = mass * (1 - offer), mass * offer
        equity_sale, equity_reject = np.maximum(-after_sale, 0), np.maximum(-after_reject, 0)
        equity_sale[sale] = 0
        equity_reject[reject] = 0
        value += np.sum(prob_sale * equity_sale) + np.sum(prob_reject * equity_reject)
        balance = np.concatenate((after_sale[sale], after_reject[reject]))
        mass = np.concatenate((prob_sale[sale], prob_reject[reject]))
    return float(value)


def export(output_path, prices, upper, value):
    archive = io.BytesIO()
    np.savez_compressed(archive, price=np.concatenate(prices) * upper,
                        root_value=np.array([value]))
    document = {"npz_base64": base64.b64encode(archive.getvalue()).decode("ascii"),
                "objective": value}
    partial = output_path.with_name(output_path.name + ".partial")
    partial.write_text(json.dumps(document, separators=(",", ":")), encoding="utf-8")
    partial.replace(output_path)


def main(instance_path, output_path):
    instance = json.loads(instance_path.read_text(encoding="utf-8"))
    with np.load(instance_path.parent / instance["data_file"], allow_pickle=False) as sidecar:
        for field in sidecar.files:
            sidecar[field]
    horizon, stock = int(instance["horizon"]), int(instance["inventory"])
    upper, obligation = float(instance["price_upper"]), float(instance["debt"])
    debt = obligation / upper
    tree = make_tree(horizon, stock, upper, obligation)
    revenue = revenue_dp(horizon, stock)
    initial = [np.full(sold.size, 0.7) for sold, _, _ in tree]
    incumbent = evaluate(tree, initial, debt)
    export(output_path, initial, upper, incumbent * upper)

    deadline = DEADLINE - 8
    last_duration = 0.0
    for exponent in range(5, 18):
        start = time.monotonic()
        if start + last_duration * 1.65 >= deadline:
            break
        scale = 2 ** exponent
        try:
            bellman = Bellman(horizon, stock, debt, scale, revenue, deadline)
            bellman.build()
            prices, bound = bellman.policy(tree)
            candidate = evaluate(tree, prices, debt)
            if candidate >= incumbent:
                incumbent = candidate
                export(output_path, prices, upper, incumbent * upper)
            last_duration = time.monotonic() - start
            print(f"grid={scale:6d}  equity={incumbent * upper:.13f}  "
                  f"upper_estimate={bound * upper:.13f}  seconds={last_duration:.2f}",
                  file=sys.stderr, flush=True)
            del bellman
            if (bound - incumbent) * upper <= 5e-10:
                break
        except DeadlineReached:
            break


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
