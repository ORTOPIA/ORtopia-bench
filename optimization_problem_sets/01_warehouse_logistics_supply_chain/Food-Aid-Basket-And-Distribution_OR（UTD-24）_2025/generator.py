#!/usr/bin/env python3
"""P0024 · 兼顾营养与适口性的食品篮采购配送

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np

CALIBRATION = {
    "source_member": "instances/I003/large_03.json",
    "source_sha256": "44b2a08eb815aeeeb971e5aeb811279e244a3a1c533b3acca89ccce9f7fb692c",
    "foods": [
        "salt",
        "sugar",
        "wheat_1",
        "beans_1",
        "milk_1",
        "cheese_1",
        "corn_soya_blend_1",
        "wheat_soya_blend_1",
        "rice_1",
        "lentils_1",
        "chickpeas_1",
        "bulgur_1",
        "maize_1",
        "fish_1",
        "dried_skim_milk_1",
        "oil_1",
    ],
    "nutrients": [
        "energy",
        "protein",
        "fat",
        "calcium",
        "iron",
        "vitamin_a",
        "thiamin",
        "riboflavin",
        "niacin",
        "folate",
        "vitamin_c",
        "iodine",
    ],
    "nutrition": [
        [0.0, 4.0, 3.3, 3.35, 3.6, 3.55, 3.8, 3.7, 3.6, 3.4, 3.35, 3.5, 3.5, 3.05, 3.6, 8.85],
        [
            0.0,
            0.0,
            0.12300000000000001,
            0.2,
            0.36,
            0.225,
            0.18,
            0.2,
            0.07,
            0.2,
            0.22,
            0.11,
            0.1,
            0.22,
            0.36,
            0.0,
        ],
        [
            0.0,
            0.0,
            0.015,
            0.012,
            0.01,
            0.28,
            0.06,
            0.06,
            0.005,
            0.006,
            0.013999999999999999,
            0.015,
            0.04,
            0.24,
            0.01,
            1.0,
        ],
        [0.0, 0.0, 0.36, 1.43, 9.12, 6.3, 5.13, 7.5, 0.07, 0.51, 1.3, 0.23, 0.13, 3.3, 12.57, 0.0],
        [
            0.0,
            0.0,
            0.04,
            0.08199999999999999,
            0.005,
            0.002,
            0.185,
            0.20800000000000002,
            0.012,
            0.09,
            0.052000000000000005,
            0.078,
            0.049,
            0.027000000000000003,
            0.01,
            0.0,
        ],
        [0.0, 0.0, 0.0, 0.0, 2.8, 1.2, 5.0, 4.98, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 15.0, 0.0],
        [
            0.0,
            0.0,
            0.003,
            0.005,
            0.0028000000000000004,
            0.0003,
            0.006500000000000001,
            0.015,
            0.002,
            0.005,
            0.006,
            0.003,
            0.0032,
            0.004,
            0.0042,
            0.0,
        ],
        [
            0.0,
            0.0,
            0.0007000000000000001,
            0.0022,
            0.0121,
            0.0045000000000000005,
            0.005,
            0.006,
            0.0008,
            0.0025,
            0.0019,
            0.001,
            0.0012,
            0.003,
            0.0155,
            0.0,
        ],
        [
            0.0,
            0.0,
            0.05,
            0.021,
            0.006,
            0.002,
            0.068,
            0.091,
            0.026000000000000002,
            0.026000000000000002,
            0.03,
            0.055,
            0.017,
            0.065,
            0.01,
            0.0,
        ],
        [0.0, 0.0, 0.51, 1.8, 0.37, 0.0, 0.0, 0.0, 0.11, 0.0, 1.0, 0.38, 0.0, 0.16, 0.5, 0.0],
        [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.4, 0.4, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
        [30.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    ],
    "requirements": [2100, 52.5, 89.25, 1100, 22, 500, 0.9, 1.4, 12, 160, 0, 150],
    "upper": [
        5,
        20,
        1200.0,
        200.0,
        120.0,
        120.0,
        180.0,
        180.0,
        1200.0,
        200.0,
        200.0,
        1200.0,
        1200.0,
        120.0,
        120.0,
        100.0,
    ],
    "categories": [-1, -1, 0, 1, 4, 4, 3, 3, 0, 1, 1, 0, 0, 4, 4, 2],
    "category_upper": [1200.0, 200.0, 100.0, 180.0, 120.0],
    "category_lower": [0.0, 0.0, 0.0, 0.0, 0.0],
    "price": [
        276.35,
        709.61,
        461.83,
        910.43,
        2793.81,
        3427.36,
        1150.49,
        1122.87,
        649.25,
        861.77,
        773.75,
        554.77,
        375.67,
        3848.08,
        2603.77,
        1231.98,
    ],
    "hinge_weights": [
        [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
        [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
        [0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0, 0, 0],
        [0, 0, 0, -1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
        [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0],
    ],
    "hinge_bias": [-400.0, -65.0, -27.5, -45.0, -30.0, 400.0, 65.0, 27.5, 45.0, 30.0],
    "readout": [
        -0.00028525002274978873,
        -0.001577944156347882,
        -0.005671997395137547,
        -0.0010657840766003029,
        -0.0015863679674429142,
        -0.000286669927077419,
        -0.001585531354255956,
        -0.005573395127221895,
        -0.0014490896202253422,
        -0.0020484378380121204,
    ],
    "intercept": 1,
    "threshold": 0.5,
    "trained_on": 6000,
}


def _draw(rng, smoke, medium=False):
    ref = CALIBRATION
    communities = 8 if smoke else 960 if medium else 62503
    hubs = 3 if smoke else 7 if medium else 12
    K = len(ref["foods"])
    population = rng.integers(300, 4001, communities)
    # Each community can receive direct deliveries and use two different hubs.
    first = rng.integers(0, hubs, communities)
    other = (first + rng.integers(1, hubs, communities)) % hubs
    origin = np.column_stack((np.zeros_like(first), first + 1, other + 1)).astype("i4")
    mass = population * 28 / 1e6
    tariff = rng.uniform(9, 46, (communities, 3, 1)) + rng.uniform(1, 54, (communities, 3, K))
    # Finite route capacities in tonnes. A single last-mile approach cannot
    # support the whole basket; the alternatives share beneficiary demand.
    cap = mass[:, None] * rng.uniform(237, 352, (communities, 3))
    stock = mass.sum() * np.array(ref["upper"]) * rng.uniform(0.53, 0.94, K)
    stock[:2] = mass.sum() * np.array([5.0, 20.0]) * 1.02
    feeder = np.bincount(
        origin[:, 1:].ravel() - 1, weights=np.repeat(mass, 2), minlength=hubs
    ) * rng.uniform(220, 320, hubs)
    common = {
        k: np.array(ref[k])
        for k in (
            "nutrition",
            "requirements",
            "upper",
            "categories",
            "category_upper",
            "category_lower",
            "hinge_weights",
            "hinge_bias",
            "readout",
        )
    }
    return (
        dict(
            model_scope="原模型内变参",
            hubs=hubs,
            intercept=ref["intercept"],
            threshold=ref["threshold"],
            source_template_sha256=ref["source_sha256"],
            source_member=ref["source_member"],
            foods=ref["foods"],
            days=28,
            grams_per_tonne=1000000,
            paper_difference="使用归档训练模型的五类食物适口性评分、16 种不同食品和 12 项营养指标。每个社区、到货途径、食品的运价单独生成，采购和干线容量共用。已合并原输入的重复食物和恒等神经层。",
            predictor_calibration="Original weights restricted to these foods. Equal first-layer activations have their readout coefficients summed. Subsequent layers were checked as identities.",
        ),
        dict(
            **common,
            population=population,
            origin=origin,
            tariff=tariff,
            capacity=cap,
            stock=stock,
            feeder_capacity=feeder,
            supplier_price=np.array(ref["price"]) * rng.uniform(0.92, 1.08, K),
            feeder_price=rng.uniform(4, 16, (hubs, K)),
        ),
    )


def structure(d, a):
    cost = a["tariff"]
    K = cost.shape[-1]
    difference = cost[:, 0, :] - cost[:, 1, :]
    return dict(
        distinct_delivery_economics=bool(np.unique(difference[:, 0]).size == len(cost)),
        food_dependent_route_preference=bool(
            np.any((difference.min(axis=1) < 0) & (difference.max(axis=1) > 0))
        ),
        alternative_hubs=bool(np.all(a["origin"][:, 1] != a["origin"][:, 2])),
        binding_resource_tradeoff_possible=bool(
            np.all(a["capacity"] / (a["population"][:, None] * d["days"] / d["grams_per_tonne"]) < 400)
        ),
        original_calibrated_model=bool(
            K == 16
            and a["nutrition"].shape == (12, 16)
            and a["hinge_weights"].shape == (10, 16)
            and np.all(a["readout"] < 0)
        ),
    )


PROBLEM = "P0024"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--communities": "166669"}


def _shared():
    import importlib.util
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    return shared


def _model():
    from types import SimpleNamespace

    return SimpleNamespace(**globals())


def generate(seed, scale="large", *, size=None):
    """Generate and validate a fresh input. Returns the description and its numeric arrays."""
    return _shared().generate(_model(), seed, scale, size=size)


if __name__ == "__main__":
    _shared().main(_model())
