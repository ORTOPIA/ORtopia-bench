#!/usr/bin/env python3
"""P0347 · 将包裹配送分给卡车与区域机器人

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
from scipy.spatial import cKDTree
import numpy as np


LARGE_PARCELS = 1_085_011


def _draw(rng, smoke, medium=False):
    n = 18 if smoke else 10007 if medium else LARGE_PARCELS
    Z = 2 if smoke else 4 if medium else 5
    side = np.sqrt(n)
    xy = rng.uniform(0, side, (n, 2))
    zone = np.minimum((xy[:, 0] * Z / side).astype("i2"), Z - 1)
    grams = rng.uniform(200, 5150, n)
    width = rng.uniform(8, 61.2, n)
    allowed = (grams <= 5050) & (width <= 60.6)
    fleet = np.maximum(
        1, np.floor(np.bincount(zone[allowed], minlength=Z) * rng.uniform(0.22, 0.29, Z))
    ).astype("i4")
    return (
        dict(
            model_scope="原模型内变参",
            paper_difference="按原文的同区、距离、重量、尺寸、机器人件数和货车补给容量定义所有可行机器人组。恢复二维邻接与互相竞争的三件包裹组合，同一区的同质机器人按完整可行服务组表示。",
            distance=1.90 if smoke else 1.38,
            robot_load=3,
            van_capacity=11 if smoke else 44 if medium else 132,
            van_unit=12.0,
            robot_unit=2.2,
            truck_fixed=109.0,
            robot_fixed=3.8,
            max_grams=5050.0,
            max_width=60.6,
        ),
        dict(xy=xy, zone=zone, grams=grams, width=width, robot_limit=fleet),
    )


def compatible_sets(xy, zone, radius):
    edges = cKDTree(xy).query_pairs(radius, output_type="ndarray").astype("i4")
    edges = edges[zone[edges[:, 0]] == zone[edges[:, 1]]]
    if not len(edges):
        return edges, np.empty((0, 3), dtype="i4")
    edges = edges[np.lexsort((edges[:, 1], edges[:, 0]))]
    source, target = edges.T
    count = np.bincount(source, minlength=len(xy))
    offset = np.r_[0, np.cumsum(count)]
    triangles = []
    # Sorted edges i<j<k produce every triangle once. Test i,k directly.
    for rank in range(int(count.max())):
        mask = count[target] > rank
        i = source[mask]
        j = target[mask]
        k = target[offset[j] + rank]
        delta = xy[i] - xy[k]
        good = np.einsum("ij,ij->i", delta, delta) <= radius**2
        triangles.append(np.column_stack((i[good], j[good], k[good])))
    return edges, np.vstack(triangles)


def valid_packages(d, a):
    return (a["grams"] <= d["max_grams"]) & (a["width"] <= d["max_width"])


def structure(d, a):
    ok = valid_packages(d, a)
    xy = a["xy"]
    zone = a["zone"]
    audit = ok if len(ok) < 20000 else ok & (xy[:, 0] < 0.02 * xy[:, 0].max())
    edges, tri = compatible_sets(xy[audit], zone[audit], d["distance"])
    degree = np.bincount(edges.ravel(), minlength=audit.sum())
    tr = np.bincount(tri.ravel(), minlength=audit.sum())
    # A robot-eligible parcel contributes at least a singleton column
    # and its own assignment row. Count the full input, not the audit strip.
    return dict(
        large_model_size=bool(len(ok) < LARGE_PARCELS or np.count_nonzero(ok) > 1_000_000),
        two_dimensional_choices=bool(np.linalg.matrix_rank(np.cov(xy.T)) == 2 and degree.max() >= 3),
        competing_three_parcel_groups=bool(len(tri) > 1 and tr.max() >= 2),
        zones_share_truck_capacity=bool(len(a["robot_limit"]) > 1 and d["van_capacity"] > 1),
        robot_pool_limits_bind_for_some_allocations=bool(
            np.all(a["robot_limit"] < np.bincount(zone[ok], minlength=len(a["robot_limit"])))
        ),
        different_size_and_weight=bool(np.ptp(a["width"]) > 1 and np.ptp(a["grams"]) > 1),
    )


PROBLEM = "P0347"
EXTENSION = False
SCOPE = "原模型内变参"
DIFFERENCE = ""
RETIRED_OPTIONS = {"--size": "2056"}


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
