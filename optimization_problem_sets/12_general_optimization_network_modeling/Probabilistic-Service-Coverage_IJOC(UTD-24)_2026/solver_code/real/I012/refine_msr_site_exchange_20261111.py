"""Improve the native MSR site allocation using actual partial hits and private pages."""

from collections import Counter
import json
from pathlib import Path

import numpy as np

from build_msr_site_20261111 import DATA, ROOT, artifact, digest, save_json
from solve_msr_site_20261111 import OUT, write_vector


INPUT = DATA / "msr_site_page_cover.json"
BASE = OUT / "msr_site_page_cover_solution.json"
DEST = OUT / "exchange_20261111"
STEP = 200_000


def blocks(rows):
    for offset in range(0, len(rows), STEP):
        section = slice(offset, offset + STEP)
        lo, width, weight = rows[section].T
        yield section, lo, lo + width, weight


def cumulative(mask):
    # Each single volume has fewer than 2**31 page ranks.
    prefix = np.empty(len(mask) + 1, dtype=np.int32)
    prefix[0] = 0
    np.cumsum(mask, dtype=np.int32, out=prefix[1:])
    return prefix


def cover_count(n, rows, keep):
    delta = np.zeros(n + 1, dtype=np.int32)
    for section, lo, hi, _ in blocks(rows):
        active = keep[section]
        np.add.at(delta, lo[active], 1)
        np.subtract.at(delta, hi[active], 1)
    np.cumsum(delta, dtype=np.int32, out=delta)
    assert delta[-1] == 0
    return delta[:-1]


def row_sums(rows, mask):
    prefix = cumulative(mask)
    counts = np.empty(len(rows), dtype=np.int32)
    for section, lo, hi, _ in blocks(rows):
        counts[section] = prefix[hi] - prefix[lo]
    return counts


def improve_volume(vol, prior):
    n, s = vol["n"], vol["s"]
    assert max(n,s) < 2**31 and prior["volume_id"] == vol["volume_id"]
    descriptor = vol["scenarios"]
    rows = np.load(ROOT / descriptor["path"], mmap_mode="r", allow_pickle=False)
    assert artifact(ROOT / descriptor["path"]) == descriptor and rows.shape == (s,3)
    old = prior["decision_vectors"]["x"]
    path = ROOT / old["path"]
    assert digest(path) == old["sha256"] and old["bit_length"] == n
    resident = np.unpackbits(np.fromfile(path,np.uint8), bitorder="little", count=n)
    assert int(resident.sum()) == prior["reserved_pages"]
    missing = row_sums(rows, resident == 0)
    assert int(rows[:,2][missing==0].sum(dtype=np.int64)) == prior["served_reads"]
    # Missing is bounded by the footprint length. Multiplication uses int64.
    admit = np.empty(s, dtype=bool)
    for section, _, _, weight in blocks(rows):
        admit[section] = missing[section] <= 16 * weight.astype(np.int64)
    del missing
    resident = cover_count(n, rows, admit) > 0
    del admit
    served = row_sums(rows, ~resident) == 0
    private = row_sums(rows, cover_count(n, rows, served) == 1)
    return rows, served, private


def main():
    instance = json.loads(INPUT.read_bytes())
    previous = json.loads(BASE.read_bytes())
    assert digest(INPUT) == previous["input_sha256"]
    allocated = {r["volume_id"]:r for r in previous["volumes"]}
    offered = Counter()
    admitted_hits = 0
    for vol in instance["volumes"]:
        rows, served, private = improve_volume(vol, allocated[vol["volume_id"]])
        weight = rows[:,2]
        admitted_hits += int(weight[served].sum(dtype=np.int64))
        saves, groups = np.unique(private[served & (weight==1) & (private>0)],return_counts=True)
        offered.update(dict(zip(saves.tolist(), groups.tolist())))
        del rows, served, private, weight
    target = previous["required_served_reads"]
    surplus = admitted_hits - target
    drop = {}
    for saving, count in sorted(offered.items(), reverse=True):
        take = min(surplus, count)
        if take:
            drop[saving] = take
            surplus -= take
    print("after admission", admitted_hits, "exchange counts", drop, flush=True)
    results = []
    DEST.mkdir(parents=True, exist_ok=True)
    for vol in instance["volumes"]:
        vid = vol["volume_id"]
        rows, served, private = improve_volume(vol, allocated[vid])
        remaining = served.copy()
        for saving in sorted(drop,reverse=True):
            if not drop[saving]:
                continue
            candidates = np.flatnonzero(served & (rows[:,2]==1) & (private==saving))
            take = min(len(candidates), drop[saving])
            remaining[candidates[:take]] = False
            drop[saving] -= take
        resident = cover_count(vol["n"], rows, remaining) > 0
        actual = row_sums(rows, ~resident) == 0
        assert np.array_equal(actual,remaining)
        folder = DEST / vid
        folder.mkdir(exist_ok=True)
        vectors = {k:write_vector(folder,k,v) for k,v in (("x",resident),("v",resident),("z",actual))}
        results.append({"volume_id":vid, "reserved_pages":int(resident.sum()),
                        "served_reads":int(rows[:,2][actual].sum(dtype=np.int64)),
                        "served_footprints":int(actual.sum()), "decision_vectors":vectors})
        del rows, resident, served, remaining, actual, private
    pages = sum(r["reserved_pages"] for r in results)
    hits = sum(r["served_reads"] for r in results)
    assert not any(drop.values()) and hits == target+surplus and pages < previous["reserved_pages"]
    cost = instance["c"]["bytes_per_resident_page"]
    answer = {k:v for k,v in previous.items() if k not in ("priority_cutoff","method","volumes")}
    answer.update(volumes=results, served_reads=hits, reserved_pages=pages, objective_value=pages*cost,
                  base_result_sha256=digest(BASE), solver_sha256=digest(Path(__file__)),
                  method="Complete real intervals whose missing page count is at most 16 times the observed frequency. Remove single-read intervals in descending order of pages private to that hit, within the global surplus. Retain exactly the union of the remaining admitted intervals and recalculate every hit.")
    save_json(DEST / "solution.json", answer)
    print("improved", pages, hits, pages * cost, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main()
