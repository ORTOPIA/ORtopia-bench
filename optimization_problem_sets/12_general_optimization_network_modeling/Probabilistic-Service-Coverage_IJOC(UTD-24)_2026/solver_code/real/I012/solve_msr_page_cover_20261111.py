"""Solve the recorded P0432 page-cover instance by ranking whole observed read footprints."""

import hashlib
import json
from pathlib import Path

import numpy as np


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "数据实例" / "I011"
OUT = ROOT / "求解结果" / "大规模" / "I011"
STEP = 32000


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_array(spec):
    path = DATA / spec["path"]
    if path.stat().st_size != spec["bytes"] or digest(path) != spec["sha256"]:
        raise ValueError(f"Input integrity check failed for {path}")
    return np.load(path, mmap_mode="r", allow_pickle=False)


def batches(lengths):
    pos = 0
    for first in range(0, len(lengths), STEP):
        rows = slice(first, min(first + STEP, len(lengths)))
        span = lengths[rows].astype(np.int64)
        offsets = np.r_[0, np.cumsum(span)]
        yield rows, slice(pos, pos + int(offsets[-1])), offsets, span
        pos += int(offsets[-1])


def save_bits(name, bits):
    path = OUT / (name + "_bits.bin")
    packed = np.packbits(bits, bitorder="little")
    if path.exists():
        if path.stat().st_size != len(packed) or digest(path) != hashlib.sha256(packed).hexdigest():
            raise ValueError(f"Existing output differs at {path}")
    else:
        packed.tofile(path)
    return {"path": path.name, "sha256": digest(path), "bytes": len(packed), "bit_length": len(bits)}


def main():
    input_path = DATA / "msr_proj1_page_cover.json"
    spec = json.loads(input_path.read_text("utf8"))
    pages = read_array(spec["A"]["row_and_column_logical_page_ids"])
    scenarios = read_array(spec["xi"]["row_length_and_frequency"])
    links = read_array(spec["xi"]["positive_entry_column_indices"])
    n, s = len(pages), len(scenarios)
    assert (n,s)==(spec["n"],spec["s"]) and n==spec["m"]
    first, lengths, weights = scenarios.T
    reads = int(weights.sum(dtype=np.int64))
    epsilon = spec["epsilon"]
    den, num = epsilon["denominator"], epsilon["numerator"]
    assert reads==spec["p"]["denominator"] and 0<=num<den
    target = ((den-num)*reads + den-1)//den
    cost = spec["c"]["constant_bytes_per_logical_cache_page"]
    # At each priority rank admit the whole real range. Compute also the earlier
    # hits that arise when previously admitted ranges already cover it in full.
    order = np.argsort(-weights.astype(np.float64)/lengths, kind="stable")
    rank = np.empty(s,dtype=np.uint32)
    rank[order] = np.arange(s,dtype=np.uint32)
    del order
    activation = np.full(n,s,dtype=np.uint32)
    for rows, coefficients, offsets, span in batches(lengths):
        np.minimum.at(activation, links[coefficients], np.repeat(rank[rows],span))
    assert activation.max()<s
    del rank
    finish = np.empty(s,dtype=np.uint32)
    for rows, coefficients, offsets, span in batches(lengths):
        finish[rows] = np.maximum.reduceat(activation[links[coefficients]],offsets[:-1])
    mass = np.zeros(s,dtype=np.int64)
    np.add.at(mass,finish,weights)
    np.cumsum(mass,out=mass)
    assert mass[-1]==reads
    cutoff = int(np.searchsorted(mass,target))
    resident = activation<=cutoff
    served = finish<=cutoff
    del activation, finish
    count, hits = int(np.count_nonzero(resident)), int(weights[served].sum(dtype=np.int64))
    assert hits==mass[cutoff] and hits>=target and (cutoff==0 or mass[cutoff-1]<target)
    # Every served request needs its first page. With k pages available, at
    # most the sum of the k largest first-page read totals can be served.
    split = np.r_[0,np.flatnonzero(first[1:]!=first[:-1])+1]
    group_weights = np.add.reduceat(weights,split,dtype=np.int64)
    group_weights.sort()
    lower = int(np.searchsorted(np.cumsum(group_weights[::-1]),target))+1
    assert lower<=count<=n
    OUT.mkdir(parents=True,exist_ok=True)
    bits = {"x":save_bits("x",resident),"v":save_bits("v",resident),"z":save_bits("z",served)}
    result = {
        "instance_id":"I011","status":"FEASIBLE","optimality_proven":False,
        "objective_value":cost*count,"objective_unit":"reserved cache data bytes",
        "reserved_pages":count,"available_pages":n,"full_residency_bytes":cost*n,
        "served_reads":hits,"required_served_reads":target,"recorded_reads":reads,
        "served_distinct_footprints":int(np.count_nonzero(served)),
        "lower_bound_first_page_bytes":cost*lower,"lower_bound_first_page_count":lower,
        "first_page_bound_proof":"Each hit requires its first page. Frequencies grouped by first page give an upper bound on the possible number of hits from the selected pages. Sort those disjoint group totals descending to bound the minimum page count.",
        "decision_vectors":bits,"bit_order":"little, zero padding at the end, indices follow the stored input arrays",
        "method":"Grow by descending observed read frequency divided by footprint page count; stable input order breaks ties. Record every full footprint incidentally served by the accumulated pages; choose the earliest step reaching the exact integer target.",
        "input_sha256":digest(input_path),"solver_sha256":digest(Path(__file__)),
        "original_variables":2*n+s,"original_linear_constraints":n+len(links)+1}
    output = OUT / "msr_proj1_page_cover_solution.json"
    encoded = json.dumps(result,indent=2)+"\n"
    if output.exists() and output.read_text("utf8") != encoded:
        raise ValueError("Existing solution differs; preserve history using a new result")
    output.write_text(encoded,encoding="utf8")
    print(json.dumps({k:result[k] for k in ("reserved_pages","served_reads","required_served_reads","recorded_reads","objective_value","lower_bound_first_page_count")}))


if __name__=="__main__":
    main()
