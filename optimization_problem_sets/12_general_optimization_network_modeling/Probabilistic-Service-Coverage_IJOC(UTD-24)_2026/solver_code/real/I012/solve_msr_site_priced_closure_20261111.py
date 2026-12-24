"""Combine nested priced closures, keeping every real footprint and the original global target."""

import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path

import numpy as np

from build_msr_site_20261111 import DATA, ROOT, artifact, digest, save_json
from refine_msr_site_exchange_20261111 import cumulative, row_sums, cover_count
from solve_msr_site_20261111 import OUT, write_vector


SOURCE = DATA / "msr_site_page_cover.json"
DEST = OUT / "priced_allocation_20261111"


def run_mask(n, path):
    runs = np.fromfile(path,dtype="<u4").reshape(-1,2)
    assert (runs[:,0] < runs[:,1]).all() and (runs[:,1] <= n).all()
    assert (runs[1:,0] > runs[:-1,1]).all()
    mask = np.zeros(n+1, dtype=bool)
    mask[runs.ravel()] = True
    # cumsum parity avoids depending on NumPy's boolean XOR accumulation.
    np.cumsum(mask, dtype=np.uint8, out=mask.view(np.uint8))
    np.bitwise_and(mask.view(np.uint8), 1, out=mask.view(np.uint8))
    assert not mask[-1]
    return mask[:-1]


def components(vol, low_path, high_path):
    n = vol["n"]
    spec = vol["scenarios"]
    assert artifact(ROOT/spec["path"]) == spec and n < 2**31
    rows = np.load(ROOT/spec["path"],mmap_mode="r",allow_pickle=False)
    assert rows.shape == (vol["s"],3)
    low, high = run_mask(n,low_path), run_mask(n,high_path)
    assert np.all(low <= high)
    keep = row_sums(rows, ~low)==0
    changed = np.flatnonzero((~keep) & (row_sums(rows, ~high)==0))
    optional = cumulative(high & ~low)
    # Delete pages selected at both endpoints. A gained scenario is still an
    # interval in the remaining coordinate system. Split independent groups
    # wherever the next interval shares no optional page with earlier ones.
    begin = optional[rows[changed,0]]
    end = optional[rows[changed,0] + rows[changed,1]]
    assert (end>begin).all()
    if len(changed):
        furthest = np.maximum.accumulate(end)
        starts = np.r_[0,np.flatnonzero(begin[1:] >= furthest[:-1])+1]
        stops = np.r_[starts[1:],len(changed)]
        costs = furthest[stops-1]-begin[starts]
        masses = np.add.reduceat(rows[changed,2],starts,dtype=np.int64)
        assert int(costs.sum(dtype=np.int64)) == int(optional[-1])
    else:
        assert not optional[-1]
        starts = stops = costs = masses = np.zeros(0,dtype=np.int64)
    return rows, keep, changed, stops-starts, costs, masses


def packed_class(costs, masses):
    assert (masses <= 2**32-1).all()
    return (costs.astype(np.uint64) << 32) | masses.astype(np.uint64)


def class_histogram(codes):
    ids, counts = np.unique(codes,return_counts=True)
    return dict(zip(ids.tolist(),counts.tolist()))


def take_classes(codes, quota):
    planned = np.fromiter((c for c,n in quota.items() if n>0),dtype=np.uint64)
    want = np.isin(codes, planned, kind="sort")
    ids, counts = np.unique(codes[want],return_counts=True)
    for code,count in zip(ids.tolist(),counts.tolist()):
        limit = min(count,quota[code])
        if count>limit:
            ids_in_class = np.flatnonzero(codes==code)
            want[ids_in_class[limit:]] = False
        quota[code] -= limit
    return want


def main(pilot, low_dir, high_dir, output_name):
    site = json.loads(SOURCE.read_bytes())
    if pilot:
        source = ROOT / "数据实例/I011/msr_proj1_page_cover.json"
        native = json.loads(source.read_bytes())
        volumes = [v for v in site["volumes"] if v["volume_id"]=="proj_1"]
        assert len(volumes)==1 and volumes[0]["trace"]["sha256"]==native["source"]["sha256"]
        for name, data in (("pages", native["A"]["row_and_column_logical_page_ids"]),
                           ("incidence", native["xi"]["positive_entry_column_indices"]),
                           ("scenarios", native["xi"]["row_length_and_frequency"])):
            assert ROOT / volumes[0][name]["path"] == source.parent / data["path"]
            assert volumes[0][name]["sha256"] == data["sha256"]
        reads = native["p"]["denominator"]
        assert volumes[0]["reads"] == reads
        dest = OUT.parent / "I011/priced_allocation_20261111"
        size = native["c"]["constant_bytes_per_logical_cache_page"]
    else:
        native, source, dest = site, SOURCE, DEST
        volumes, reads = site["volumes"], site["read_operations"]
        size = native["c"]["bytes_per_resident_page"]
    assert native["epsilon"]["numerator"]==1 and native["epsilon"]["denominator"]==20
    if output_name:
        assert Path(output_name).name==output_name and output_name.startswith("priced_allocation_")
        dest = dest.with_name(output_name)
    target = reads - reads//20
    hits = maximum_hits = 0
    sources, offers = {}, Counter()
    for vol in volumes:
        vid = vol["volume_id"]
        paths = [d / (vid+".u32le") for d in (low_dir,high_dir)]
        sources[vid] = [artifact(p) for p in paths]
        rows, keep, changed, lengths, costs, masses = components(vol,*paths)
        mass = int(rows[:,2][keep].sum(dtype=np.int64))
        hits += mass
        maximum_hits += mass + int(masses.sum())
        offers.update(class_histogram(packed_class(costs,masses)))
        del rows, keep, changed, lengths, costs, masses
    need = target-hits
    print("endpoint hit counts",hits,maximum_hits,"target",target,"classes",len(offers),flush=True)
    if not hits <= target <= maximum_hits:
        raise ValueError("The two closures do not span the chance constraint.")
    mask32 = 2**32-1
    order = sorted(offers, key=lambda c:(Fraction(c>>32,c & mask32),c & mask32))
    crossing = None
    unfilled = need
    for code in order:
        supply = offers[code]*(code & mask32)
        if unfilled <= supply:
            crossing = str(Fraction(code>>32,code & mask32))
            print("crossing pages/reads",crossing,"class",code>>32,code & mask32,
                  "units",offers[code],"remaining before class",unfilled,flush=True)
            break
        unfilled -= supply
    quota = {}
    for code in order:
        amount = min(offers[code],need // (code & mask32))
        if amount:
            quota[code] = amount
            need -= amount*(code & mask32)
    remainder = need
    temporary = {}
    unit_offers = Counter()
    for vol in volumes:
        vid = vol["volume_id"]
        paths = [ROOT / s["path"] for s in sources[vid]]
        assert [artifact(p) for p in paths] == sources[vid]
        rows, keep, changed, lengths, costs, masses = components(vol,*paths)
        selected = take_classes(packed_class(costs,masses),quota)
        keep[changed] = np.repeat(selected,lengths)
        resident = cover_count(vol["n"],rows,keep)>0
        missing = row_sums(rows,~resident)
        assert np.array_equal(missing==0,keep)
        temporary[vid] = np.packbits(resident,bitorder="little")
        if remainder:
            unit_offers.update(class_histogram(missing[(missing>0)&(rows[:,2]==1)]))
        del rows, keep, changed, lengths, costs, masses, resident, missing
    assert not any(quota.values())
    fill = {}
    for c,num in sorted(unit_offers.items()):
        take = min(need,num)
        if take:
            fill[c] = take
            need -= take
    assert need==0
    print("single-read remainder",remainder,"fill",fill,flush=True)
    dest.mkdir(exist_ok=True)
    results = []
    for vol in volumes:
        vid = vol["volume_id"]
        rows = np.load(ROOT/vol["scenarios"]["path"],mmap_mode="r",allow_pickle=False)
        resident = np.unpackbits(temporary.pop(vid),bitorder="little",count=vol["n"]).view(bool)
        if any(fill.values()):
            missing = row_sums(rows,~resident)
            unit = np.flatnonzero((rows[:,2]==1)&(missing>0))
            choose = missing==0
            choose[unit[take_classes(missing[unit],fill)]] = True
            resident = cover_count(vol["n"],rows,choose)>0
        actual = row_sums(rows, ~resident) == 0
        folder = dest / vid
        folder.mkdir(exist_ok=True)
        vectors = {k:write_vector(folder,k,v) for k,v in (("x",resident),("v",resident),("z",actual))}
        results.append({"volume_id":vid,"reserved_pages":int(resident.sum()),
                        "served_reads":int(rows[:,2][actual].sum(dtype=np.int64)),
                        "served_footprints":int(actual.sum()),"decision_vectors":vectors})
        del rows, actual, resident
    count = sum(r["reserved_pages"] for r in results)
    achieved = sum(r["served_reads"] for r in results)
    assert not any(fill.values()) and achieved>=target
    save_json(dest/"solution.json",{"instance_id":native["instance_id"],"status":"FEASIBLE","optimality_proven":False,
        "objective_unit":"reserved cache data bytes","objective_value":size*count,"reserved_pages":count,
        "available_pages":native["n"],"served_reads":achieved,"required_served_reads":target,
        "recorded_reads":reads,"original_variables":native["original_model_variables"],
        "original_linear_constraints":native["original_linear_constraints"],"input_sha256":digest(source),
        "solver_file":Path(__file__).name,"solver_sha256":digest(Path(__file__)),
        "lower_endpoint_hits":hits,"upper_endpoint_hits":maximum_hits,"group_crossing_price":crossing,
        "single_read_fill_target":remainder,
        "original_closure_files":sources,"volumes":results,
        "method":"For two nested allocations, split the gained empirical reads into groups sharing newly selected pages. Choose whole independent groups in increasing additional pages per additional read. Fill any remaining deficit with observed unit-frequency reads requiring the fewest missing pages, then materialize the union and recount all hits. Compare the resulting cost to an independently replayed lower bound."})
    print("priced feasible allocation", count, achieved, size*count, flush=True)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pilot", action="store_true", help="Use I011's own observed demand and chance row.")
    parser.add_argument("lower_directory",type=Path)
    parser.add_argument("upper_directory",type=Path)
    parser.add_argument("--output-name")
    args = parser.parse_args()
    main(args.pilot,args.lower_directory.resolve(),args.upper_directory.resolve(),args.output_name)
