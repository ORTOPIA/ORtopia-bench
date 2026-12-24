"""Allocate resident pages under a single read-hit probability target for the whole site."""

from collections import Counter
import json
from pathlib import Path

import numpy as np

from build_msr_site_20261111 import DATA, ROOT, artifact, digest, save_json
from solve_msr_page_cover_20261111 import batches


OUT = ROOT / "求解结果" / "大规模" / "I012"


def load_arrays(volume, verify):
    files = [volume[key] for key in ("scenarios","incidence")]
    if verify:
        for item in [volume["pages"],*files]:
            assert artifact(ROOT/item["path"])==item
    rows, links = [np.load(ROOT/item["path"],mmap_mode="r",allow_pickle=False) for item in files]
    assert rows.shape==(volume["s"],3) and links.shape==(volume["incidences"],)
    return rows, links


def hit_profile(volume, verify):
    rows, links = load_arrays(volume,verify)
    first, lengths, weights = rows.T
    n, s = volume["n"], len(rows)
    assert weights.sum(dtype=np.int64)==volume["reads"]
    scores = weights.astype(np.float64)/lengths
    order = np.argsort(-scores,kind="stable")
    scores = scores[order]
    rank = np.empty(s,dtype=np.uint32)
    rank[order] = np.arange(s,dtype=np.uint32)
    del order
    activation = np.full(n,s,dtype=np.uint32)
    for group, cols, offsets, span in batches(lengths):
        np.minimum.at(activation,links[cols],np.repeat(rank[group],span))
    del rank
    assert (activation<s).all()
    finish = np.empty(s,dtype=np.uint32)
    for group, cols, offsets, span in batches(lengths):
        finish[group] = np.maximum.reduceat(activation[links[cols]],offsets[:-1])
    mass = np.zeros(s,dtype=np.int64)
    np.add.at(mass,finish,weights)
    assert mass.sum()==volume["reads"]
    return scores, mass, activation, finish, first, weights


def histogram(volume):
    if volume["s"]==0:
        assert volume["n"]==volume["reads"]==0
        return Counter(),Counter()
    scores, mass, activation, finish, first, weights = hit_profile(volume,True)
    del activation, finish
    starts = np.r_[0,np.flatnonzero(scores[1:]!=scores[:-1])+1]
    demand = np.add.reduceat(mass,starts)
    anchors = np.r_[0,np.flatnonzero(first[1:]!=first[:-1])+1]
    totals, counts = np.unique(np.add.reduceat(weights,anchors,dtype=np.int64),return_counts=True)
    return Counter(dict(zip(scores[starts].tolist(),demand.tolist()))), Counter(dict(zip(totals.tolist(),counts.tolist())))


def threshold(hist, target):
    above = 0
    for score, hits in sorted(hist.items(),reverse=True):
        if above + hits >= target:
            return score, target-above
        above += hits
    raise ValueError("Target exceeds full residency")


def first_page_bound(hist,target):
    selected = 0
    for weight, multiplicity in sorted(hist.items(),reverse=True):
        if weight*multiplicity>=target:
            return selected + (target+weight-1)//weight
        selected += multiplicity
        target -= weight*multiplicity
    raise ValueError("First-page totals do not cover the observed reads")


def write_vector(folder,name,mask):
    path = folder/(name+"_bits.bin")
    tmp = folder/(name+"_bits.bin.tmp")
    np.packbits(mask,bitorder="little").tofile(tmp)
    if path.exists():
        if digest(path)!=digest(tmp):
            raise ValueError(f"Previously recorded vector differs at {path}")
        tmp.unlink()
    else:
        tmp.replace(path)
    return {**artifact(path),"bit_length":len(mask)}


def choose(volume,gate,remaining):
    if volume["s"]:
        scores,mass,activation,finish,first,weights = hit_profile(volume,False)
        before, end = (int(np.searchsorted(-scores,-gate,side=side)) for side in ("left","right"))
        tied_mass = np.cumsum(mass[before:end])
        consumed = min(remaining,int(tied_mass[-1]) if len(tied_mass) else 0)
        count = before + (int(np.searchsorted(tied_mass,consumed))+1 if consumed else 0)
        resident = activation<count
        served = finish<count
        hits = int(weights[served].sum(dtype=np.int64))
    else:
        consumed = hits = 0
        resident = served = np.zeros(0,dtype=bool)
    folder = OUT/volume["volume_id"]
    folder.mkdir(exist_ok=True,parents=True)
    vectors = {name:write_vector(folder,name,mask) for name,mask in (("x",resident),("v",resident),("z",served))}
    result = {"volume_id":volume["volume_id"],"reserved_pages":int(np.count_nonzero(resident)),
              "served_reads":hits,"served_footprints":int(np.count_nonzero(served)),"decision_vectors":vectors}
    return result,remaining-consumed


def main():
    source = DATA/"msr_site_page_cover.json"
    instance = json.loads(source.read_bytes())
    volumes = instance["volumes"]
    total = instance["read_operations"]
    target = (19*total+19)//20
    hits, anchors = Counter(),Counter()
    for volume in volumes:
        added_hits,added_anchors = histogram(volume)
        hits.update(added_hits)
        anchors.update(added_anchors)
        print("profile",volume["volume_id"],flush=True)
    assert sum(hits.values())==sum(k*v for k,v in anchors.items())==total
    score, remaining = threshold(hits,target)
    lower = first_page_bound(anchors,target)
    results = []
    for volume in volumes:
        record,remaining = choose(volume,score,remaining)
        results.append(record)
        print("allocation",volume["volume_id"],record["served_reads"],flush=True)
    count = sum(r["reserved_pages"] for r in results)
    served = sum(r["served_reads"] for r in results)
    cost = instance["c"]["bytes_per_resident_page"]
    assert remaining==0 and served>=target and lower<=count
    answer = {
        "instance_id":"I012","status":"FEASIBLE","optimality_proven":False,"objective_unit":"reserved cache data bytes",
        "objective_value":count*cost,"reserved_pages":count,"available_pages":instance["n"],"recorded_reads":total,
        "served_reads":served,"required_served_reads":target,"full_residency_bytes":instance["n"]*cost,
        "first_page_lower_bound_bytes":cost*lower,"original_variables":instance["original_model_variables"],
        "original_linear_constraints":instance["original_linear_constraints"],"input_sha256":digest(source),
        "solver_sha256":digest(Path(__file__)),"priority_cutoff":score,
        "method":"One priority order across all site reads ranks each distinct footprint by observed frequency per page, with volume and sorted footprint order breaking ties. Each newly admitted range also completes other footprints. Stop when all-volume hits attain the global probability target; individual volumes may take different hit rates. The lower bound charges each hit to its first logical page and sorts those disjoint page totals globally.",
        "bit_order":"Little bit order, by volume-local page/scenario rank; zero padding on the last byte.","volumes":results}
    save_json(OUT/"msr_site_page_cover_solution.json",answer)
    print("site",count,served,total,count*cost)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable integrity checks")
    main()
