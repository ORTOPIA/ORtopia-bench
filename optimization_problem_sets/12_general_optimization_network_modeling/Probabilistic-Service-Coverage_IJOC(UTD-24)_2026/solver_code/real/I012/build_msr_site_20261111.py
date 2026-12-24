"""Materialize the original P0432 chance-cover coefficients across the measured Cambridge site."""

import hashlib
import json
from pathlib import Path

import numpy as np


ROOT = Path(__file__).resolve().parents[2]
SITE = Path(__file__).resolve().parent / "MSR_Cambridge_site_20261111"
PREVIOUS = SITE.parent / "MSR_Cambridge_proj1_20261111"
DATA = ROOT / "数据实例" / "I012"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def artifact(path):
    return {"path": str(path.relative_to(ROOT)), "bytes": path.stat().st_size, "sha256": digest(path)}


def save_json(path, contents):
    encoded = (json.dumps(contents, ensure_ascii=False, indent=2) + "\n").encode("utf8")
    if path.exists():
        if path.read_bytes() != encoded:
            raise ValueError(f"Previously recorded data differ at {path}")
        return
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_bytes(encoded)
    temporary.replace(path)


def materialize(scan, folder):
    index = SITE / scan["index_file"]
    assert digest(index) == scan["index_sha256"]
    with np.load(index, allow_pickle=False) as fields:
        first = fields["first_page"].astype(np.int64)
        length = fields["page_count"].astype(np.int64)
        frequency = fields["frequency"]
        low = fields["page_run_first"].astype(np.int64)
        high = fields["page_run_end"].astype(np.int64)
    n, s, k = scan["distinct_read_pages"], scan["distinct_page_footprints"], scan["distinct_support_incidences"]
    assert len(first) == len(length) == len(frequency) == s and length.sum() == k
    assert (high-low).sum() == n and (high>low).all() and (low[1:]>high[:-1]).all()
    assert n < 2**32 and frequency.sum() == scan["reads"] and (frequency < 2**32).all()
    offsets = np.r_[0, np.cumsum((high-low)[:-1])]
    owner = np.searchsorted(low, first, side="right")-1
    assert (owner>=0).all() and (first+length<=high[owner]).all() and (length>0).all()
    rank = first - low[owner] + offsets[owner]
    # Empty volumes, if present, contribute zero coefficients to the site model.
    files = {key: folder / name for key, name in [
        ("pages","page_ids.npy"), ("scenarios","scenarios.npy"), ("incidence","incidence.npy")]}
    descriptors = {}
    for key, path in files.items():
        shape = {"pages":(n,), "scenarios":(s,3), "incidence":(k,)}[key]
        tmp = path.with_name(path.name+".building")
        values = np.lib.format.open_memmap(tmp, mode="w+", dtype="<u4", shape=shape)
        if key == "pages":
            for i in range(0, n, 1_000_000):
                ids = np.arange(i,min(i+1_000_000,n),dtype=np.int64)
                run = np.searchsorted(offsets,ids,side="right")-1
                values[i:i+len(ids)] = low[run]+ids-offsets[run]
        elif key == "scenarios":
            values[:,0], values[:,1], values[:,2] = rank, length, frequency
        else:
            pos = 0
            for i in range(0,s,32000):
                span = length[i:i+32000]
                count = int(span.sum())
                starts = np.r_[0,np.cumsum(span[:-1])]
                values[pos:pos+count] = np.arange(count,dtype=np.int64)+np.repeat(rank[i:i+len(span)]-starts,span)
                pos += count
            assert pos == k
        values.flush()
        del values
        if path.exists():
            if digest(path) != digest(tmp):
                raise ValueError(f"Pre-existing materialized array differs at {path}")
            tmp.unlink()
        else:
            tmp.replace(path)
        descriptors[key] = artifact(path)
    return descriptors


def build_volume(scan, member):
    name = scan["file"]
    volume = name.removesuffix(".csv.gz")
    assert volume == scan["host"] + "_" + str(scan["logical_volume"])
    source_path = (PREVIOUS if member["source"]=="previous_directory" else SITE) / name
    source = artifact(source_path)
    assert source["bytes"] == member["size"] and source["sha256"] == scan["compressed_sha256"] == member["sha256"]
    source["publisher_md5"] = member["publisher_md5"]
    folder = DATA / volume
    folder.mkdir(parents=True, exist_ok=True)
    checkpoint = folder / "volume.json"
    if checkpoint.exists():
        record = json.loads(checkpoint.read_bytes())
        assert record["trace"]==source and record["index_sha256"]==scan["index_sha256"]
        for key in ("pages","scenarios","incidence"):
            assert artifact(ROOT/record[key]["path"]) == record[key]
        return record
    if volume == "proj_1":
        original = ROOT / "数据实例" / "I011"
        original_input = json.loads((original/"msr_proj1_page_cover.json").read_bytes())
        assert original_input["source"]["sha256"] == source["sha256"]
        assert scan["reads"]==original_input["p"]["denominator"] and scan["distinct_read_pages"]==original_input["n"]
        assert scan["distinct_page_footprints"]==original_input["s"] and scan["distinct_support_incidences"]==original_input["linear_rows_by_family"]["scenario_page_links"]
        specs = {"pages":original_input["A"]["row_and_column_logical_page_ids"],
                 "scenarios":original_input["xi"]["row_length_and_frequency"],
                 "incidence":original_input["xi"]["positive_entry_column_indices"]}
        arrays = {key:artifact(original/spec["path"]) for key,spec in specs.items()}
        assert all(arrays[key]["sha256"]==spec["sha256"] for key,spec in specs.items())
    else:
        arrays = materialize(scan, folder)
    record = {"volume_id":volume, "host":scan["host"], "logical_volume":scan["logical_volume"],
              "n":scan["distinct_read_pages"],"s":scan["distinct_page_footprints"],
              "incidences":scan["distinct_support_incidences"],"reads":scan["reads"],"writes":scan["writes"],
              "full_file_counts":scan["full_file_counts"],"excluded_before":scan["excluded_before"],
              "excluded_at_or_after_end":scan["excluded_at_or_after_end"],
              "trace":source,"index_sha256":scan["index_sha256"],**arrays}
    save_json(checkpoint,record)
    return record


def main():
    screen = SITE/"site_week_page_support_screen.json"
    distribution_file = SITE/"verified_official_distribution.json"
    report = json.loads(screen.read_bytes())
    assert report["week_end_exclusive_filetime"]-report["week_start_filetime"] == 7*24*60*60*10_000_000
    assert digest(distribution_file) == report["verified_distribution_sha256"]
    if not report["strict_1b_pass"]:
        raise ValueError("The complete measured site falls below its required billion tier")
    members = {m["file"]:m for m in json.loads(distribution_file.read_bytes())["files"]}
    scans = report["volumes"]
    assert len(scans)==len(members)==36 and {s["file"] for s in scans}==set(members)
    official = {name.lstrip("*"):checksum for checksum,name in
                (line.split() for line in (SITE/"MD5.txt").read_text("ascii").splitlines())}
    assert official == {name:m["publisher_md5"] for name,m in members.items()}
    volumes = []
    for scan in sorted(scans,key=lambda s:s["file"]):
        scan_file = SITE / report["scan_files"][scan["file"]]
        assert digest(scan_file) == report["scan_sha256"][scan["file"]]
        assert scan == json.loads(scan_file.read_bytes())
        volumes.append(build_volume(scan,members[scan["file"]]))
        print(volumes[-1]["volume_id"],volumes[-1]["n"],flush=True)
    n, s, incidences, reads = (sum(v[key] for v in volumes) for key in ("n","s","incidences","reads"))
    assert 2*n+s == report["variables"] and n+incidences+1 == report["linear_rows"]
    assert min(2*n+s,n+incidences+1)>10**9 and reads==report["totals"]["reads"]
    result = {
        "problem_id":"P0432","instance_id":"I012","format":"P0432 finite-support MIP with sparse per-volume coefficient arrays",
        "n":n,"m":n,"s":s,"read_operations":reads,"write_operations":sum(v["writes"] for v in volumes),
        "c":{"bytes_per_resident_page":4096},"A":"Identity on actual (host,logical volume,4 KiB page) keys.",
        "xi":"Every distinct observed read footprint is one scenario, supported on its volume-local listed page ranks. All other coefficients are zero.",
        "p":"Per-row observed frequency divided by the total number of observed reads across all included volumes.",
        "epsilon":{"numerator":1,"denominator":20},
        "week_start_filetime":report["week_start_filetime"],"week_end_exclusive_filetime":report["week_end_exclusive_filetime"],
        "raw_event_count":sum(v["full_file_counts"]["events"] for v in volumes),
        "events_excluded_before_window":sum(v["excluded_before"]["events"] for v in volumes),
        "events_excluded_at_or_after_end":sum(v["excluded_at_or_after_end"]["events"] for v in volumes),
        "time_filter":"Only operations issued in [2007-02-22 17:00:00 UTC, 2007-03-01 17:00:00 UTC). Source archives and full files were verified before applying the timestamp restriction.",
        "row_order":"Per-volume x[k]>=v[k] for each tracked page and v[k]>=z[i] for each recorded positive incidence. Then one site-wide row 20*sum(frequency[i]*z[i])>=19*read_operations. Binary domains excluded from row counts.",
        "scope":"One measured Cambridge production site and its whole published weekly collection. Volume-scoped resident pages and total capacity are planning decisions. Full-read coverage targets the observed demand distribution across all volumes. The trace supplies no contractual hit rate, deployed cache policy, cache warmup cost, latency benefit or physical allocation.",
        "original_model_variables":2*n+s,"original_linear_constraints":n+incidences+1,
        "linear_rows_by_family":{"page_coverage":n,"scenario_page_links":incidences,"site_chance_constraint":1},
        "source_distribution":artifact(distribution_file),"source_screen":artifact(screen),
        "source_readme":artifact(SITE/"README.txt"),"source_md5_list":artifact(SITE/"MD5.txt"),
        "source_citation":"Narayanan, Donnelly, and Rowstron, Write Off-Loading: Practical Power Management for Enterprise Storage, FAST 2008.",
        "source_paper_url":"https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/write-offloading-fast-2008.pdf",
        "builder_sha256":digest(Path(__file__)), "model_sha256":digest(ROOT/"02_mathematical_model.tex"),
        "volumes":volumes}
    save_json(DATA/"msr_site_page_cover.json",result)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable integrity checks")
    main()
