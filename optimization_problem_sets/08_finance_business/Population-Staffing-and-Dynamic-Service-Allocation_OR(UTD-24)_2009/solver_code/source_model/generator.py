"""IV-04 original continuous-time population model, ten registered benchmark families.

Run with --native-root pointing to the native20 directory; --out is the delivery root.
Replay is deterministic for identical seed, registered anchor and Python runtime.
"""

import argparse
from copy import deepcopy
import hashlib
import json
import math
from pathlib import Path
import random


TIERS = {"small": (3, 100), "medium": (4, 10_000), "large": (3, 1_000_000)}


def file_hash(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def json_hash(data):
    standard = json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False)
    return hashlib.sha256(standard.encode("utf-8")).hexdigest()


def write_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(".json.pending")
    temporary.write_text(json.dumps(data, ensure_ascii=False, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    temporary.replace(path)


def occupancy_mean(atom, start, gamma):
    """E[Z(start)] under zero dispatch conditional on one joint intensity path."""
    m = len(gamma)
    mean = [0.0] * m
    for j, (left, right) in enumerate(zip(atom["knots"], atom["knots"][1:])):
        if left >= start:
            break
        dt = min(right, start) - left
        for i, hazard in enumerate(gamma):
            slope = (atom["rates"][j + 1][i] - atom["rates"][j][i]) / (right - left)
            end_rate = atom["rates"][j][i] + dt * slope
            survival = math.exp(-hazard * dt)
            duration = -math.expm1(-hazard * dt) / hazard
            age_moment = (duration - dt * survival) / hazard
            mean[i] = survival * mean[i] + end_rate * duration - slope * age_moment
    return mean


def scale_certificate(p, target):
    probe = p["T"] / 2
    atoms = p["arrival_law"]["atoms"]
    masses = [atom["weight"] for atom in atoms]
    means = [occupancy_mean(atom, probe, p["gamma"]) for atom in atoms]
    width = 1
    while width**p["m"] < target:
        width += 1
    ranges = []
    for i in range(p["m"]):
        center = sum(w * mean[i] for w, mean in zip(masses, means)) / sum(masses)
        low = max(1, round(center) - width // 2)
        ranges.append([low, low + width - 1])
    states = math.prod(hi - lo + 1 for lo, hi in ranges)
    return {
        "source_formulation": "continuous-time, unbounded population, history-adapted controls",
        "finite_lp_variables": None,
        "finite_lp_constraints": None,
        "target_per_family": target,
        "probe_minute": probe,
        "population_ranges_inclusive": ranges,
        "distinct_reachable_populations": states,
        "independently_selectable_activity_coordinates": p["ell"] * states,
        "distinct_pool_capacity_inequalities": p["r"] * states,
        "meaning": "Lower bounds on distinct entries in a state-indexed policy and source capacity rows at one time. The simulator does not assemble an LP of this size or discard states outside this box.",
        "reachability": "Choose one server per pool and zero dispatch until the probe. Conditional on each intensity path, each class has a Poisson arrival stream and independent exponential patience, hence independent Poisson live counts with strictly positive means integral(lambda_i(s)*exp(-gamma_i*(probe-s)) ds). Every integer vector in this box has positive probability. The box is centered on the unconditional zero-dispatch means.",
        "controls": "At the probe the observed population selects its own branch. For every activity j that branch may assign one server to j or remain idle until the next event. All selected populations have at least one customer of every class. Arbitrary allocations in the open cube (0,1/(2*ell))^ell on each branch are simultaneously feasible. Thus the activity coordinates can be independently varied under the permitted real control domain. Equation (2) gives one physically distinct capacity row per pool and population; a dedicated unit assignment can bind any one such row. After the next event the policy may idle. This construction supplies feasible source policies without anticipating an event or intensity atom.",
    }


def validate_parameters(p):
    classes, pools, services = p["m"], p["r"], p["ell"]
    if not (len(p["p"]) == len(p["gamma"]) == classes and len(p["c"]) == pools and
            len(p["activity_class"]) == len(p["activity_pool"]) == len(p["mu"]) == services):
        raise ValueError("Cost, hazard or incidence dimension mismatch")
    if set(p["activity_class"]) != set(range(1, classes + 1)) or set(p["activity_pool"]) != set(range(1, pools + 1)):
        raise ValueError("A class or pool has no admissible activity")
    if p["poisson_clock_law"]["rate"] != 1 or not all(math.isfinite(v) and v > 0 for v in p["p"] + p["gamma"] + p["mu"] + p["c"]):
        raise ValueError("Invalid population rates or costs")
    atoms = p["arrival_law"]["atoms"]
    if not atoms:
        raise ValueError("Missing arrival intensity law")
    for atom in atoms:
        knots = atom["knots"]
        if not (knots == atoms[0]["knots"] and knots[0] == 0 and knots[-1] == p["T"] and
                all(a < b for a, b in zip(knots, knots[1:])) and len(atom["rates"]) == len(knots) and
                atom["weight"] > 0 and all(len(row) == classes and all(math.isfinite(v) and v > 0 for v in row)
                                            for row in atom["rates"])):
            raise ValueError("Invalid joint piecewise-affine intensity law")
    for i in range(classes):
        for j, (cl, pl) in enumerate(zip(p["activity_class"], p["activity_pool"])):
            if not (p["derived"]["B"][i][j] == int(i + 1 == cl) and
                    p["derived"]["R"][i][j] == (p["mu"][j] if i + 1 == cl else 0)):
                raise ValueError("B or R differs from registered activities")
        if p["derived"]["Gamma"][i] != [p["gamma"][i] if h == i else 0 for h in range(classes)]:
            raise ValueError("Patience matrix disagrees with rates")
    for i in range(pools):
        if p["derived"]["A"][i] != [int(i + 1 == pl) for pl in p["activity_pool"]]:
            raise ValueError("Pool incidence mismatch")


def make_instance(base, case_id, seed, target=None):
    tier = case_id.split("_")[0]
    count, stage_target = TIERS[tier]
    if case_id not in {f"{tier}_{i:02d}" for i in range(1, count + 1)} or target not in (None, stage_target):
        raise ValueError("Case id or target does not match tier")
    if base["instance_id"] != case_id:
        raise ValueError("Registered anchor id mismatch")
    p = deepcopy(base["parameters"])
    validate_parameters(p)
    rng = random.Random(seed)
    network = rng.randint(84, 113)
    class_load = [rng.randint(86, 120) for _ in range(p["m"])]
    atom_list = p["arrival_law"]["atoms"]
    shape = [[rng.randint(85, 116) for _ in range(p["m"])] for _ in atom_list[0]["knots"]]
    # The same positive multiplier applies to every atom at each knot and class.
    # This keeps shared prefixes and the joint support; linear interpolation keeps paths continuous.
    for atom in atom_list:
        atom["rates"] = [[round(value * network * class_load[i] * shape[t][i] / 1_000_000, 8)
                          for i, value in enumerate(row)] for t, row in enumerate(atom["rates"])]
    validate_parameters(p)
    return {"id": case_id, "case_id": case_id, "seed": seed, "tier": tier, "parameters": p,
            "model_scope": "original equations (1)-(8), known joint intensity law, continuous time, empty at time zero",
            "event_law": "Conditional on one sampled joint continuous piecewise-affine intensity path, use independent unit Poisson clocks for arrivals, service completions and abandonments of each class, with the source time changes; atoms have probability weight/sum(weights).",
            "construction": {"input_parameters_sha256": json_hash(base["parameters"]), "network_pct": network,
                             "class_pct": class_load, "knot_and_class_pct": shape,
                             "description": "Synthetic variation of joint call intensity. The activity graph, clock laws, cost and hazard units, horizon, original joint atom weights and information structure are inherited."},
            "scale_certificate": scale_certificate(p, stage_target)}


def generate_all(native_root, output_dir, seed=20261202):
    native_root, output_dir = Path(native_root), Path(output_dir)
    paper = native_root / "runs/IV-04/downstream/74"
    package = paper / "artifacts/hybrid_generated"
    registered = json.loads((package / "generated_manifest.json").read_bytes())
    manifest = {"paper": "IV-04", "generator_sha256": file_hash(Path(__file__)), "batch_seed": seed,
                "source_model_sha256": file_hash(paper / "02_mathematical_model.tex"), "instances": []}
    ids = [f"{tier}_{i:02d}" for tier, (count, _) in TIERS.items() for i in range(1, count + 1)]
    rows = {row["id"]: row for row in registered["instances"]}
    if set(rows) != set(ids) or len(registered["instances"]) != len(ids):
        raise ValueError("Registered instance list mismatch")
    for case_id in ids:
        source = package / rows[case_id]["instance_file"]
        seed_bytes = hashlib.sha256(f"IV-04/source-events/{seed}/{case_id}".encode("ascii")).digest()
        case_seed = int.from_bytes(seed_bytes[:4], "big")
        inst = make_instance(json.loads(source.read_bytes()), case_id, case_seed)
        output = output_dir / "cases" / case_id / "instance.json"
        write_json(output, inst)
        manifest["instances"].append({"id": case_id, "seed": case_seed, "anchor_sha256": file_hash(source),
                                      "parameter_sha256": json_hash(inst["parameters"]), "file": output.relative_to(output_dir).as_posix(),
                                      "sha256": file_hash(output)})
    if len({entry["parameter_sha256"] for entry in manifest["instances"]}) != len(ids):
        raise ValueError("Two cases have identical business parameters")
    write_json(output_dir / "instances_manifest.json", manifest)
    return manifest


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--native-root", required=True, type=Path)
    cli.add_argument("--out", required=True, type=Path)
    cli.add_argument("--seed", default=20261202, type=int)
    args = cli.parse_args()
    batch = generate_all(args.native_root, args.out, args.seed)
    print(f"Generated {len(batch['instances'])} distinct continuous-time instances")
