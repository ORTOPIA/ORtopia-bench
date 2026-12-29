"""Locate the public inputs and compare them with the frozen release."""
from contextlib import contextmanager
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CODE = ROOT / "solver_code"
ENGINE = CODE / "engine"
SOURCE = CODE / "source_model"
EVIDENCE = CODE / "evidence"
DATA = ROOT / "data_instances"


def read(path):
    return json.loads(path.read_bytes())


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def check(ok, message):
    if not ok:
        raise ValueError(message)


def environment():
    sys.path[:0] = [str(ENGINE), str(SOURCE)]
    os.environ["IV04_SOURCE_DIR"] = str(SOURCE)


def check_release():
    delivery = read(EVIDENCE / "explicit_delivery.json")
    manifest = read(DATA / "instances_manifest.json")
    official = read(EVIDENCE / "instances_manifest.json")
    check(sha(ROOT / "mathematical_model.tex") == manifest["model_sha256"],
          "Public model fingerprint differs")
    check(delivery["source_model_sha256"] == manifest["source_model_sha256"] ==
          official["source_model_sha256"], "Source model fingerprint differs")
    for filename, expected in delivery["files"].items():
        if filename.endswith(".py"):
            path = ENGINE / filename
        else:
            path = EVIDENCE / ("archived_readme.txt" if filename == "README.md" else filename)
        check(sha(path) == expected, f"Release file differs: {filename}")
    check(official == read(SOURCE / "instances_manifest.json") and
          sha(SOURCE / "generator.py") == official["generator_sha256"], "Source generator mismatch")
    check(delivery["status"] == "verified" and len(manifest["cases"]) == 10, "Invalid release")
    registered = {r["id"]: r for r in official["instances"]}
    check(len(registered)==len(delivery["cases"])==10, "Invalid source case count")
    for position, (row, certified) in enumerate(zip(manifest["cases"], delivery["cases"]), 1):
        alias = f"I{position:03d}"
        tier = row["source_id"].split("_")[0]
        entry = registered[row["source_id"]]
        check(alias == row["id"] and row["source_id"] == certified["case_id"] and
              row["folder"] == f"data_instances/{tier}/{alias}" and row["anchor_file"] ==
              f"instance_generator/anchors/{alias}.json", "Public case index mismatch")
        check(row["anchor_sha256"] == entry["anchor_sha256"] == sha(ROOT / row["anchor_file"])
              and row["seed"] == entry["seed"] and
              row["variables"] == certified["variables"] and row["constraints"] == certified["constraints"],
              f"Public case metadata mismatch: {alias}")
    return manifest, official, delivery


def select(parser, args):
    manifest, official, release = check_release()
    if not (args.all or args.case):
        parser.error("choose --case I001 or --all")
    rows = [r for r in manifest["cases"] if args.all or r["id"] == args.case]
    if not rows:
        parser.error(f"unknown case {args.case}")
    return [(r, next(e for e in official["instances"] if e["id"]==r["source_id"]),
             next(c for c in release["cases"] if c["case_id"]==r["source_id"])) for r in rows]


def add_selection(parser):
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--case", metavar="I001", help="one of the ten registered case IDs")
    group.add_argument("--all", action="store_true", help="all ten registered cases")


def folder(base, row):
    return base / Path(row["folder"]).relative_to("data_instances")


def ensure_output(path):
    path = path.resolve()
    protected = (DATA, CODE, ROOT / "instance_generator")
    check(path != ROOT and not any(path == p or path.is_relative_to(p) for p in protected),
          "Choose a separate output directory")
    path.mkdir(parents=True, exist_ok=True)
    return path


def regenerate(row, entry, destination):
    # Load the fingerprinted source implementation under a private name so neither public CLI
    # shadows its generator module. Use the byte encoding of the signed Windows release.
    spec = importlib.util.spec_from_file_location("iv04_registered_generator", SOURCE / "generator.py")
    impl = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(impl)
    seed = int.from_bytes(sha256(f"IV-04/source-events/20261202/{row['source_id']}".encode("ascii")).digest()[:4], "big")
    check(seed == entry["seed"], "Case seed differs")
    instance = impl.make_instance(read(ROOT / row["anchor_file"]), row["source_id"], seed)
    data = (json.dumps(instance, ensure_ascii=False, indent=2, allow_nan=False) + "\n").replace("\n","\r\n").encode("utf8")
    check(sha256(data).hexdigest() == entry["sha256"], "Reconstructed input differs from release")
    destination.parent.mkdir(parents=True, exist_ok=True)
    if destination.is_file():
        check(destination.read_bytes() == data, f"Output already contains a different instance: {destination}")
    else:
        with destination.open("xb") as out:
            out.write(data)


@contextmanager
def native_view(folder, case_id, files):
    # The source verifier expects cases/small_01 etc. from the original directory structure.
    with TemporaryDirectory(prefix="iv04-verify-") as temporary:
        root = Path(temporary)
        target = root / "cases" / case_id
        target.mkdir(parents=True)
        for name in files:
            try:
                os.link(folder / name, target / name)
            except OSError:
                shutil.copyfile(folder / name, target / name)
        yield root


def verify_one(directory, row, entry, certified, archived=True):
    from summarize_explicit import CASE_FILES, PROGRAMS, verify_case
    programs = {k:sha(ENGINE/k) for k in PROGRAMS}
    with native_view(directory,row["source_id"],CASE_FILES) as root:
        result = verify_case(root,SOURCE,entry,programs)
    if archived:
        check(result == certified, f"Archived release receipt mismatch: {row['id']}")
    return result

