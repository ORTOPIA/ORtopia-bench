"""Shared sampling and publication for the restored ORtopia problem families.

The mathematical draws and admissibility checks live in each problem's
generator.py.  No optimizer, reference output or frozen case is loaded here.
"""

from __future__ import annotations
import argparse
import hashlib
import json
import os
import re
import secrets
import sys
import tempfile
from pathlib import Path
import numpy as np

COUNTS = {"small": 3, "medium": 4, "large": 3}
MAX_DRAWS = 64


def _jsonable(v):
    if isinstance(v, (np.generic, np.ndarray)):
        return v.tolist()
    raise TypeError(f"Cannot serialize {type(v).__name__}")


def _digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _validate_arrays(arrays):
    for name, x in arrays.items():
        if not re.fullmatch(r"[A-Za-z0-9_]+", name):
            raise ValueError(f"Invalid array name {name!r}")
        v = np.asarray(x)
        if v.dtype.hasobject or (v.dtype.kind in "fc" and not np.isfinite(v).all()):
            raise ValueError(f"Invalid array {name}")


def generate(model, seed, scale="large", *, size=None):
    """Draw one input. A rejected draw never reaches disk or the caller."""
    if scale not in COUNTS or type(seed) is not int or seed < 0:
        raise ValueError("Choose a named scale and a nonnegative integer seed")
    if size is not None and (model.PROBLEM != "P0095" or type(size) is not int or size < 12):
        raise ValueError("Only P0095 accepts a custom SKU count, at least 12")
    kw = {} if size is None else {"size": size}
    for attempt in range(MAX_DRAWS):
        # Spawned streams cannot collide with the next case's integer seed.
        stream = np.random.SeedSequence(seed, spawn_key=(attempt,) if attempt else ())
        rng = np.random.Generator(np.random.PCG64(stream))
        try:
            desc, arrays = model._draw(rng, scale == "small", medium=scale == "medium", **kw)
            checks = model.structure(desc, arrays)
            if not isinstance(checks, dict) or not checks:
                raise RuntimeError(f"{model.PROBLEM} has no structural checks")
            failed = [k for k, v in checks.items() if not bool(v)]
            if not failed:
                _validate_arrays(arrays)
                break
            del desc, arrays
        except ValueError as error:
            # Model-side domain checks (e.g. an unreachable station) can also
            # reject a draw. Do not swallow programming, I/O, or memory errors.
            failed = [str(error)]
    else:
        raise ValueError(f"{model.PROBLEM} {scale} seed={seed} failed {MAX_DRAWS} draws: {failed}")
    desc.update(
        problem=model.PROBLEM,
        case=scale,
        scale=scale,
        seed=seed,
        sampling={
            "version": 1,
            "stream": "PCG64",
            "attempt": attempt + 1,
            "checks": sorted(checks),
            "substantive_extension": model.EXTENSION,
        },
    )
    desc.pop("frozen_parent_sha256", None)
    desc.pop("array_sha256", None)
    desc.pop("data_file", None)
    if model.EXTENSION:
        desc["model_scope"] = "实质扩展"
    else:
        desc.setdefault("model_scope", model.SCOPE)
    if model.DIFFERENCE:
        desc.setdefault("paper_difference", model.DIFFERENCE)
    return desc, arrays


def _publish_one(folder, model, seed, scale, size, private, secret, filename="instance.json"):
    # Both native generators and the structured sampler expose generate(seed, scale).
    kwargs = {} if size is None else {"size": size}
    d, a = model.generate(seed, scale, **kwargs)
    if not isinstance(d, dict) or not d or not isinstance(a, dict):
        raise ValueError("Expected an instance description and a dictionary of arrays")
    folder.mkdir(parents=True, exist_ok=True)
    if a or (hasattr(model, "structure") and scale != "fixed"):
        _validate_arrays(a)
        archive = folder / "data.npz"
        np.savez(archive, **dict(sorted(a.items())))
        d.update(data_file=archive.name, array_sha256=_digest(archive))
    if private is not None:
        private.mkdir(parents=True, exist_ok=True, mode=0o700)
        key = np.random.SeedSequence([secret, seed])
        data = model.generate_oracle(np.random.Generator(np.random.PCG64(key)), d, a)
        _validate_arrays(data)
        target = private / "design-oracle.npz"
        np.savez(target, **data)
        d["oracle_sha256"] = _digest(target)
    payload = json.dumps(
        d, default=_jsonable, ensure_ascii=False, sort_keys=True, indent=2, allow_nan=False
    )
    (folder / filename).write_bytes((payload + "\n").encode("utf-8"))


def _case(label, numbered):
    tag = label.lower()
    if tag in COUNTS:
        return tag, 1
    m = re.fullmatch(r"(small|medium|large)_(\d+)", tag)
    if m and 1 <= int(m[2]) <= COUNTS[m[1]]:
        return m[1], int(m[2])
    if re.fullmatch(r"i\d{3}", tag):
        num = int(tag[1:])
        if numbered and 1 <= num <= 10:
            if num <= 3:
                return "small", num
            if num <= 7:
                return "medium", num - 3
            return "large", num - 7
        if 1 <= num <= 3:
            return "large", num
    raise ValueError(f"Unknown case {label!r}")


def _available(target):
    if target.is_symlink() or (target.exists() and (not target.is_dir() or any(target.iterdir()))):
        raise FileExistsError(f"Refusing to replace an existing output: {target}")


def _publish_tree(src, dst):
    # The destination is reserved exclusively; never replace an existing file.
    _available(dst)
    if not dst.exists():
        src.rename(dst)
    else:
        for f in sorted(src.rglob("*")):
            rel = f.relative_to(src)
            if f.is_dir():
                (dst / rel).mkdir()
            else:
                os.link(f, dst / rel)


def main(model):
    args = sys.argv[1:]
    folder = Path(model.__file__).resolve().parent
    if "--instance" in args or any(v.startswith("--instance=") for v in args):
        # Preserve the former solve/check protocol for historical inputs only.
        archive = folder / "_archived_protocol.py"
        if not archive.exists() or not ("--solve" in args or "--check" in args):
            raise ValueError("Use the historical solver or checker with its archived input")
        import subprocess

        raise SystemExit(subprocess.call([sys.executable, "-B", str(archive), *args]))
    parser = argparse.ArgumentParser(
        description=f"{model.PROBLEM} • generate synthetic instances without solving",
        allow_abbrev=False,
    )
    selection = parser.add_mutually_exclusive_group()
    scales = [*COUNTS, "all"]
    if hasattr(model, "generate_fixed"):
        scales.append("fixed")
    selection.add_argument("--scale", "--tier", "--level", choices=scales)
    selection.add_argument("--case", help="E.g. large_01. Uses the selected position in a suite.")
    selection.add_argument("--suite", action="store_true", help="3 small, 4 medium and 3 large inputs")
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument(
        "--out",
        "--output-dir",
        "--output",
        type=Path,
        help="New or empty directory. --output may also name a new JSON in an empty directory.",
    )
    parser.add_argument("--generate-only", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--time-limit", type=float, help=argparse.SUPPRESS)
    if model.PROBLEM == "P0095":
        parser.add_argument("--size", type=int, help="Custom number of SKUs in a single draw (>=12)")
    if hasattr(model, "generate_oracle"):
        parser.add_argument(
            "--oracle-dir", type=Path, help="Private evaluation directory outside the public tree"
        )
        parser.add_argument(
            "--oracle-seed-file",
            type=Path,
            help="Private file containing at least 16 random bytes for exact replay",
        )
    # Old per-model scenario selectors are accepted only as declared by that
    # model. Never fall back to the previous simplified construction.
    for opt, default in model.RETIRED_OPTIONS.items():
        if default is None:
            parser.add_argument(opt, action="store_true", help=argparse.SUPPRESS)
        else:
            parser.add_argument(opt, help=argparse.SUPPRESS)
    cfg = parser.parse_args(args)
    former = [
        k for k in model.RETIRED_OPTIONS if getattr(cfg, k[2:].replace("-", "_")) not in (False, None)
    ]
    if former:
        print(
            "Using restored scale presets in place of archived parameters: " + ", ".join(former),
            file=sys.stderr,
        )
    if cfg.seed < 0:
        parser.error("seed must be nonnegative")
    # Only retail has a live SKU count. Other --size values are legacy
    # strings accepted for compatibility and ignored after the warning.
    size = cfg.size if model.PROBLEM == "P0095" else None
    suite = cfg.suite or cfg.scale == "all"
    if size is not None and (size < 12 or suite):
        parser.error("use --size >= 12 for a single instance")
    numbered = model.PROBLEM >= "P0527"

    def offset(level):
        return {"small": 0, "medium": 3, "large": 7}[level] if numbered else 0

    if suite:
        jobs = [(s, j) for s, n in COUNTS.items() for j in range(1, n + 1)]
    elif cfg.case:
        jobs = [_case(cfg.case, numbered)]
    else:
        jobs = [(cfg.scale or "large", 1)]
    tag = "suite" if suite else f"{jobs[0][0]}-{jobs[0][1]}"
    dest = cfg.out or folder / "data_instances" / "generated" / f"{tag}-{cfg.seed}"
    filename = "instance.json"
    if dest.suffix.lower() == ".json":
        if suite:
            parser.error("suite output must be a directory")
        filename = dest.name
        dest = dest.parent
    if dest.is_symlink():
        parser.error("output path is a symlink")
    dest = dest.resolve()
    # Never add files within a published data tree, even in a new subfolder.
    for parent in (dest, *dest.parents):
        if parent.name == "data_instances":
            rel = dest.relative_to(parent)
            if not rel.parts or rel.parts[0] != "generated":
                parser.error("published data_instances paths are read-only")
    _available(dest)
    secret = private = None
    if hasattr(model, "generate_oracle"):
        private = (cfg.oracle_dir or dest.with_name(dest.name + "-private")).resolve()
        if private == dest or private in dest.parents or dest in private.parents:
            parser.error("oracle directory must be separate from the public output")
        if any(p.name == "data_instances" for p in (private, *private.parents)):
            if cfg.oracle_dir:
                parser.error("keep the oracle outside data_instances")
            private = Path.home() / ".ortopia" / "private_oracles" / model.PROBLEM / dest.name
        _available(private)
        key = cfg.oracle_seed_file.read_bytes() if cfg.oracle_seed_file else secrets.token_bytes(32)
        if len(key) < 16:
            parser.error("oracle seed file must contain at least 16 bytes")
        secret = int.from_bytes(hashlib.sha256(key).digest(), "big")
    dest.parent.mkdir(parents=True, exist_ok=True)
    from contextlib import ExitStack

    with ExitStack() as stack:

        def stage(directory):
            directory.parent.mkdir(parents=True, exist_ok=True)
            return (
                Path(
                    stack.enter_context(
                        tempfile.TemporaryDirectory(prefix=".sampling-", dir=directory.parent)
                    )
                )
                / "new"
            )

        public_stage = stage(dest)
        hidden_stage = stage(private) if private else None
        for s, j in jobs:
            # The first large case uses exactly the same seed as the single invocation.
            seed = (
                cfg.seed + j - 1 + {"large": 0, "small": 3, "medium": 6}[s]
                if (suite or cfg.case)
                else cfg.seed
            )
            relative = Path(s) / f"I{j+offset(s):03d}" if suite else Path()
            _publish_one(
                public_stage / relative,
                model,
                seed,
                s,
                size,
                hidden_stage / relative if private else None,
                secret,
                filename,
            )
        if private:
            _publish_tree(hidden_stage, private)
        _publish_tree(public_stage, dest)
    print(
        json.dumps(
            dict(
                problem=model.PROBLEM,
                generated=len(jobs),
                directory=str(dest),
                private_directory=str(private) if private else None,
            )
        )
    )
