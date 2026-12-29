"""Prepare the symbolic statement, instance files and solution template for an LLM."""
import argparse
import filecmp
import hashlib
import json
from pathlib import Path
import shutil
import tempfile


ROOT = Path(__file__).resolve().parent
TEMPLATE = "solution_template.json"


# Also available in the stand-alone download, where tools/README*.md is absent.
# The seeded P0543 cases use a sign witness, unlike the large array instance.
def rank_one_materials(tier, case, lang):
    template = b'''{
  "sense": "min",
  "claim": "original_optimal",
  "value": null,
  "lower_bound": null,
  "upper_bound": null,
  "witness": {"negative_group_signs_hex": ""}
}
'''
    code = '''```python
import json, sys
from pathlib import Path
import numpy as np

x = json.loads(Path(sys.argv[1]).read_bytes())
g, w, offset = x["groups"], x["block"], x["offset"]
r = np.random.Generator(np.random.PCG64(x["seed"]))
m = r.integers(1, 5 + offset % 5, (g, w), dtype=np.int64)
e = 2 * r.integers(0, 2, (g, w - 1), dtype=np.int64) - 1
c = r.integers(1, 50 + offset, g, dtype=np.int64)
c *= 2 * r.integers(0, 2, g, dtype=np.int64) - 1
d = r.integers(-4, 6, (g, w), dtype=np.int64)
```'''
    if lang == "zh":
        size = "小" if tier == "small" else "中"
        notes = rf"""## P0543 {size}规模实例 {case} 的数据与输出约定

请使用同目录下的 solution_template.json 作为输出格式模板。

求解程序将三个 `null` 替换为求得的最优值，将空字符串替换为下文说明的十六进制编码。

按下列顺序读取实例并还原数据。

{code}

矩阵的行列索引按组排列，每组有 `w` 个位置。对角元为 `m**2`，组内相邻位置的矩阵元素为 `e * m[:, :-1] * m[:, 1:]`。目标是最小化对角元与 `d` 的加权和，加上各组末位与下一组首位之间的矩阵元素与 `c` 的加权和。最后一组接回第一组。

对秩一分解 $X=vv^\top$，按组取 $v$ 的每组首项，负数记 1，否则记 0。用 `np.packbits(bits, bitorder="big").tobytes().hex()` 编码后写入 `witness.negative_group_signs_hex`。
"""
    else:
        notes = rf"""## Data and output format for P0543 {tier} {case}

In `solution_template.json`, replace all three `null` entries with the computed optimum and the empty string with the hexadecimal encoding described below.

Reconstruct the data in this order.

{code}

The matrix indices are grouped into blocks of `w` positions. Its diagonal entries are `m**2`. The entries between adjacent positions within each block are `e * m[:, :-1] * m[:, 1:]`. Minimize the sum of the diagonal entries weighted by `d` plus the entries linking the last position of each block to the first of the next, weighted by `c`. The last block wraps to the first.

For a rank-one factorization $X=vv^\top$, encode the first component of $v$ in each block as 1 if negative and 0 otherwise, in block order. Store `np.packbits(bits, bitorder="big").tobytes().hex()` in `witness.negative_group_signs_hex`.
"""
    return template, notes.encode("utf-8")


def files_under(folder):
    """Include nested data files and fail on unreadable directories."""
    for path in sorted(folder.iterdir()):
        if path.is_symlink():
            raise ValueError(f"Unexpected symbolic link: {path}")
        if path.is_dir():
            yield from files_under(path)
        elif path.is_file():
            yield path
        else:
            raise ValueError(f"Not a regular file: {path}")


def collect(problem, tier, case, lang):
    index = json.loads((ROOT / "tools/generators/problem_index.json").read_bytes())
    if problem not in index:
        raise ValueError(f"Unknown problem {problem}. See tools/generators/problem_index.json")
    folder = (ROOT / index[problem]).resolve()
    folder.relative_to(ROOT)
    cases = folder / "data_instances" / tier
    available = sorted(p.name for p in cases.iterdir() if p.is_dir()) if cases.is_dir() else []
    if case not in available:
        hint = ", ".join(available) or "none, download this tier first"
        raise ValueError(f"No {problem} {tier} {case}. Available cases: {hint}")
    source = cases / case
    source.resolve().relative_to(folder)
    name = "problem_statement_symbolic_CN.md" if lang == "zh" else "problem_statement_symbolic.md"
    statement = (folder / "problem_description/with_symbols" / name).read_bytes()
    if not statement.strip():
        raise ValueError(f"Empty statement: {name}")
    data = {p.relative_to(source): p for p in files_under(source)}
    if Path("instance.json") not in data:
        raise ValueError(f"Missing {source / 'instance.json'}")
    if (source / "instance.json").stat().st_size == 0:
        raise ValueError(f"Empty instance: {source / 'instance.json'}")
    if Path("problem.md") in data:
        raise ValueError(f"Instance already contains the reserved name problem.md: {source}")

    if problem == "P0001" and tier == "medium" and case == "I001":
        data[Path("clinic_inputs.py")] = folder / "solver_code/clinic_inputs.py"

    specific = [source / TEMPLATE, folder / "solutions" / tier / case / TEMPLATE]
    custom = next((p for p in specific if p.is_file()), None)
    if custom:
        template = custom.read_bytes()
    elif problem == "P0543" and (tier, case) in {("small", "I001"), ("medium", "I004")}:
        template, notes = rank_one_materials(tier, case, lang)
        statement = statement.rstrip() + b"\n\n" + notes
    else:
        template = (folder / TEMPLATE).read_bytes()
        # A shared schema can contain the digest of a different example case.
        # Bind only the exported copy to the exact input bytes being staged.
        schema = json.loads(template)
        if isinstance(schema, dict) and "instance_sha256" in schema:
            digest = hashlib.sha256((source / "instance.json").read_bytes()).hexdigest()
            if schema["instance_sha256"] != digest:
                schema["instance_sha256"] = digest
                template = (json.dumps(schema, ensure_ascii=False, indent=2) + "\n").encode()
    if not isinstance(json.loads(template), dict):
        raise ValueError(f"Expected a JSON object in {TEMPLATE}")
    return {Path("problem.md"): statement, **data, Path(TEMPLATE): template}


def matches(target, files):
    if target.is_symlink() or not target.is_dir():
        return False
    if {p.relative_to(target) for p in files_under(target)} != files.keys():
        return False
    return all((target / name).read_bytes() == src if isinstance(src, bytes)
               else filecmp.cmp(src, target / name, shallow=False)
               for name, src in files.items())


def prepare(problem, tier, case, lang="en", out=None):
    files = collect(problem, tier, case, lang)
    targets = [out] if out is not None else [
        ROOT / "inputs", ROOT / f"inputs-{problem}-{tier}-{case}-{lang}"
    ]
    for target in targets:
        if (ROOT / "optimization_problem_sets") in target.resolve().parents:
            raise ValueError("Choose an --out directory outside optimization_problem_sets")
        if target.is_symlink():
            continue
        if not target.exists() or (target.is_dir() and not any(target.iterdir())):
            break
        if matches(target, files):
            return target, list(files)
    else:
        raise ValueError(f"{target} contains other files. Choose a new --out directory")
    target.parent.mkdir(parents=True, exist_ok=True)
    # Stage next to the destination so an interrupted copy cannot leave a partial bundle.
    with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
        staging = Path(tmp) / "inputs"
        for name, src in files.items():
            dest = staging / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            if isinstance(src, bytes):
                dest.write_bytes(src)
            else:
                shutil.copyfile(src, dest)
        if target.exists():
            target.rmdir()  # Only an empty directory can be replaced.
        staging.rename(target)
    return target, list(files)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", help="Problem ID, e.g. P0543")
    parser.add_argument("tier", choices=("small", "medium", "large", "real"))
    parser.add_argument("case", help="Instance directory name, e.g. I001")
    parser.add_argument("--lang", choices=("en", "zh"), default="en", help="Statement language (default: en)")
    parser.add_argument("--out", type=Path, help="Output directory (default: inputs beside prepare.py)")
    args = parser.parse_args()
    try:
        target, names = prepare(args.problem, args.tier, args.case, args.lang, args.out)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    for name in names:
        print((target / name).as_posix())


if __name__ == "__main__":
    main()
