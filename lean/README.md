# Lean model checker

Run from a Git clone with history. Use Linux, Git, Python 3.12, Lean 4.8.0
and mathlib4 v4.8.0 with compiled dependencies. With `elan` installed,
the following prepares an isolated directory and checks a public example.

```sh
git clone --filter=blob:none --sparse https://github.com/ORTOPIA/ORtopia-bench.git
cd ORtopia-bench
git sparse-checkout set lean
python3 lean/prepare.py ../checker
cd ../checker
git clone --depth 1 --branch v4.8.0 https://github.com/leanprover-community/mathlib4.git mathlib
(cd mathlib && lake exe cache get)
export RCO_MATHLIB_ROOT="$PWD/mathlib"
export LEAN_BIN="$(cd lean && elan which lean)"
python3 lean/evaluate.py P0450 lean/whole/examples/P0450.json --out receipt.json
```

`prepare.py` exports the committed checker and the [reviewed references](https://github.com/ORTOPIA/ORtopia-bench/tree/cbaa294fda349fb3542107937ab6395228ea0a23)
to a new directory. These include the revised P0001 and P0210. The proof
scope for 34 later edits to the benchmark remains the cited revision.
Use the exported statements and schemas for these checks.

```sh
python3 lean/evaluate.py --list
python3 lean/evaluate.py P0450 --input --out problem.json
python3 lean/evaluate.py P0450 --schema --out schema.json
python3 lean/evaluate.py P0036 --interface r20 --example --out example.json
python3 lean/evaluate.py P0036 example.json --interface r20 --replay-proofs --out receipt.json
python3 lean/evaluate.py --batch submissions --jobs 2 --replay-proofs --receipts receipts --out summary.json
```

Submit UTF-8 JSON, one `Pxxxx.json` per problem in batch mode. Use the same
interface for export and evaluation. For transcription checks add `--original`
with the original JSON file or directory. Reviewed proofs require matching
inputs. Inspect `unified_check.graph` for the public model, `statement` for
the problem statement, and `graph_under_interpretation` together with
`review_scope` for a particular interpretation. Unknown or ungraded results
do not establish a discrepancy.

Optional P0485/P0486 replays use `ORTOPIA_BROWNIAN_HOME` containing
`lean-4.36.0-rc2-linux/bin/lean` and a built `mathlib/` at
[6135ffb](https://github.com/leanprover-community/mathlib4/tree/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b).
P0485 also needs [brownian-motion](https://github.com/RemyDegenne/brownian-motion/tree/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f)
in `bm/` with `BrownianMotion.Gaussian.BrownianMotion` built. The checker
verifies the dependency hashes.
