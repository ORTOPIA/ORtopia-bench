# Check mathematical models with Lean

**English** · [简体中文](README.zh-CN.md) · [AST format](whole/WHOLE_AST.md) · [Problem-specific scope](whole/readiness.json)

Use [evaluate.py](evaluate.py) to check whether an LLM-generated model is equivalent to the reference for a problem. Lean compares the optimization direction, valid inputs and the attainable pairs of public decisions and objective values for every valid input. Check `reference_scope` in the [problem registry](whole/readiness.json) for applicable assumptions.

## Set up the environment

[Download the Lean evaluator](https://github.com/ORTOPIA/ORtopia-bench/releases/download/lean-250-v3/ORtopia-Lean.zip) or use the current repository. Run all commands from the directory containing `lean/`, `tools/` and `optimization_problem_sets/`. Use Python 3.10 or later, Lean 4.8.0 and compiled mathlib v4.8.0. On Windows, use WSL and keep the files in the Linux filesystem.

If Lean and mathlib are already installed, set `LEAN_BIN` to the absolute path of the Lean executable and `RCO_MATHLIB_ROOT` to the mathlib directory containing `lean-toolchain` and `.lake/build/lib`. Otherwise, install [elan](https://github.com/leanprover/elan) and Git, then run these Bash commands.

```bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.8.0
elan toolchain install "$ELAN_TOOLCHAIN"
export LEAN_BIN="$(elan which lean)"
"$LEAN_BIN" --version
git clone --branch v4.8.0 --depth 1 https://github.com/leanprover-community/mathlib4.git mathlib4
(cd mathlib4 && lake exe cache get)
export RCO_MATHLIB_ROOT="$PWD/mathlib4"
```

Set the environment variables again in each new terminal.

## Check one model

**1. Choose a problem.** List the available IDs. Use the same ID for export and grading.

```bash
python3 lean/evaluate.py --list
```

**2. Export the input.** Replace `P0543` with your ID. Use `--lang zh` for Chinese.

```bash
python3 lean/evaluate.py P0543 --input --lang en --out input.json
```

**3. Formulate, then encode.** Give the LLM only the `statement` from `input.json`. Ask it to choose its own symbols and explain their business meanings in Chinese. Save that formulation before exporting the field dictionary. Keep the mathematics unchanged during encoding.

```bash
python3 lean/evaluate.py P0543 --schema --out schema.json
```

Save the [annotated AST](whole/WHOLE_AST.md) in `model.json` as one UTF-8 JSON object of at most 128,000 bytes. Use Chinese descriptions even for an English statement.

| Required field | What to supply |
| --- | --- |
| `version`, `sense` | `"whole-model-1"` and the optimization direction |
| `roots` | Describe the decision in `raw` and any inputs or tuple components used directly |
| `axes` | Describe each bound index and local variable. Use `{}` if none |
| `bindings` | Map each local field name to an object with a Chinese `meaning` from `fields` in `schema.json`. Use `{}` if none |
| `formulas` | Give the `kind`, Chinese `meaning` and `expr` of each input condition, constraint and objective |

**4. Run Lean.**

```bash
python3 lean/evaluate.py P0543 model.json --out verdict.json
```

Add `--validate-only` to check the format and field mappings first. For `invalid-submission`, follow `reason`. For `mapping-unresolved`, use `submission_feedback` to locate the field and clarify its Chinese label using the dictionary. Omit the flag to translate the AST into Lean and check equivalence.

## Check a batch

Export all 250 inputs into a new directory.

```bash
python3 lean/evaluate.py --export-all inputs --lang en
```

After independent formulation, export the field dictionaries separately.

```bash
python3 lean/evaluate.py --export-schemas schemas
```

Match the dictionaries to the models by problem ID. Generate one annotated AST per input and save it under the same filename in `submissions/`. IDs are nonconsecutive. Keep the inputs and model files in separate directories.

```bash
python3 lean/evaluate.py --batch submissions --require-all --jobs 4 --out results.json
```

Omit `--require-all` for a partial batch. Use `--jobs` to set the number of concurrent checks. The default is 1.

## Read the result

For a single model, read `whole` in `verdict.json`. For a batch, read each entry in `results.json` under `results`.

| `whole` | Meaning |
| --- | --- |
| `equivalent` | Lean proved equivalence. Count this model as verified. |
| `different` | Lean proved the models differ. |
| `unknown` | The proof search was inconclusive. |
| `convention-dependent` | Read `variants` for the result under each convention. |
| `not-graded` | Check `stage` and `reason` for the cause. |

Use `whole_counts` and `stage_counts` for totals. Check `missing` for absent submissions and `evaluator_errors` for problems requiring a rerun after resolving an evaluation error.
