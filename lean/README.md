# Whole-model evaluation with Lean

**English** · [简体中文](README.zh-CN.md) · [Registered problems](whole/readiness.json) · [Example AST](whole/examples/P0450.json)

Use the [Lean download](https://github.com/ORTOPIA/ORtopia-bench/releases/download/lean-206-v1/ORtopia-Lean.zip) or the current repository. Run all commands from the directory containing `lean/`, `tools/` and `optimization_problem_sets/`. The separate dataset downloads predate this evaluator. No API key or external grading service is needed.

## Check the installation

Use Python 3.10 or later. The evaluator uses the Python standard library. The first two commands work without Lean.

```bash
python3 lean/evaluate.py --list
python3 lean/evaluate.py P0450 lean/whole/examples/P0450.json --validate-only
```

Expect 206 IDs and then `"stage": "valid-syntax"`. This checks the format. For proof checking, use Lean **4.8.0** and compiled **mathlib v4.8.0**. The following Bash commands assume [elan](https://github.com/leanprover/elan) and Git are installed. On Windows use WSL with the repository inside its Linux filesystem.

```bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.8.0
elan toolchain install "$ELAN_TOOLCHAIN"
export LEAN_BIN="$(elan which lean)"
"$LEAN_BIN" --version
git clone --branch v4.8.0 --depth 1 https://github.com/leanprover-community/mathlib4.git mathlib4
(cd mathlib4 && lake exe cache get)
export RCO_MATHLIB_ROOT="$PWD/mathlib4"
```

If you have a built copy, set `RCO_MATHLIB_ROOT` to the directory containing its `lean-toolchain` and `.lake/build/lib`. Set `LEAN_BIN` to the absolute path of Lean 4.8.0. Repeat the exports in each new shell.

```bash
python3 lean/evaluate.py P0450 lean/whole/examples/P0450.json --out verdict.json
python3 -c 'import json; print(json.load(open("verdict.json", encoding="utf-8"))["whole"])'
python3 lean/test_evaluate.py -v
```

Expect `equivalent`. With Lean configured the tests also check that reversing the optimization direction produces `different`. The test suite exports both languages and checks the public interface on all 206 IDs.

## Evaluate a new model

1. Choose an ID from `--list`. Export its plain statement and the public field names and types. Use `--lang zh` for Chinese.
2. Give the LLM the `statement` field for modeling. For serialization, supply `coordinates` and the AST syntax below. Keep reference models, proofs, checkers and solved examples out of the prompt. Record the language and which fields you supplied.
3. Save the LLM's answer as one UTF-8 JSON object up to 128,000 bytes. Use the same problem ID for grading.

```bash
python3 lean/evaluate.py P0450 --input --lang en --out input.json
# Save the generated AST in model.json.
python3 lean/evaluate.py P0450 model.json --validate-only
python3 lean/evaluate.py P0450 model.json --out verdict.json
```

### AST fields

| Field | Meaning |
| --- | --- |
| `version` | `"whole-model-1"` |
| `sense` | `"min"`, `"max"` or a parameter-dependent direction |
| `accepts` | Logical condition defining valid inputs |
| `feasible` | Constraints on a plan for a given input |
| `value` | Objective expression with the public value type |
| `bindings` | Optional mapping of local names to public fields |
| `raw_type`, `observe` | Optional internal plan type and projection onto the public decision when using auxiliary variables |

Use prefix arrays. For example, `["le", 0, ["field", ["input"], "traffic"]]` requires nonnegative traffic when the local name is bound to that input field. Use `["parameter"]`, `["input"]` and `["raw"]` for the three roots. The operator list, binders and type syntax are in the [AST reference (Chinese)](whole/WHOLE_AST.md) and [parser](whole/general_terms.py). An alternative `formulas` array can group input predicates, constraints and one objective. Submit only the JSON object, without Markdown fences.

## Batch evaluation and results

Place one submission per ID in a directory, named `P0007.json`, `P0450.json`, etc. Write results outside the submission directory.

```bash
python3 lean/evaluate.py --batch submissions --out results.json
```

The report covers the submitted files matching `Pxxxx.json`. It gives counts by `whole` and `stage`, the IDs with evaluator errors, and every receipt. Unregistered IDs stop the batch before grading. Missing files are excluded from the counts. For a fixed benchmark set, report missing submissions separately.

| `whole` | Interpretation |
| --- | --- |
| `equivalent` | A proof establishes equal direction, valid inputs and achievable pairs of public decisions and objective values in both directions. |
| `different` | A proof refutes equivalence. |
| `unknown` | The search was inconclusive. |
| `convention-dependent` | Inspect `variants` for P0462 under both conventions. |
| `not-graded` | Read `stage` and `reason`. This includes format checks, unresolved fields and missing dependencies. |

Count a model as verified only when `whole` is `equivalent`. Report inconclusive cases separately from refutations. Inspect `stage` for the evidence route. Exit code 0 means the command completed. Exit code 2 signals an invocation or evaluator problem. Resolve missing dependencies, missing references and timeouts before scoring. `RCO_LEAN_TIMEOUT_SECONDS` limits each Lean subprocess in the main proof path. The default is unlimited. For faster repeats, set `RCO_WHOLE_CORE_CACHE` to a private directory used only by the evaluator.

## Other interfaces and coverage

| Scope | Interface |
| --- | --- |
| 206 registered whole models | `lean/evaluate.py`, or start the [local HTTP API](evaluation/meaning_pilot/README.md) with `python3 lean/evaluation/meaning_pilot/serve.py --port 8765` |
| 226 reference rows, including P0500–P0519 | `python3 lean/check.py --list` shows the exact formula being checked. Use `--problem ID --candidate Candidate.lean` for a candidate row. |
| P0500–P0519 | `python3 lean/check.py --problem P0500` replays a registered reformulation. A new Lean model needs `--model-candidate FILE` with its certificate. |
| P0520–P0543 | `python3 tools/external_checkers/formulation/modeling_replay/replay.py P0520 --lean "$LEAN_BIN" --mathlib "$RCO_MATHLIB_ROOT"` replays registered proofs. |

The latter 44 IDs are outside the general JSON grader. The [five historical supplements](../tools/external_checkers/formulation/frozen_supplements/README.en.md) also require matching original submissions. A successful replay does not certify a new model.

For a full installation audit, run `python3 lean/whole/basis.py --all --jobs 2` to compile all registered references and `python3 lean/whole/replay_interfaces.py --jobs 2 --out controls.json` to test all 206 interfaces with wrong-direction controls. These checks can take substantially longer than grading one file.
