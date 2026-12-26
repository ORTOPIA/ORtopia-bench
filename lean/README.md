# Check mathematical models with Lean

**English** · [简体中文](README.zh-CN.md) · [AST format](whole/WHOLE_AST.md) · [Problem-specific scope](whole/readiness.json)

Read [how to interpret a counterexample and check a transcription](R32.md#scope-of-the-proof) before grading a manuscript.

See [proofs and counterexamples](R31.md#proofs-and-counterexamples) for the new proof routes, the scope of each counterexample and the distinction between real and abstract arithmetic.

See the [R20 guide](EXTENDED.md) for extended references, editable examples and mixed 250-problem batches.

Use [evaluate.py](evaluate.py) to check whether a proposed formulation preserves the reference model. The [problem index](whole/PROBLEMS.md) links to each problem’s `WholeBasis.lean`, where `criterion` uses [`PlanGraph.Equivalent`](whole/PlanGraph.lean).

Read `business_status` and batch `business_counts` for reformulation checks. See the [guide](R30.md) for the scope of each certificate. A conditional result requires checking the hypotheses in `effective_check.fixed.condition`. A separation at fixed coordinates leaves open a change of representation.

Under the strict `whole` criterion the optimization directions must agree. For any input satisfying the reference assumptions, take a feasible solution of either model. The other model must have a feasible solution with the same public plan and exactly the same objective value. This includes suboptimal solutions. Auxiliary variables may differ. The check requires neither matching input domains nor a formula-by-formula correspondence. See `reference_scope` in the [problem registry](whole/readiness.json) for problem-specific assumptions.

## Additional proof methods

The default interface covers 250 problems. Use `--capabilities` to inspect the methods available for each problem. The checker compiles the submitted model before attempting a proof. An unsuccessful proof search leaves the question open. A graph difference can still permit an alternative representation. A result of `equivalent-under-interpretation` applies only to the declared interpretation, and `equivalent-real` applies to real arithmetic.

Forty problems have an alternative R20 reference. Select it explicitly for both schema export and evaluation. The checker never switches the reference automatically. Each submission has an independent 3,600-second budget shared across proof methods.

```bash
python3 lean/evaluate.py P0473 --capabilities
python3 lean/evaluate.py --interface r20 P0473 --schema
python3 lean/evaluate.py --interface r20 P0473 lean/unified/examples/r20/P0473.json
python3 lean/evaluate.py --batch ./submissions --require-all --jobs 16 --out results.json
```

Use `python3 lean/evaluate.py --audit-library all --jobs 16` to recompile 256 groups of specialized lemmas over 98 problems. This operation supplies no submission verdict. Of these groups, 73 can attempt to import the current submission. Of those, 24 have a whole-model equivalence obligation and 49 provide specialized evidence. The other 183 use fixed mathematical definitions across 69 problems. R30 maps the 14 multi-module groups to seven current model interfaces. For the remaining 169 groups it rebuilds 1,611 source statements across rounds. Some are repeated across versions. It derives usable equalities, implications, bounds and witnesses. For 75 entries Lean also accepts replacing one fixed operation with an arbitrary parameter without adding a new hypothesis. A fixed example retains its original scope. No old verdict is used to evaluate a new submission.

Use `python3 lean/evaluate.py --verify-adaptations --jobs 16 --out adapted.json` for the supplemental controls. The 183 source groups produce 176 separate runs after consolidating the multi-module cases. For each standalone group, a synthetic guard tests proof dependencies, a second control duplicates private decisions with a linking equality and a third negates the guard. Failure to reuse a theorem does not imply that a formulation is invalid. The control receipt always reports `submission_verdict=false`. The grader reads the supplied expressions directly and can return `unknown`. See the [P0500 and P0503 JSON tests](test_adapt30.py) and [rule catalog](unified/derived30.json).

## Check the default interfaces

All 250 problems accept `whole-model-1`. The common comparison tries transfers in both directions and checks the optimization sense. It treats 239 WholeReference contracts, 10 older Reference contracts and both allocation rules of P0462 separately. To run the built-in controls, use either command below.

```bash
python3 lean/evaluate.py --verify-routes --jobs 16 --out controls.json
python3 lean/evaluate.py P0462 --verify-routes
```

For each rule the positive control adds a private objective coordinate tied to the original value. The negative control reverses the optimization direction. Lean checks each result using the same graph comparison as the submission path. An independent control on 69 problems adds a true conjunct to feasibility. It runs the recovered strategies in isolation and records 70 branch-specific results under `strategies`. The receipt has `scope=contract-controls-only` and `submission_verdict=false`. Use the regular evaluation commands for your own models. Search can return `unknown` even after all controls pass.

The [objective tests](test_generalization.py) illustrate the difference between the strict graph and effective reformulation. In P0450 a declared cost equal to the actual cost preserves the strict graph. An upper bound on cost can change the graph while preserving optimal decisions. Forcing the cost to increase by one allows a cost separation proof.

## Set up the environment

Use the files in this bundle. Run all commands from the directory containing `lean/`, `tools/` and `optimization_problem_sets/`. Use Python 3.10 or later, Lean 4.8.0 and compiled mathlib v4.8.0. On Windows, use WSL and keep the files in the Linux filesystem.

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
| `formulas` | Give the `kind`, Chinese `meaning` and `expr` for each constraint and exactly one objective. Input conditions are optional |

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

Each submission has its own 3600-second verification limit, including in a batch. Read `whole` in `verdict.json` for a single model or in each entry of the `results` array in `results.json` for a batch.

| `whole` | Meaning |
| --- | --- |
| `equivalent` | Lean proved equivalence. Count this model as verified. |
| `different` | Lean proved a difference under the strict criterion. Read `business_status` for reformulation checks. |
| `unknown` | The proof search was inconclusive. |
| `convention-dependent` | Read `variants` for the result under each convention. |
| `not-graded` | Check `stage` and `reason`. A timeout sets `stage` to `referee-timeout`. |

Use `whole_counts` and `stage_counts` for totals. Check `missing` for absent submissions and `evaluator_errors` for problems requiring a rerun after resolving an evaluation error.
