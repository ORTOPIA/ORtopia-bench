# Check models against the extended R20 references

**English** · [简体中文](EXTENDED.zh-CN.md) · [Setup and scoring](README.md)

Run the commands from the repository root. Use the same interface for schema export and evaluation. The choice fixes the reference before the checker reads the model.

| `--interface` | Problems | Reference used |
|---|---:|---|
| `default` | 250 | Original for every problem. This is the default when the flag is omitted. |
| `r20` | 40 | Extended definitions for the IDs listed by `--interface r20 --list`. |
| `revised` | 250 | R20 for those 40 IDs and the original for the other 210. Select this explicitly. |

## Build an independent model

For a blind evaluation, give the modeler only the statement from `--input`. Once the formulation is fixed, use `--schema` to encode it in [whole-model-1](whole/WHOLE_AST.md). This format lets the author define private decisions, auxiliary expressions and formulas independently of the worked examples.

```bash
python3 lean/evaluate.py --interface r20 --list
python3 lean/evaluate.py --interface r20 P0473 --input --out statement.json
python3 lean/evaluate.py --interface r20 P0473 --schema --out fields.json
python3 lean/evaluate.py --interface r20 P0473 my-model.json --validate-only
python3 lean/evaluate.py --interface r20 P0473 my-model.json --out result.json
```

Save `my-model.json` as UTF-8, up to 128,000 bytes. For a format example, see [P0473.json](unified/examples/r20/P0473.json). Recheck the field bindings when moving an existing submission to R20.

## Edit a public Lean example

The [40 JSON examples](unified/examples/r20/fields/) are ready to edit or run. This command checks every example with Lean.

```bash
python3 lean/evaluate.py --interface r20 --batch lean/unified/examples/r20/fields --require-all --jobs 4 --receipts checks --out summary.json
```

The receipt marks these submissions with `example_based=true`. The checker reruns proofs against the submitted fields.

`--example` and `--export-examples` require `--interface r20`. They expose worked formulations from published Lean files as editable `r20-fields-1` JSON. Use them for instruction and regression tests. Reading the examples reveals modeling choices and rules out a blind evaluation.

```bash
python3 lean/evaluate.py --interface r20 P0473 --example --out example.json
python3 lean/evaluate.py --interface r20 --export-examples examples-r20
python3 lean/evaluate.py --interface r20 P0473 example.json --out original-result.json
```

Bulk export requires a new directory. Keep `version`, `problem`, `interface`, `contract_sha256` and the component names under `models` unchanged. Supply all six fields for each component.

| Field | Meaning |
|---|---|
| `Raw` | Decision type for each input, including private variables |
| `accepts` | Input conditions |
| `feasible` | Feasibility of a raw decision for the input |
| `observe` | Map from raw decisions to public plans |
| `value` | Objective value |
| `sense` | `min` or `max` |

To test the direction check, save a copy as `reversed.json` and change just `models.primary.sense` from `min` to `max`. Run the following command and inspect `edited_fields`, `stage` and `whole`.

```bash
python3 lean/evaluate.py --interface r20 P0473 reversed.json --out reversed-result.json
```

Each edited field other than `sense` must be a single mathematical term in the template's vocabulary and binder context. Prefer a single line. The [field reader](unified/structured20.py) limits names and notation. [MathField.lean](MathField.lean) checks the grammar and expected type. Arbitrary Lean commands, imports, tactics and new declarations are excluded. Parameters, auxiliary functions and wrappers stay fixed. Use `whole-model-1` for a different formulation.

Some published examples share functions with the reference. P0480, P0493 and P0494 use a shared objective. P0486 and P0497 use a shared feasibility predicate. These dependencies matter when interpreting a replay.

- P0163 exposes the final `observe` override. P0491 exposes the model behind the alias.
- P0462 uses divisible quantities under R20.
- P0478 requires `primary` and `general`. The main verdict covers only `primary`.
- P0507 requires both `diffusion` and `queue`. The checker combines both components.

## Run a batch and read the results

Put one `Pxxxx.json` per problem in `submissions/`. To check all 250 under the mixed selection, run

```bash
python3 lean/evaluate.py --interface revised --batch submissions --require-all --jobs 4 --receipts receipts --out summary.json
```

`--require-all` checks coverage before grading. Omit it for a subset. `--receipts` is batch-only and writes each completed result to `receipts/Pxxxx.json`. Existing receipt names cause an error. Use a fresh directory for each run. Check `interface_counts` in the summary and `requested_interface` and `interface` on each receipt.

`--validate-only` runs format checks without Lean. A `valid-syntax` receipt does not establish that a term type-checks or that a model is valid. A full run gives each model up to 3,600 seconds across proof methods. Read `stage`, `whole`, `business_status` and the stated scope together. A local lemma, an unsuccessful search or a timeout leaves the full question open. A difference at fixed coordinates may still require review of the decision mapping.
