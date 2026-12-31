# Versioned source comparisons

Run from the prepared benchmark directory using the Lean 4.8.0 and mathlib setup
in [the checker guide](../../README.md). Each supported problem has a reviewed
profile in this folder and a separately distributed, hash-bound source bundle.
The files named Pxxxx.lean are continuations of the corresponding Base.lean.
They are compiled together in a fresh directory. Existing binaries in a bundle
are ignored.

```sh
python3 lean/evaluate.py P0502 --source-profiles /path/to/bundle --out handover.json
python3 lean/evaluate.py --source-profiles /path/to/bundle --jobs 12 --out profiles.json
python3 lean/evaluate.py P0001 /path/to/model.json --original /path/to/manuscript.txt --source-profiles /path/to/bundle
```

Use an unused output path. The third example checks the supplied AST and
original manuscript bytes against the registered submission before running Lean.
The first two replay registered ASTs. The receipt records whether the caller
also supplied the manuscript. Different bytes require a new reviewed binding.

## Whole-plan comparisons

The second edition has its own pinned manifest in `complete/` and a distinct
`bundle8/` input tree. It contains eight follow-up comparisons. Each one
includes a full assignment of a feasible witness and a proof ruling out the
corresponding observation or value on the other side. The interpretation
and assumptions for each comparison are recorded in the manifest.

```sh
python3 lean/evaluate.py --complete-profiles /path/to/bundle8 --jobs 16 --out complete.json
python3 lean/evaluate.py --complete-profiles /path/to/bundle8 --original /path/to/drafts --out original.json
python3 lean/evaluate.py P0484 /path/to/submission.json --complete-profiles /path/to/bundle8 --original /path/to/P0484.txt
```

The middle command additionally checks each `Pxxxx.txt` against the registered
draft digest. A byte match establishes provenance. Matching the manuscript to
its formal interpretation still requires reading the formulas. See
`binding.separation` for a negative theorem, `binding.scope` for the inputs and
`binding.finding` for the separate results under restored fields or assumptions.

Seven entries bind the complete first-stage proof as `Base.lean`. P0484 uses
its own R20 reference, input contract and frozen submission, independent of
the earlier default-contract comparison. Every second-stage comparison requires
an exact `Submission.lean` and repeats the audit in a fresh directory. Both
editions are opt-in, and neither changes the benchmark score.

## Reading results

* `scoring: false` applies to the entire receipt and each problem. The standard
  `automatic_check` and `business_check` are unchanged. A checked negative theorem
  or a conditional equivalence has `status: verified` too.
* `binding.scope` describes the input hypotheses and the interpretation of the
  submitted formula. `binding.extension_theorems` indexes the new Lean declarations.
  `audited_theorems` also lists the base declarations. Consult the named theorem
  for its quantifiers. Some declarations compare manuscript formulas directly,
  including cases where the historical translation erased an index.
* `version` compares the delivered and current statements. `criterion` isolates
  when the entire plan/value relation is preserved. `extension` checks the new
  fields, reference embedding or counterexample. `scoped` checks both directions
  under stated assumptions. `threshold`, `policy`, `witness` and `ambiguity`
  cover distinct claims about deadlines, dominated actions, equilibrium witnesses
  and alternative interpretations.

## Adding a comparison

Write the reference extension and the transfer or counterexample proof.
Use separate constructors for competing interpretations. Include a regression
for the old interface and at least one boundary case. Record each result with
`#print axioms`. The installed registry binds the reviewed source, exact input
bytes, statement identifiers, dependency hashes, compiler and theorem names.
Update it only after reviewing the formal interpretation against the source.
Run `python3 -m unittest test_source_profiles` from the lean directory and
rebuild the profile from source.

A profile cannot grant a pass to a different submission. A newly produced
model requires an independent comparison. No real-world instances or model API
calls are used.
