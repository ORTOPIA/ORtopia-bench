# Whole-model review of five supplemental submissions

This entry point replays the reviews of P0491, P0500, P0511, P0512 and P0516. Each review binds the submitted formulation, statement and reference equations to a Lean proof and a mathematical argument. Supply UTF-8 files with LF or CRLF line endings. From a built mathlib v4.8.0 project using Lean 4.8.0, run

```sh
lake env python /path/to/frozen_supplements/replay.py P0516 formulation.json problem.md mathematical_model.tex
```

A result of `lean_and_local_mathematical_review` combines the freshly checked Lean declarations with the mathematical argument for that problem. An `unmatched_supplement` response lists the inputs that need a new review. For `unregistered_supplement`, use the other whole-model checkers.
