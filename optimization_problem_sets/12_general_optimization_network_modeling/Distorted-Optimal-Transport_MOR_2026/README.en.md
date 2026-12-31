# Distorted optimal transport

**English** · [简体中文](README.zh-CN.md)

**P0532** · III-08

Choose a joint distribution with given marginals to minimize the distorted expectation of a cost. The cost and the distortion can vary across instances, as in equation (9) of the paper.

Source paper · *Distorted Optimal Transport*. Mathematics of Operations Research, 2026. [DOI](https://doi.org/10.1287/moor.2024.0591)

## Problem statement

[Setting and assumptions](problem_description/model_details.md) · [Statement with notation](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md)

<!-- scenario-figure:start -->
## Scenario

![Small case only. Pairing two uniform marginals in different ways changes the distorted expectation of their sum.](assets/scene_en.webp)

Small case only. Pairing two uniform marginals in different ways changes the distorted expectation of their sum.
<!-- scenario-figure:end -->

## Continuous benchmark

Each tier contains one infinite-dimensional optimization problem. The decision is a Borel probability measure with the two prescribed marginals. The tiers distinguish the input functions. They do not prescribe solver complexity.

| Tier | Marginals | Cost | Distortion |
|---|---|---|---|
| Small | Two standard uniforms | Sum | Inverse S, Example 2 |
| Medium | Distinct polynomial quantiles | Sum | Convex square |
| Large | Polynomial and rational quantiles | Product of positive parts | Concave mixture of three powers |

The small case uses Example 2 under equation (9). The benchmark supplies the other two sets of data. Run from the repository root in the [original16 environment](../../../tools/original16/requirements.txt) with a fresh directory.

~~~sh
python -B tools/original16/run.py --ids P0532 --out run532
python -B tools/original16/run.py --ids P0532 --verify
~~~

[Input definitions](generator.py) · [Reference solver and proofs](../../../tools/original16/distortion532.py) · [Results](../../../tools/original16/transport_index.csv)

## Earlier discrete release

The [archived instance index](data_instances/instances_manifest.json), [answer format](solution_template.json), [solver](solver_code/solver.py) and [checker](solver_code/check_feasibility.py) use discrete marginals. Their scores are separate from the continuous benchmark.

[Associated empirical case and its evidence](../../../docs/real-data/iii-iv-2026-12-01/III-08/README.md)

## Mathematical model

[Complete LaTeX source](mathematical_model.tex)

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)
