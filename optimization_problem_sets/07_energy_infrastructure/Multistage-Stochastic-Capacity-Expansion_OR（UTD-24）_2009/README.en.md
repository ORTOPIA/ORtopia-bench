# Multistage Stochastic Capacity Expansion

[简体中文](README.md) · [English](README.en.md)

**P0520** · Energy and Infrastructure

## Business setting

A planner invests in capacity as demand and costs unfold over a scenario tree. An investment approved today can support operations in several future scenarios. Its cost is charged once at the approval node, and the facility can expand again later on the same scenario path.

<!-- scenario-figure:start -->
## Scenario

![The distribution grid illustrates the paper’s general capacity-expansion model. Growth can justify adding a transformer; with stable demand the operator can defer expansion. The ten instances use the general multistage model.](assets/scene_en.png)

The distribution grid illustrates the paper’s general capacity-expansion model. Growth can justify adding a transformer; with stable demand the operator can defer expansion. The ten instances use the general multistage model.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

This problem uses the general multiple-expansion master problem MP on pages 10–11 of the author manuscript. The journal article calls it SV-MP on page 1275. The objective weights expansion and operating costs by node probabilities. Each node selects exactly one feasible plan whose expansion requests must be approved at the corresponding ancestors.

![Mathematical model, page 1](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2](assets/mathematical_model/page-02.svg)
<!-- benchmark:compiled-math:end -->

## Statements and reference solutions

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Detailed setting](problem_description/model_details.md)

The journal gives a separate electricity-distribution application, CF-E, with flow balance and radial operation on page 1278. The ten benchmark cases instantiate the general master with one facility and two services that meet demand together. Small cases have 31 scenario nodes and large cases have 65,535. Each original MP has a feasible strategy and an exact lower bound of equal cost. Gurobi solves the explicitly enumerated small masters. For medium and large cases it solves an equivalent Bellman LP, and its dual flows recover the original binary policy. [Case sizes, optimal values and certificates](data_instances/README.en.md)

## Reproduction and checking

[Instance generator](generator.py) · [Solver](solver_code/solver.py) · [Checker](solver_code/native_check.py) · [Submission template](solution_template.json)

Run the following commands from this directory. Add `--gurobi` to repeat the equivalent LP cross-check on a medium or large case. The large LP used about 2 GB of solver memory.

```shell
python -m pip install -r solver_code/requirements.txt
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file regenerated/instance.json --output reproduced/solution.json
python solver_code/native_check.py --instance-file regenerated/instance.json --solution reproduced/solution.json
```

Grant bits use binary-heap node order, starting with the low bit of the first byte. Set `selector_encoding` to `all_granted` to request every grant on the current node's history. For other feasible columns, use `indices_1based` and supply one column number per node in `indices`. The checker replays every request against ancestral approvals, recovers service levels and costs, and compares the exact objective with the certified lower bound.

<!-- benchmark:paper-citation:start -->
## Source paper

Kavinesh J. Singh, Andy B. Philpott, R. Kevin Wood (2009). Dantzig-Wolfe Decomposition for Solving Multistage Stochastic Capacity-Planning Problems. *Operations Research*, 57(5), 1271–1286. [DOI](https://doi.org/10.1287/opre.1080.0678) · [Institutional archive](https://hdl.handle.net/10945/38417)
<!-- benchmark:paper-citation:end -->

[Author manuscript](paper.pdf)
