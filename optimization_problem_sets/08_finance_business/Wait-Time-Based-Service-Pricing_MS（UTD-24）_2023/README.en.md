# Wait Time–Based Pricing for Queues with Customer-Chosen Service Times

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0509** · Finance and Business

Wait-dependent prices when customers choose their service duration

## Business setting

A public fast-charging station illustrates the decision facing an operator with one always-available server. An arriving driver sees the wait until charging can begin and the posted price per unit of charging time. The driver decides whether to join and, if joining, how long to charge. The operator learns the chosen duration at entry, and the driver stays for that duration. A price therefore affects both the payment from the current driver and the workload that later drivers will encounter.

<!-- scenario-figure:start -->
![Wait-dependent prices when customers choose their service duration](assets/scene_en.png)

Wait-dependent prices when customers choose their service duration
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/2](assets/mathematical_model/page-01.svg)

![Mathematical model 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

## Statements and reference solutions

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Full model description](problem_description/model_details.md)

Long-run return from wait-dependent pricing.

[Browse the ten inputs, policies and evaluations](data_instances/README.en.md)

## Reproduction and checking

[Instance generator](generator.py) · [Solver](solver_code/solver.py) · [Checker](solver_code/check_feasibility.py) · [Submission template](solution_template.json)

Run from this problem directory. The checker recomputes the registered policy and its evaluation.

```shell
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file data_instances/small/I001/instance.json --output reproduced/solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution reproduced/solution.json
```

## Lean verification

Join-at-equality threshold (6) for integer gross utility, total service payment and waiting cost at the chosen duration.
[Source formula](mathematical_model.tex#L49-L53) · [Row and witnesses](lean/Standard.lean)

Replace the customer response indicator by a realized-duration variable and disjoint join/balk cases. A customer joins at equality. Both directions yield the same workload dynamics and long-run revenue.

Desired duration, adaptation, the stochastic workload equation and the long-run revenue functional are fixed; the customer utility maximizer and the stationary law are not rederived.

[L5–22](mathematical_model.tex#L5-L22), [L32–53](mathematical_model.tex#L32-L53) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0509
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Chen-An Lin, Kevin Shang, Peng Sun (2023). Wait Time–Based Pricing for Queues with Customer-Chosen Service Times. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2022.4474) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


## Empirical instance

[Data provenance, calibrated inputs, solution and independent verification](empirical_data/empirical_01/README.md)
