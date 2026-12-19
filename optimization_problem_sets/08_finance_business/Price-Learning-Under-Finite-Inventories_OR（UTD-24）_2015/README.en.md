# Dynamic Pricing and Learning with Finite Inventories

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0517** · Finance and Business

Adaptive pricing and demand learning across selling seasons

## Business setting

A seller posts prices for a limited stock of a perishable product over consecutive selling seasons. Hotel bookings are one example. Once a stay date passes, an unsold room can no longer earn revenue for that night. The seller knows how long each season lasts and how much stock it starts with, but knows the demand response to price only up to two unknown parameters. A price affects current revenue, the chance of retaining stock for later periods, and the sales observations available for future pricing. Stock expires at the end of a season, while the seller retains the pricing and sales history across seasons.

<!-- scenario-figure:start -->
![Adaptive pricing and demand learning across selling seasons](assets/scene_en.png)

Adaptive pricing and demand learning across selling seasons
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/2](assets/mathematical_model/page-01.svg)

![Mathematical model 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

## Statements and reference solutions

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Full model description](problem_description/model_details.md)

Policy revenue interval under the true demand parameters.

The policy is Bayes-optimal for the specified prior over two demand types and two allowed prices. The reported revenue interval evaluates that policy at the actual demand parameters over every reachable sales history. Each case’s `policy.npz` stores the state keys and price actions by decision period.

[Browse the ten inputs, policies and evaluations](data_instances/README.en.md)

## Reproduction and checking

[Instance generator](generator.py) · [Solver](solver_code/solver.py) · [Checker](solver_code/check_feasibility.py) · [Submission template](solution_template.json)

Run from this problem directory. The checker recomputes the registered policy and its evaluation.

```shell
python -m pip install -r solver_code/requirements.txt
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file data_instances/small/I001/instance.json --output reproduced/solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution reproduced/solution.json
```

## Lean verification

Away from a season reset, inventory after the period plus the binary sale equals inventory before it.
[Source formula](mathematical_model.tex#L29-L31) · [Row and witnesses](lean/Standard.lean)

Zip the price and binary-sales histories by period, or separate them again. The same quoted-price rule and trajectory preserve admissibility, seasonal resets, stockout censoring and expected revenue.

Bernoulli draws and expectation come from the supplied probability space. The result concerns history representation; link regularity and learning regret rates are outside the proof.

[L6–18](mathematical_model.tex#L6-L18), [L20–41](mathematical_model.tex#L20-L41) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0517
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Arnoud V. den Boer, Bert Zwart (2015). Dynamic Pricing and Learning with Finite Inventories. *Operations Research*. [DOI](https://doi.org/10.1287/opre.2015.1397) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## Empirical case

[Inspect observed inputs, assumptions, solution and independent verification](empirical_data/empirical_01/README.md)
