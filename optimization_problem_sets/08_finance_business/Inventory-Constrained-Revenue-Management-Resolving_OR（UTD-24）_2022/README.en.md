# Constant Regret Resolving Heuristics for Price-Based Revenue Management

[简体中文](README.md) · [English](README.en.md)

<a id="english"></a>

**P0515** · Finance and Business

Dynamic pricing and re-solving under inventory constraints

## Business setting

A retailer starts a selling season with fixed inventory. At the beginning of each period, the retailer observes the stock of each product and posts prices before demand is known. The price vector determines the distribution of current demand. Opening stock caps sales product by product, and closing stock determines the inventory available for the next pricing decision. The retailer chooses a pricing policy to maximize expected revenue over the season.

<!-- scenario-figure:start -->
![Dynamic pricing and re-solving under inventory constraints](assets/scene_en.png)

Dynamic pricing and re-solving under inventory constraints
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/3](assets/mathematical_model/page-01.svg)

![Mathematical model 2/3](assets/mathematical_model/page-02.svg)

![Mathematical model 3/3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

## Statements and reference solutions

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Full model description](problem_description/model_details.md)

Revenue of the executable pricing policy in the original model.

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

On the nonnegative integer grid a product’s sales equal the minimum of demand and inventory iff sales are bounded by both and attain one of them.
[Source formula](mathematical_model.tex#L17-L21) · [Row and witnesses](lean/Standard.lean)

Reparameterize a price vector by its mean-demand vector using the stated bijection. Both directions retain the same posted-price rule, stock balance, capped sales, price-dependent shock and expected revenue.

Admissible prices and rates, their inverse maps, histories and policy-dependent integration are supplied. Revenue uses capped sales from equation (1). Noise regularity, heuristic performance and optimality are outside the proof.

[L6–27](mathematical_model.tex#L6-L27), [L29–34](mathematical_model.tex#L29-L34), [L63–70](mathematical_model.tex#L63-L70), [L93](mathematical_model.tex#L93) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0515
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Yining Wang, He Wang (2022). Constant Regret Resolving Heuristics for Price-Based Revenue Management. *Operations Research*. [DOI](https://doi.org/10.1287/opre.2021.2219) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## Empirical case

[Inspect observed inputs, assumptions, solution and independent verification](empirical_data/empirical_01/README.md)
