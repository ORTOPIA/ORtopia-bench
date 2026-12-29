# Online pricing with unknown product clusters

**English** · [简体中文](README.zh-CN.md)

<a id="english"></a>

**P0518** · Finance and Business

Pricing by product context and learning product demand clusters online

## Business setting

An online retailer has unlimited inventory of every product. A product may attract few searches, so its own sales history can provide little information about how customers respond to price. Products that share demand coefficients can provide information about one another, even when their observed features differ. The retailer initially knows neither which products share coefficients nor how many distinct groups there are.

<!-- scenario-figure:start -->
![Pricing by product context and learning product demand clusters online](assets/scene_en.png)

Pricing by product context and learning product demand clusters online
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/2](assets/mathematical_model/page-01.svg)

![Mathematical model 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

## Statements and reference solutions

The two-period instances permit second-period prices to depend on the first product view and purchase outcome. Use the catalog prior to weight the two-period expected revenues.

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Full model description](problem_description/model_details.md)

[Inputs by tier](data_instances) · [Solution template](solution_template.json)

## Reproduction and checking

[Instance generator](generator.py) · [Solver](solver_code/solver.py) · [Checker](solver_code/check_feasibility.py) · [Submission template](solution_template.json)

Run from this problem directory. The checker evaluates the submitted policy under the instance distribution.

```shell
python -m pip install -r solver_code/requirements.txt
python generator.py --case small_03 --output regenerated
python solver_code/solver.py --instance-file data_instances/small/I003/instance.json --output reproduced/solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I003/instance.json --case I003 --scale small --solution reproduced/solution.json
```

## Lean verification

For nonnegative grid prices, interval membership is equivalent to bounding the offset from the lower endpoint by zero and the interval length.
[Source formula](mathematical_model.tex#L16-L17) · [Row and witnesses](lean/Standard.lean)

For the same complete posted menu, eliminate or reconstruct the viewed item’s actual price by indexing the menu. Both presentations preserve every price bound and expected revenue.

Context scores, demand link, views and the policy-induced expectation are common inputs.

[L9–20](mathematical_model.tex#L9-L20), [L27–45](mathematical_model.tex#L27-L45), [L47–61](mathematical_model.tex#L47-L61) · [Reformulation](lean/ReformulationCheck.lean) · [Equivalence judgement](lean/Judgement.lean)

From the repository root:
~~~sh
python lean/check.py --problem P0518
~~~

<!-- benchmark:paper-citation:start -->
## Paper reference

Sentao Miao, Xi Chen, Xiuli Chao, Jiaxi Liu, Yidong Zhang (2022). Context-Based Dynamic Pricing with Online Clustering. *Production and Operations Management*. [DOI](https://doi.org/10.1111/poms.13783) · [PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->


<!-- empirical-data-new20-v1 -->
## Empirical case

[Inspect observed inputs, assumptions, solution and independent verification](empirical_data/empirical_01/README.md)
