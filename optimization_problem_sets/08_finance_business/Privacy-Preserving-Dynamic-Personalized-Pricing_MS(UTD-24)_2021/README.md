# Privacy-preserving personalized pricing

**English** · [简体中文](README.zh-CN.md)

**P0498** · Finance and Business

Demand, decisions and revenue

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The price selector combines current customer features with statistics released by the private learning procedure. Only that procedure reads earlier transactions.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/2](assets/mathematical_model/page-01.svg)

![Mathematical model 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

The retailer observes the customer context, posts a price and then observes the purchase outcome. Pricing decisions use only information available at the time of the offer.

<!-- benchmark:scenario-summary:end -->

## Decisions by tier

Small and medium instances evaluate expected regret under the pricing rule. The small instance uses scalar features and the medium instance uses vector features. The large instance evaluates a certified lower bound on expected revenue with price-dependent features.

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Model details](problem_description/model_details.md)

Select the template for your instance.

[Small I003](solutions/small/I003/solution_template.json) · [Medium I004](solutions/medium/I004/solution_template.json) · [Large](solution_template.json)

[Generator](generator.py) · [Solver](solver_code) · [Feasibility checker](feasibility_checker)

The large solver uses NumPy and Numba and reads `instance.json` and `data.npz` together. The checker verifies each adaptive price exclusion. Computing the revenue guarantee also requires the private demand parameter held by the evaluator.

<!-- benchmark:paper-citation:start -->
## Paper reference

Xi Chen, David Simchi-Levi, Yining Wang (2021). Privacy-Preserving Dynamic Personalized Pricing with Demand Learning. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2021.4129) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
