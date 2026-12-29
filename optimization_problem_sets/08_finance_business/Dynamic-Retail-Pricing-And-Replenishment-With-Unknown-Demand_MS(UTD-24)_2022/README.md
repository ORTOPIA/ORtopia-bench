# What should the retailer charge and how much stock should it receive?

**English** · [简体中文](README.zh-CN.md)

**P0465** · Finance and Business

Cross-domain research: Warehousing, Logistics and Supply Chains.

**Source paper:** Dynamic Pricing and Inventory Control with Fixed Ordering Cost and Incomplete Demand Information

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The retailer sets a price and an order-up-to level using current stock and past demand before the next demand realization.

Counts in the illustration are schematic and do not represent a solved instance.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 2 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 2 pages](assets/mathematical_model/page-02.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

Before each period’s demand is known, a retailer sets its price and replenishment target using opening inventory and past prices, replenishments and demand. Each order incurs a fixed cost, and both surplus stock and backorders carry into the next period. The retailer learns from its demand history while choosing prices, order frequency and inventory levels to maximize expected average profit over the selling horizon after ordering, holding and backlog costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Chen, Boxiao; Simchi-Levi, David; Wang, Yining; Zhou, Yuan. (2022). Dynamic Pricing and Inventory Control with Fixed Ordering Cost and Incomplete Demand Information. Management Science, 68(8), 5684–5703. [DOI: 10.1287/mnsc.2021.4171](https://doi.org/10.1287/mnsc.2021.4171)

```bibtex
@article{P0465,
  author = {Chen, Boxiao and Simchi-Levi, David and Wang, Yining and Zhou, Yuan},
  title = {{Dynamic Pricing and Inventory Control with Fixed Ordering Cost and Incomplete Demand Information}},
  journal = {Management Science},
  year = {2022},
  volume = {68},
  number = {8},
  pages = {5684--5703},
  doi = {10.1287/mnsc.2021.4171},
  url = {https://doi.org/10.1287/mnsc.2021.4171}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/mnsc.2021.4171) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/mnsc.2021.4171) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/mnsc.2021.4171) · [Paper PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Standalone instance construction, solving and checking |
| [data_instances](data_instances) | Input files by tier |
| [problem_description/with_symbols](problem_description/with_symbols) | Chinese and English symbolic descriptions |
| [problem_description/without_symbols](problem_description/without_symbols) | Chinese and English plain-language descriptions |
| [solver_code](solver_code) | Solver, mathematical checker and source manifest |

## Decisions by tier

Small and medium instances specify a common price and two replenishment targets. The large instance uses cycle lengths, state-dependent prices, inventory targets and a demand threshold to evaluate a lower bound on average expected profit.

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Model details](problem_description/model_details.md)

## Generate, solve and check

Run the commands from this problem directory. Solving with Gurobi requires a valid license.

```shell
python -m pip install "gurobipy>=13" numpy scipy
```

The generator writes graded inputs to a new directory, `new_inputs`. The solve and check examples use the supplied small instance I003.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I003/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I003/instance.json --solution my_solution.json
```

[Large policy](solver_code/large/H001/inventory41.py) · [Solver source](solver_code/source/05_solver.py) · [Generator source](generator.py) · [Mathematical checker](feasibility_checker/archive/publication_check.py)

Small and medium policies can use any feasible combination of price and targets. The checker integrates expected average profit.

<!-- benchmark:standard-submission:start -->
## Submission format

Select the template for your instance.

[Small I003](solutions/small/I003/solution_template.json) · [Medium I003](solutions/medium/I003/solution_template.json) · [Large](solution_template.json)
<!-- benchmark:standard-submission:end -->
