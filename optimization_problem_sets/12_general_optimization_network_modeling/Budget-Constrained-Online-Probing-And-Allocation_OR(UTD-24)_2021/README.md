# Arrival Probing, Acceptance, and Rejection Problem

**English** · [简体中文](README.zh-CN.md)

**P0458** · General Optimization and Network Modeling

**Source paper:** Online Allocation and Pricing: Constant Regret via Bellman Inequalities

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Each arrival may be accepted, rejected, or probed before a second accept/reject decision. Acceptance and probing consume separate budgets, and rewards are hidden until revealed.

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

On observing a request type, accept it, reject it or spend a probe to reveal the reward before deciding. Each acceptance and each probe uses one unit of its own budget.

<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Vera, Alberto; Banerjee, Siddhartha; Gurvich, Itai. (2021). Online Allocation and Pricing: Constant Regret via Bellman Inequalities. Operations Research, 69(3), 821–840. [DOI: 10.1287/opre.2020.2061](https://doi.org/10.1287/opre.2020.2061)

```bibtex
@article{P0458,
  author = {Vera, Alberto and Banerjee, Siddhartha and Gurvich, Itai},
  title = {{Online Allocation and Pricing: Constant Regret via Bellman Inequalities}},
  journal = {Operations Research},
  year = {2021},
  volume = {69},
  number = {3},
  pages = {821--840},
  doi = {10.1287/opre.2020.2061},
  url = {https://doi.org/10.1287/opre.2020.2061}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2020.2061) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2020.2061) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.2020.2061) · [Paper PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Instance generator |
| [data_instances](data_instances) | Input files by tier |
| [problem_description/with_symbols](problem_description/with_symbols) | Chinese and English symbolic descriptions |
| [problem_description/without_symbols](problem_description/without_symbols) | Chinese and English plain-language descriptions |
| [solver_code](solver_code) | Solver and mathematical checker |

## Decisions by tier

Small and medium instances maximize the expected reward of an online rule. The supplied path records its actions. The large instance minimizes a conditional upper bound given the public sequence and evaluates a separate online trajectory.

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Model details](problem_description/model_details.md)

## Generate, solve and check

Run these commands from the problem directory. For small and medium cases the solver emits an online policy for every reachable state and the matching trajectory actions. The checker evaluates expected reward under the input law. For the large case the solver also reads `data.npz` beside the input, computes a conditional expected reward bound and provides a separate online trajectory.

```shell
python -m pip install numpy scipy
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

To generate a separate input, keep the repository’s `tools/generators/` directory and run `python generator.py --scale small --seed 42 --out new_inputs`.

<!-- benchmark:standard-submission:start -->
## Submission format

Select the template for your instance.

[Small I001](solutions/small/I001/solution_template.json) · [Medium I001](solutions/medium/I001/solution_template.json) · [Large](solution_template.json)
<!-- benchmark:standard-submission:end -->
