# Selecting Retail Assortments with Cross-Group Customer Preferences

**English** · [简体中文](README.md#chinese)

**P0095** · Finance and Business

**Source paper:** Constrained Assortment Optimization Under the Cross-Nested Logit Model

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0095 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A retailer chooses which candidate products to offer while satisfying specified cost or resource restrictions. Customer preferences are described through overlapping product groups, so one product can influence the appeal of several groups and the value of an assortment depends on these interactions. Using the supplied piecewise approximation of customer preferences, the retailer assesses alternative offerings and seeks a higher-valued product combination within the available operating resources.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Le, Cuong; Mai, Tien. (2024). Constrained Assortment Optimization Under the Cross-Nested Logit Model. Production and Operations Management, 33(10), 2073–2090. [DOI: 10.1177/10591478241263857](https://doi.org/10.1177/10591478241263857)

```bibtex
@article{P0095,
  author = {Le, Cuong and Mai, Tien},
  title = {{Constrained Assortment Optimization Under the Cross-Nested Logit Model}},
  journal = {Production and Operations Management},
  year = {2024},
  volume = {33},
  number = {10},
  pages = {2073--2090},
  doi = {10.1177/10591478241263857},
  url = {https://doi.org/10.1177/10591478241263857}
}
```

Sources: [DOI / publication](https://doi.org/10.1177/10591478241263857) · [Crossref DOI metadata](https://api.crossref.org/works/10.1177/10591478241263857)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Single-file instance generation, solving and feasibility validation |
| [data_instances](data_instances/README.en.md) | Three small, four medium and three large cases, plus [three cold-start inputs](data_instances/medium_large/README.md) with 10,000–200,000 binary variables |
| [empirical_data](empirical_data/mark_vend_542/README.md) | Mark Vend · 542 market observations, 15,740 offer decisions and nine segment flags |
| [Gurobi · 3,600 s](../../../benchmarks/gurobi-3600s/README.md) | Cold-start traces and replay for 1, 8 and 16 threads |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

`generator.py` contains the instance construction, solver and feasibility validation code together with the required base data, and runs as a standalone file. Run `python generator.py --help` for scale, seed and output options. Install the third-party libraries used by the problem and configure a license for models using Gurobi.


Run the [Gurobi baseline](gurobi_baseline.py) on large I001 with a one-hour budget using `python gurobi_baseline.py data_instances/large/I001/instance.json NEW_REPORT.json --seconds 3600 --focus-feasibility --solution NEW_SOLUTION.json`. The default and maximum budget is 3600 seconds. Earlier runs with an 1800-second budget are recorded separately as historical comparisons.

<!-- benchmark:standard-submission:start -->
Use the [assortment template](solution_template.large.json) for the medium_large and large heterogeneous cases. Earlier cases use the [original template](solution_template.json). In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
