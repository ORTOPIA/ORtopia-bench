# Retailer Product Assortment Selection and Customer Offer Planning Problem

**English** · [简体中文](README.zh-CN.md)

**P0469** · Finance and Business

**Source paper:** Robust Dynamic Assortment Optimization in the Presence of Outlier Customers

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The retailer selects an assortment within the display capacity and updates it using purchase and no-purchase observations. Customer types are unobserved, and cumulative regret is evaluated under typical-customer preferences.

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

In each round a retailer displays a limited assortment of substitutable items. A customer can purchase one displayed item or leave without buying. The retailer knows item revenues and learns about typical preferences from past displays and choices, while outlier customers remain unidentified. It chooses assortments to minimize the cumulative revenue gap from the best assortment for typical customers, evaluating even the rounds with outliers under the typical choice law.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Chen, Xi; Krishnamurthy, Akshay; Wang, Yining. (2024). Robust Dynamic Assortment Optimization in the Presence of Outlier Customers. Operations Research, 72(3), 999–1015. [DOI: 10.1287/opre.2020.0281](https://doi.org/10.1287/opre.2020.0281)

```bibtex
@article{P0469,
  author = {Chen, Xi and Krishnamurthy, Akshay and Wang, Yining},
  title = {{Robust Dynamic Assortment Optimization in the Presence of Outlier Customers}},
  journal = {Operations Research},
  year = {2024},
  volume = {72},
  number = {3},
  pages = {999--1015},
  doi = {10.1287/opre.2020.0281},
  url = {https://doi.org/10.1287/opre.2020.0281}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2020.0281) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2020.0281) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.2020.0281) · [Paper PDF](paper.pdf)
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

Small and medium instances use one fixed assortment over the selling season. The large instance takes sampling counts and a confidence parameter and evaluates an upper bound on worst-case cumulative regret.

[Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Model details](problem_description/model_details.md)

## Generate, solve and check

Run the commands from this problem directory.

```shell
python -m pip install numpy scipy
```

The generator writes graded inputs to a new directory, `new_inputs`. The solve and check examples use the supplied small instance I003.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I003/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I003/instance.json --solution my_solution.json
```

[Large policy](solver_code/large/H001/worker.py) · [Solver source](solver_code/source/05_solver.py) · [Generator source](generator.py) · [Mathematical checker](feasibility_checker/archive/publication_check.py)

Public checks validate the fixed assortment for small and medium cases. To compute regret, the evaluator sets `ORTOPIA_P0469_ORACLE_DIR` for the checker only, pointing to the private root containing `small/I003/design-oracle.npz` and `medium/I004/design-oracle.npz`. The checker also accepts the matching archive via `--oracle-file`.

For large cases the evaluator uses `--official-dir` to supply the registered instance and its private data for scoring.

<!-- benchmark:standard-submission:start -->
## Submission format

Select the template for your instance.

[Small I003](solutions/small/I003/solution_template.json) · [Medium I004](solutions/medium/I004/solution_template.json) · [Large](solution_template.json)
<!-- benchmark:standard-submission:end -->
