# Retailer Product Assortment Selection and Customer Offer Planning Problem

**English** · [简体中文](README.md#chinese)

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

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 4 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 4 pages](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3 of 4 pages](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4 of 4 pages](assets/mathematical_model/page-04.svg)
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
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Complete selected model and source qualifications |
| [generator.py](generator.py) | Standalone instance construction, solving and checking |
| [data_instances/README.en.md](data_instances/README.en.md) | Three small, four medium and three large instances, with results |
| [problem_description/with_symbols](problem_description/with_symbols) | Chinese and English symbolic descriptions |
| [problem_description/without_symbols](problem_description/without_symbols) | Chinese and English plain-language descriptions |
| [solver_code](solver_code) | Solver, mathematical checker and source manifest |

## Selected model and input scope

Small instances I001, I002 and I003 contain 27,568 × 1,723, 75,306 × 3,423, 178,727 × 6,163 variables × constraints, respectively (sequential policy model over all reachable offer and purchase histories).

The three large instances have two products, one slot and ten arrivals, with distinct prices and utilities. Each full history tree has 7,324,218 variables and 2,441,406 flow conservation equations. HiGHS solves the LP and the independent checker verifies the public assortment policy.


Each small instance covers three customer arrivals, two available slots, and five, six or seven products. One arrival may be an outlier. Every feasible offer and purchase history belongs to a single sequence-form model. SciPy HiGHS solves its full-support, uncontaminated MNL objective. The public policy attains zero regret under every permitted contamination by the utility-box certificate.

In all ten instances, filling the assortment with the highest public-revenue items is optimal throughout the specified range of typical utilities. Offering that fixed assortment every round therefore gives zero regret. Hidden utilities are available only to the evaluator.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

## Generate, solve and check

Run the commands from this problem directory.

```shell
python -m pip install numpy scipy
```

The generator writes graded inputs to a new directory, `new_inputs`. The solve and check examples use the supplied small instance I001.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

<!-- benchmark:standard-submission:start -->
## Standard submissions

All ten instances share [solution_template.json](solution_template.json). In a copy, set `instance_sha256` to the SHA-256 of the selected instance file’s raw bytes. Fill in the fields below under `decisions`, remove the top-level `template` marker, and save the file as `my_solution.json`.

Decision fields are `offers_all_periods_zero_based`.

- `offers_all_periods_zero_based` — List of zero-based item indices offered in every period.

A compact submission lists a constant assortment in zero-based item order. The verifier checks that public revenues determine it within capacity, that it maximizes typical revenue throughout the certified utility range, and that zero TOTE regret is attained. A general history-dependent policy requires its own evaluation.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
