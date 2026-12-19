# Relief Warehouse Opening, Inventory Prepositioning, and Disaster Response Planning

**English** · [简体中文](README.md#chinese)

**P0464** · Emergency Response

Cross-domain research: Warehousing, Logistics and Supply Chains.

**Source paper:** Stochastic optimization models for location and inventory prepositioning of disaster relief supplies

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Warehouses and supplies are chosen before the disaster. Procurement and deliveries then adapt to available stock and road capacity, with a penalty for unmet demand.

Counts in the illustration are schematic and do not represent a solved instance.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 6 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 6 pages](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3 of 6 pages](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4 of 6 pages](assets/mathematical_model/page-04.svg)

![Mathematical model, page 5 of 6 pages](assets/mathematical_model/page-05.svg)

![Mathematical model, page 6 of 6 pages](assets/mathematical_model/page-06.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A relief agency decides which warehouses to open and how much stock to preposition before a disaster. Once conditions are known, it buys and transports supplies according to actual demand, usable inventory, procurement availability and road capacity, accounting for leftover stock and unmet demand. With only support and mean information available in advance, the agency minimizes preparation cost plus the worst-case expected cost of its response.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Shehadeh, Karmel S.; Tucker, Emily L. (2022). Stochastic optimization models for location and inventory prepositioning of disaster relief supplies. Transportation Research Part C: Emerging Technologies, 144, 103871. [DOI: 10.1016/j.trc.2022.103871](https://doi.org/10.1016/j.trc.2022.103871)

```bibtex
@article{P0464,
  author = {Shehadeh, Karmel S. and Tucker, Emily L.},
  title = {{Stochastic optimization models for location and inventory prepositioning of disaster relief supplies}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2022},
  volume = {144},
  pages = {103871},
  doi = {10.1016/j.trc.2022.103871},
  url = {https://doi.org/10.1016/j.trc.2022.103871}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2022.103871) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2022.103871) · [Elsevier publisher](https://linkinghub.elsevier.com/retrieve/pii/S0968090X22002856) · [Paper PDF](paper.pdf)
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

The instances use the two-stage distributionally robust model and retain the full worst-case response cost. The ten reference plans are checked against the original storage limits and cost coefficients. Their objective values are within 0.000001 of rounding-corrected global lower bounds.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

## Generate, solve and check

Run the commands from this problem directory. Solving with Gurobi requires a valid license.

```shell
python -m pip install gurobipy
```

The generator writes graded inputs to a new directory, `new_inputs`. The solve and check examples use the supplied small instance I001.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

One relief depot stocks individually chosen quantities of each commodity under a shared space budget and disaster exposure. The solver uses two joint scenarios with the required marginal moments in the master problem and separates the worst disaster and stock-survival outcomes. It checks the inventory plan and matching bounds. The direct decision counts for I001, I002 and I003 are at least 1,000,020, 1,000,040 and 1,000,060, respectively.

<!-- benchmark:standard-submission:start -->
## Standard submissions

All ten instances share [solution_template.json](solution_template.json). In a copy, set `instance_sha256` to the SHA-256 of the selected instance file’s raw bytes. Fill in the fields below under `decisions`, remove the top-level `template` marker, and save the file as `my_solution.json`.

Decision fields are `instance_id`, `objective_value`, `variables`.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
