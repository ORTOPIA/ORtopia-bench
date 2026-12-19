# Berthing Ships with Cranes, Workers, and Yard Trucks

**English** · [简体中文](README.md#chinese)

**P0206** · Aviation, Railways and Maritime Ports

**Source paper:** Berth and quay crane allocation and scheduling with worker performance variability and yard truck deployment in container terminals

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0206 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0206 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A container terminal jointly assigns vessel berthing positions and operating periods, crane locations, workers, and yard trucks. Workers differ in productivity and availability, and effective crane output is limited by both worker performance and truck support. The plan must prevent incompatible vessel occupancy, preserve crane order, complete the workloads of physical vessel bays, and respect crane, worker, and truck resources. The objective is to minimize the sum of vessel completion times by coordinating waterside handling with the supporting transport operation.
<!-- benchmark:scenario-summary:end -->


One quay schedules 1,000, 1,001 or 1,002 vessels. Each vessel can occupy any of the shared late shifts, with all other calls permuted into the remaining shifts. This gives 1,000,000, 1,002,001 and 1,004,004 selectable vessel–start indicators. Crane, labor and truck limits remain in force. The physical arrival of each vessel gives a lower bound on the sum of completion times.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Chargui, Kaoutar; Zouadi, Tarik; El Fallahi, Abdellah; Reghioui, Mohamed; Aouam, Tarik. (2021). Berth and quay crane allocation and scheduling with worker performance variability and yard truck deployment in container terminals. Transportation Research Part E: Logistics and Transportation Review, 154, Article 102449. [DOI: 10.1016/j.tre.2021.102449](https://doi.org/10.1016/j.tre.2021.102449)

```bibtex
@article{P0206,
  author = {Chargui, Kaoutar and Zouadi, Tarik and El Fallahi, Abdellah and Reghioui, Mohamed and Aouam, Tarik},
  title = {{Berth and quay crane allocation and scheduling with worker performance variability and yard truck deployment in container terminals}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2021},
  volume = {154},
  pages = {102449},
  doi = {10.1016/j.tre.2021.102449},
  url = {https://doi.org/10.1016/j.tre.2021.102449}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2021.102449) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2021.102449)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Single-file instance generation, solving and feasibility validation |
| [data_instances](data_instances/README.en.md) | Three small, four medium and three large instances with corresponding results |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

`generator.py` contains the instance construction, solver and feasibility validation code together with the required base data, and runs as a standalone file. Run `python generator.py --help` for scale, seed and output options. Install the third-party libraries used by the problem and configure a license for models using Gurobi.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
