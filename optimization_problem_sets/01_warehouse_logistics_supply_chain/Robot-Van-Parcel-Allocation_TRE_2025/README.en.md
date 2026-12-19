# Allocating Parcel Deliveries to Trucks and Local Robots

**English** · [简体中文](README.md#chinese)

**P0347** · Warehousing, Logistics and Supply Chains

**Source paper:** Towards a new last-mile delivery system: Cost and energy-optimized robot and van allocation

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0347 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery operator assigns parcels either to direct truck delivery or to robots serving their designated areas, while choosing how many robots and trucks to activate. Oversized or overweight parcels require trucks. Robots cannot work outside their areas and must respect parcel-count limits and maximum separation between jointly assigned parcels. Trucks support both direct deliveries and robot replenishment. The objective minimizes delivery, equipment activation, and replenishment costs. The allocation jointly determines delivery modes and equipment requirements for the given distribution of parcels.
<!-- benchmark:scenario-summary:end -->

For large cases, parcel-to-parcel distances are absolute differences of the positions in `package_positions`. The sparse Gurobi model keeps every permitted parcel–robot assignment and the two zones share truck capacity. Each robot carries at most two parcels. Matching compatible parcels in position order provides an independent cost bound. Results report both the native Gurobi status and the optimality certificate. Install NumPy, SciPy and gurobipy to solve the large cases.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Klar, Robert; Arvidsson, Niklas; Rudmark, Daniel. (2025). Towards a new last-mile delivery system: Cost and energy-optimized robot and van allocation. Transportation Research Part E: Logistics and Transportation Review, 204, Article 104392. [DOI: 10.1016/j.tre.2025.104392](https://doi.org/10.1016/j.tre.2025.104392)

```bibtex
@article{P0347,
  author = {Klar, Robert and Arvidsson, Niklas and Rudmark, Daniel},
  title = {{Towards a new last-mile delivery system: Cost and energy-optimized robot and van allocation}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2025},
  volume = {204},
  pages = {104392},
  doi = {10.1016/j.tre.2025.104392},
  url = {https://doi.org/10.1016/j.tre.2025.104392}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2025.104392) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2025.104392)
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
