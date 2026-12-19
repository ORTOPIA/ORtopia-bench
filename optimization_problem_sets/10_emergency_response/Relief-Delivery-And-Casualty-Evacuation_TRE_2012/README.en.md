# Disaster-relief deliveries and casualty transportation

**English** · [简体中文](README.md#chinese)

**P0322** · Emergency Response

Warehousing, Logistics and Supply Chains. Allocate the quantities of supplies sent from supply locations to affected regions.

**Source paper:** A hierarchical clustering and routing procedure for large scale disaster relief logistics planning

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0322 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0322 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0322 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A relief coordination center jointly plans supply distribution and casualty transport over usable roads. It chooses shipment volumes, vehicle traversal counts, and where unavoidable shortages occur. Total supply and evacuation shortfalls are fixed by available stocks and hospital capacity, rather than freely increased to save travel. Demand-node flow balance, separate vehicle capacities for goods and casualties, hospital limits, and available departures constrain the plan. The objective minimizes total travel distance or cost while delivering the relief that the supplied resources can support.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Özdamar, Linet; Demir, Onur. (2012). A hierarchical clustering and routing procedure for large scale disaster relief logistics planning. Transportation Research Part E: Logistics and Transportation Review, 48(3), 591–602. [DOI: 10.1016/j.tre.2011.11.003](https://doi.org/10.1016/j.tre.2011.11.003)

```bibtex
@article{P0322,
  author = {{\"{O}}zdamar, Linet and Demir, Onur},
  title = {{A hierarchical clustering and routing procedure for large scale disaster relief logistics planning}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2012},
  volume = {48},
  number = {3},
  pages = {591--602},
  doi = {10.1016/j.tre.2011.11.003},
  url = {https://doi.org/10.1016/j.tre.2011.11.003}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2011.11.003) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2011.11.003)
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


The large tier shares one relief depot, one vehicle fleet and two receiving hospitals among all affected regions. Each region has one incoming supply road and two evacuation options. Hospital capacity can require vehicles to use the farther hospital. In legal_relief_arcs_v1 the three rows follow CD order for depot-to-district roads and district-to-hospital roads for each hospital. Nonroad goods and casualty variables are fixed to zero in the original formulation.
