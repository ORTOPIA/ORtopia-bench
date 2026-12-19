# Hub Opening and Service-Specific Freight Allocation

**English** · [简体中文](README.md#chinese)

**P0063** · Warehousing, Logistics and Supply Chains

**Source paper:** Single Allocation Hub Location with Heterogeneous Economies of Scale

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0063 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A freight-network manager selects hub locations, assigns every origin or destination to one open hub, and chooses transportation service types between hubs. These assignments and services must connect the required shipments between origins and destinations. Limits apply to the outgoing volume assigned to each hub and to the volume carried by inter-hub services. The manager balances hub opening, node assignment, service activation, and volume-dependent transportation expenses to reduce the total cost of operating the network.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Large regional freight instances

The western and eastern candidates share a freight network. Each ordinary origin sends positive demand to both candidate sites, selects one collection hub, and can split its interhub freight between rail and road. All shipments use the same hub and lane capacities. Closing the eastern hub, moving an origin to a different hub, and changing a rail/road split yield different feasible plans. Periodic data encode each individual origin's freight and access charges.

| Case | Origins | Verified adjustable interhub service flows | Gurobi variables | Gurobi rows |
| --- | ---: | ---: | ---: | ---: |
| I001 | 250,002 | 1,000,000 | 2,500,028 | 1,750,022 |
| I002 | 250,003 | 1,000,004 | 2,500,038 | 1,750,029 |
| I003 | 250,004 | 1,000,008 | 2,500,048 | 1,750,036 |

Gurobi loads the complete original M1–M11 formulation, including hub self-assignments, diagonal flows and every service activation. Counts precede presolve. For each origin, M2, both sender balances M6 and one receiver balance M7 are linearly independent. This subset alone has 1,000,008 rows in I001. The action count covers ordinary origins' positive traffic to the opposite hub. Either hub can collect a given origin's freight and either service can carry a variable share of the cross-region shipment. To prove optimality, enumerate opening and cross-region service patterns, relax capacities to bound access and shipping costs for each, then verify the joint plan attaining the global lower bound.

Submit `hub_primal` and total cost `objective`. Its three arrays, `x[i,k]`, `z[s,k,l]` and `y[s,i,k,l]`, use row-major little-endian float64, followed by zlib compression and Base64. The `tools/solution_io.py` exporter also accepts original names such as `x_2_1`, `z_rail_0_1` and `y_road_2_1_0` when all coordinates are provided. From this problem directory, run `python generator.py --level large --regional-hubs --size 250002 --seed 20260631 --time-limit 3600 --out generated/I001` for I001. Increment the size and seed by one for each subsequent case.

## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Rostami, Borzou; Chitsaz, Masoud; Arslan, Okan; Laporte, Gilbert; Lodi, Andrea. (2022). Single Allocation Hub Location with Heterogeneous Economies of Scale. Operations Research, 70(2), 766–785. [DOI: 10.1287/opre.2021.2185](https://doi.org/10.1287/opre.2021.2185)

```bibtex
@article{P0063,
  author = {Rostami, Borzou and Chitsaz, Masoud and Arslan, Okan and Laporte, Gilbert and Lodi, Andrea},
  title = {{Single Allocation Hub Location with Heterogeneous Economies of Scale}},
  journal = {Operations Research},
  year = {2022},
  volume = {70},
  number = {2},
  pages = {766--785},
  doi = {10.1287/opre.2021.2185},
  url = {https://doi.org/10.1287/opre.2021.2185}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2021.2185) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2021.2185)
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
