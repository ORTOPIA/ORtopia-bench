# Electric Bus Trip Chains with Charging and Battery Wear

**English** · [简体中文](README.md#chinese)

**P0148** · Public Transit and Shared Mobility

Energy and Infrastructure. Coordinate vehicle or flight service plans with replenishment plans, choosing charging times, durations, or energy quantities.

**Source paper:** Electric bus charging scheduling on a bus network

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0148 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A bus operator assigns scheduled trips to depot-based electric vehicles of different types and plans charging between consecutive duties. Fleet availability is limited, connections must allow enough time for empty travel and charging, and battery levels must stay within their limits. Passenger service, charging, and connecting travel pass through different energy ranges and incur different battery-degradation costs. The operator seeks to complete every trip while minimizing vehicle deployment, electricity, and the associated battery-wear costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Zhou, Yu; Meng, Qiang; Ong, Ghim Ping; Wang, Hua. (2024). Electric bus charging scheduling on a bus network. Transportation Research Part C: Emerging Technologies, 161, Article 104553. [DOI: 10.1016/j.trc.2024.104553](https://doi.org/10.1016/j.trc.2024.104553)

```bibtex
@article{P0148,
  author = {Zhou, Yu and Meng, Qiang and Ong, Ghim Ping and Wang, Hua},
  title = {{Electric bus charging scheduling on a bus network}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {161},
  pages = {104553},
  doi = {10.1016/j.trc.2024.104553},
  url = {https://doi.org/10.1016/j.trc.2024.104553}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2024.104553) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2024.104553)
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

## Decisions and verification for large instances

Each morning and afternoon departure has its own start time. A bus can operate a single trip or match one early trip to any late trip, subject to the shared fleet limits for its depot and vehicle type. The generator prices duties using the original charge, state-of-charge and piecewise battery-degradation model, then uses Gurobi to assign duties to individual departures. Set the number of trips per wave with `--wave-departures`.
