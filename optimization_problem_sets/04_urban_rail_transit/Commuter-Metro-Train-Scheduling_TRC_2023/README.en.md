# Train timetables and speed profiles for commuter and metro services

**English** · [简体中文](README.md#chinese)

**P0154** · Urban Rail Transit

**Source paper:** Train schedule optimization for commuter-metro networks

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0154 mathematical model, page 1 of 4](assets/mathematical_model_en/page-01.svg)

![P0154 mathematical model, page 2 of 4](assets/mathematical_model_en/page-02.svg)

![P0154 mathematical model, page 3 of 4](assets/mathematical_model_en/page-03.svg)

![P0154 mathematical model, page 4 of 4](assets/mathematical_model_en/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

The original bidirectional ten-station corridor runs 27,800, 27,802 or 27,804 successive services per direction. Each actual train can change both its acceleration and braking switch times on each section. The original constructive method selects safe headways and three-phase speed trajectories. Integer phase times, motion and distance equations, ordering and fixed/moving block safety are checked. Common section running times allow an exact search for the most restrictive overlapping train for each follower. Submissions accept ordinary numeric arrays and shape-tagged compressed little-endian float64 arrays.

A rail operator coordinates ordinary and through trains on commuter-rail and metro services that share parts of their infrastructure. It chooses departure sequencing, timing, and speed profiles while respecting prescribed section running times, speed limits, and acceleration and braking capabilities. Shared sections require safe separation, with additional braking-based checks where operations overlap under the relevant signaling conditions. The objective is to minimize the sum of the times at which all trains reach their destinations.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Chai, Simin; Yin, Jiateng; D’Ariano, Andrea; Samà, Marcella; Tang, Tao. (2023). Train schedule optimization for commuter-metro networks. Transportation Research Part C: Emerging Technologies, 155, Article 104278. [DOI: 10.1016/j.trc.2023.104278](https://doi.org/10.1016/j.trc.2023.104278)

```bibtex
@article{P0154,
  author = {Chai, Simin and Yin, Jiateng and D'Ariano, Andrea and Sam{\`{a}}, Marcella and Tang, Tao},
  title = {{Train schedule optimization for commuter-metro networks}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2023},
  volume = {155},
  pages = {104278},
  doi = {10.1016/j.trc.2023.104278},
  url = {https://doi.org/10.1016/j.trc.2023.104278}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2023.104278) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2023.104278)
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
