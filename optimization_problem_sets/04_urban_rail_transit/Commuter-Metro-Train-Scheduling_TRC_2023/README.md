# Train timetables and speed profiles for commuter and metro services

**English** · [简体中文](README.zh-CN.md)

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

![P0154 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0154 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0154 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

Large instance H001 has 315 train runs and 17 sections. Use the running times for each train and section in `runtime`. Choose the acceleration and braking transitions in integer seconds and enforce speed continuity, headways and both fixed- and moving-block safety rules.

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
| [generator.py](generator.py) | Instance generator |
| [data_instances](data_instances/) | Input data by tier and case ID |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

From this problem directory in the repository, run `python generator.py --help` to see the generation options. Published inputs are under `data_instances/` by tier and case ID. Use `solver_code/check_feasibility.py` to check a solution.


<!-- benchmark:standard-submission:start -->
Use the case-specific template under `solutions/<tier>/<case>/` when available. Otherwise, use [solution_template.json](solution_template.json) in the problem directory. Fill in the decisions. If the template includes `instance_sha256`, use the SHA-256 of the selected instance file. Remove the top-level `template` marker before submission.
<!-- benchmark:standard-submission:end -->
