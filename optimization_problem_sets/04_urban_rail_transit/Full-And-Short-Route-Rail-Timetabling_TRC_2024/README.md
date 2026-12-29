# Full-length and short-turn train service planning

**English** · [简体中文](README.zh-CN.md)

**P0158** · Urban Rail Transit

**Source paper:** Robust optimization of train timetables with short-length and full-length services considering uncertain passenger volume and service choice behavior

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0158 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0158 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A rail operator schedules full-length and short-turn services in both directions, choosing departure times, service types, and rolling-stock connections. Demand varies by scenario: some passengers wait for a full-length train, while others accept a short-turn journey followed by a transfer, influenced by crowding. Queued and transferring passengers retain their destinations, and train capacity and rolling stock are limited. A common timetable balances undesirable loading levels, passenger backlogs, and the number of trainsets required.
<!-- benchmark:scenario-summary:end -->


In large instance I003, 82 demand scenarios share the timetable and rolling stock. Encode the common service plan and scenario-specific boarding allocations in `rail_boarding_plan`. The checker recomputes the expected cost using scenario probabilities.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Wang, Fangsheng; Wang, Pengling; Zhu, Zixuan; Xu, Ruihua; Pan, Hanchuan; Bešinović, Nikola. (2024). Robust optimization of train timetables with short-length and full-length services considering uncertain passenger volume and service choice behavior. Transportation Research Part C: Emerging Technologies, 169, Article 104855. [DOI: 10.1016/j.trc.2024.104855](https://doi.org/10.1016/j.trc.2024.104855)

```bibtex
@article{P0158,
  author = {Wang, Fangsheng and Wang, Pengling and Zhu, Zixuan and Xu, Ruihua and Pan, Hanchuan and Be{\v{s}}inovi{\'{c}}, Nikola},
  title = {{Robust optimization of train timetables with short-length and full-length services considering uncertain passenger volume and service choice behavior}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {169},
  pages = {104855},
  doi = {10.1016/j.trc.2024.104855},
  url = {https://doi.org/10.1016/j.trc.2024.104855}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2024.104855) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2024.104855)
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
