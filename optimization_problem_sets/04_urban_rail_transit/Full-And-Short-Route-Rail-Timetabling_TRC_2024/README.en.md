# Full-length and short-turn train service planning

**English** · [简体中文](README.md#chinese)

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


The 80, 81 and 82 peak-demand realizations share a 26-station corridor, 48 services and one fleet. On a feasible through-service timetable, 1,236,320, 1,251,774 and 1,267,228 OD/class boarding quantities have room to exchange passengers with another destination at the same service and stop. The solver searches common departures and short turns, matches rolling stock, and assigns onboard capacity under each realization. Submitted allocations can override all three destination-class vectors at any event. Replay checks demand, transfers, compulsory boarding at available capacity and corridor-wide conservation.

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
| [generator.py](generator.py) | Single-file instance generation, solving and feasibility validation |
| [data_instances](data_instances/README.en.md) | Three small, four medium and three large instances with corresponding results |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

`generator.py` contains the instance construction, solver and feasibility validation code together with the required base data, and runs as a standalone file. Run `python generator.py --help` for scale, seed and output options. Install the third-party libraries used by the problem and configure a license for models using Gurobi.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
