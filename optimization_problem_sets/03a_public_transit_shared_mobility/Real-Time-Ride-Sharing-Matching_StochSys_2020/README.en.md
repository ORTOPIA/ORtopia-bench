# Real-Time Ride-Hailing Recommendations with Unrevealed Passenger Patience

**English** · [简体中文](README.md#chinese)

**P0019** · Public Transit and Shared Mobility

**Source paper:** Dynamic Matching for Real-time Ridesharing

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0019 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0019 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A ride-hailing platform must recommend an available driver type whenever a passenger arrives, or make no recommendation. Drivers and passengers arrive unpredictably, idle drivers may leave, and a passenger's tolerance for pickup delay is not yet known when the recommendation is made. A match succeeds only if that tolerance covers the pickup time. Decisions can use current availability and previously observed arrivals, matches, and patience information, but not future events. The aim is to increase the weighted number of successful matches on each realized operating history.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Özkan, Erhun; Ward, Amy R. (2020). Dynamic Matching for Real-Time Ride Sharing. Stochastic Systems, 10(1), 29–70. [DOI: 10.1287/stsy.2019.0037](https://doi.org/10.1287/stsy.2019.0037)

```bibtex
@article{P0019,
  author = {{\"{O}}zkan, Erhun and Ward, Amy R.},
  title = {{Dynamic Matching for Real-Time Ride Sharing}},
  journal = {Stochastic Systems},
  year = {2020},
  volume = {10},
  number = {1},
  pages = {29--70},
  doi = {10.1287/stsy.2019.0037},
  url = {https://doi.org/10.1287/stsy.2019.0037}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/stsy.2019.0037) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/stsy.2019.0037) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/stsy.2019.0037) · [INFORMS publisher](https://pubsonline.informs.org/toc/stsy/10/1) · [voices.uchicago.edu](https://voices.uchicago.edu/amyward/publications/) · [www.lib.uchicago.edu](https://www.lib.uchicago.edu/research/help/bibliographies/busfac/Ward/)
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
