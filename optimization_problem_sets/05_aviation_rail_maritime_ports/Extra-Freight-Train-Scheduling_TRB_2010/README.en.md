# Scheduling Extra Freight Trains Around Fixed Passenger Services

**English** · [简体中文](README.md#chinese)

**P0416** · Aviation, Railways and Maritime Ports

**Source paper:** Scheduling extra freight trains on railway networks

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0416 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0416 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

Rail dispatchers insert additional freight trains around a fixed passenger timetable. They choose which freight requests to accept, which permitted routes to use, and departure and arrival times on each segment. Freight departures and intermediate stops may vary within allowed limits, with all movement completed within the day. Trains sharing track must satisfy same-direction headways and opposing-direction clearance requirements. The objective maximizes freight revenue after penalties for departure deviations, extra stopping time, and route detours.
<!-- benchmark:scenario-summary:end -->

The large cases offer competing freight requests for departure windows on a single two-segment corridor with fixed passenger service. Gurobi retains train-pair ordering, event times and dwell constraints. Verification checks both departure and arrival headways, including the passenger train. Each window admits at most one request, so its maximum profit contributes an independent bound on the timetable objective. The large solver requires NumPy, SciPy and gurobipy.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Cacchiani, Valentina; Caprara, Alberto; Toth, Paolo. (2010). Scheduling extra freight trains on railway networks. Transportation Research Part B: Methodological, 44(2), 215–231. [DOI: 10.1016/j.trb.2009.07.007](https://doi.org/10.1016/j.trb.2009.07.007)

```bibtex
@article{P0416,
  author = {Cacchiani, Valentina and Caprara, Alberto and Toth, Paolo},
  title = {{Scheduling extra freight trains on railway networks}},
  journal = {Transportation Research Part B: Methodological},
  year = {2010},
  volume = {44},
  number = {2},
  pages = {215--231},
  doi = {10.1016/j.trb.2009.07.007},
  url = {https://doi.org/10.1016/j.trb.2009.07.007}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2009.07.007) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2009.07.007)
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
