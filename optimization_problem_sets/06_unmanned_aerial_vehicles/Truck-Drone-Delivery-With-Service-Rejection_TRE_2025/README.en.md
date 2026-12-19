# Collaborative Deliveries with One Drone per Truck under Fixed Demand

**English** · [简体中文](README.md#chinese)

**P0145** · Unmanned Aerial Vehicles

Warehousing, Logistics and Supply Chains. Coordinate truck delivery routes or stops with the customers and flight tasks assigned to drones.

**Source paper:** Multi-agent deep reinforcement learning-based truck-drone collaborative routing with dynamic emergency response

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0145 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0145 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery operator serves currently known customers using trucks that each carry one drone. Decisions assign deliveries to trucks or drones and determine truck routes and drone launch and recovery points. Flights must respect payload, endurance, and customer eligibility, and a drone cannot undertake overlapping missions. Truck carrying capacity also limits assignments. Late deliveries and unserved customers incur penalties, so the operator balances truck travel, drone flight, lateness, and rejection costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Peng, Wenhao; Wang, Dujuan; Yin, Yunqiang; Cheng, T.C.E. (2025). Multi-agent deep reinforcement learning-based truck-drone collaborative routing with dynamic emergency response. Transportation Research Part E: Logistics and Transportation Review, 195, Article 103974. [DOI: 10.1016/j.tre.2025.103974](https://doi.org/10.1016/j.tre.2025.103974)

```bibtex
@article{P0145,
  author = {Peng, Wenhao and Wang, Dujuan and Yin, Yunqiang and Cheng, T.C.E.},
  title = {{Multi-agent deep reinforcement learning-based truck-drone collaborative routing with dynamic emergency response}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2025},
  volume = {195},
  pages = {103974},
  doi = {10.1016/j.tre.2025.103974},
  url = {https://doi.org/10.1016/j.tre.2025.103974}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2025.103974) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2025.103974)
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
