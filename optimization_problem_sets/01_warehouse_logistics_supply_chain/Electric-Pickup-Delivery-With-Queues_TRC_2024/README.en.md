# Electric Vehicle Pickup and Delivery with Shared-Station Queues

**English** · [简体中文](README.md#chinese)

**P0011** · Warehousing, Logistics and Supply Chains

**Source paper:** Pickup and delivery problem with electric vehicles and time windows considering queues

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0011 mathematical model, page 1 of 4](assets/mathematical_model_en/page-01.svg)

![P0011 mathematical model, page 2 of 4](assets/mathematical_model_en/page-02.svg)

![P0011 mathematical model, page 3 of 4](assets/mathematical_model_en/page-03.svg)

![P0011 mathematical model, page 4 of 4](assets/mathematical_model_en/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An electric vehicle operator assigns vehicles, visit sequences, and charging times to a collection of pickup and delivery requests. Each request must be collected and delivered by the same vehicle. Load capacity, battery capacity, service windows, travel time, and charging time constrain the plan. Operations sharing a customer site or charging station must also be sequenced according to arrival order so that service does not overlap. The operator coordinates routes with these queues and seeks the best balance between total driving distance and waiting time while completing every request.
<!-- benchmark:scenario-summary:end -->


One electric vehicle picks up and delivers along a common corridor. The order of service can change between customers. The solver checks the entire route against battery, charging and time-window requirements. The direct decision counts for I001, I002 and I003 are at least 1,034,797, 1,038,870 and 1,042,951, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Zhou, Saiqi; Zhang, Dezhi; Yuan, Wen; Wang, Zhenjie; Zhou, Likun; Bell, Michael G.H. (2024). Pickup and delivery problem with electric vehicles and time windows considering queues. Transportation Research Part C: Emerging Technologies, 167, Article 104829. [DOI: 10.1016/j.trc.2024.104829](https://doi.org/10.1016/j.trc.2024.104829)

```bibtex
@article{P0011,
  author = {Zhou, Saiqi and Zhang, Dezhi and Yuan, Wen and Wang, Zhenjie and Zhou, Likun and Bell, Michael G.H.},
  title = {{Pickup and delivery problem with electric vehicles and time windows considering queues}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {167},
  pages = {104829},
  doi = {10.1016/j.trc.2024.104829},
  url = {https://doi.org/10.1016/j.trc.2024.104829}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2024.104829) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2024.104829)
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
