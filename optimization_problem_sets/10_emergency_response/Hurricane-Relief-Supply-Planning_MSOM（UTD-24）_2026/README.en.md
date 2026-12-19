# Hurricane Relief Production, Distribution, and Contingency Planning

**English** · [简体中文](README.md#chinese)

**P0009** · Emergency Response

Warehousing, Logistics and Supply Chains. Allocate the quantities of supplies sent from supply locations to affected regions.
Industrial Production and Scheduling. Choose production quantities at each center for each stage of the disaster.

**Source paper:** Markov Chain-Based Policies for Multistage Stochastic Integer Linear Programming with an Application to Disaster Relief Logistics

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0009 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0009 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A relief agency produces supplies at distribution centers and ships them to shelters as hurricane conditions evolve. It adapts production, shipments, and inventory to the history observed so far and may activate a contingency option that increases capacity in later stages. Once activated, that option persists, repeatedly adding capacity and incurring charges; it does not increase capacity immediately. Available stock and production capacity constrain operations, while unmet shelter demand carries a penalty. The agency seeks the lowest expected total of operating, inventory, shortage, and contingency costs across possible hurricane developments.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Castro, Margarita; Bodur, Merve; Song, Yongjia. (2026). Markov Chain–Based Policies for Multistage Stochastic Integer Linear Programming with an Application to Disaster Relief Logistics. Manufacturing & Service Operations Management, 28(3), 956–974. [DOI: 10.1287/msom.2023.0658](https://doi.org/10.1287/msom.2023.0658)

```bibtex
@article{P0009,
  author = {Castro, Margarita and Bodur, Merve and Song, Yongjia},
  title = {{Markov Chain--Based Policies for Multistage Stochastic Integer Linear Programming with an Application to Disaster Relief Logistics}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2026},
  volume = {28},
  number = {3},
  pages = {956--974},
  doi = {10.1287/msom.2023.0658},
  url = {https://doi.org/10.1287/msom.2023.0658}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2023.0658) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2023.0658)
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
