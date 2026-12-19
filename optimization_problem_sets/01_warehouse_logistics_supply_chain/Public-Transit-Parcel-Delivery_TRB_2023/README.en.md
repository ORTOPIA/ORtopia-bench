# Selecting Transit Fleets, Lines and Stops for Parcel Delivery

**English** · [简体中文](README.md#chinese)

**P0279** · Warehousing, Logistics and Supply Chains

**Source paper:** Freight-on-Transit for urban last-mile deliveries: A strategic planning approach

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0279 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0279 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An urban logistics manager uses public-transit resources to carry parcels by choosing fleets, routes, loading and unloading stops, and commodity volumes. Each parcel travels along one route in the permitted stop order, using stops acceptable for its commodity. Fleet, route, and stop activation decisions must be consistent and respect budget and quantity limits. Route throughput and stop handling capacity further restrict shipments. The aim is to transport as many parcels as possible, allowing some demand to remain unserved without introducing transfers between routes.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Delle Donne, Diego; Alfandari, Laurent; Archetti, Claudia; Ljubić, Ivana. (2023). Freight-on-Transit for urban last-mile deliveries: A strategic planning approach. Transportation Research Part B: Methodological, 169, 53–81. [DOI: 10.1016/j.trb.2023.01.004](https://doi.org/10.1016/j.trb.2023.01.004)

```bibtex
@article{P0279,
  author = {Delle Donne, Diego and Alfandari, Laurent and Archetti, Claudia and Ljubi{\'{c}}, Ivana},
  title = {{Freight-on-Transit for urban last-mile deliveries: A strategic planning approach}},
  journal = {Transportation Research Part B: Methodological},
  year = {2023},
  volume = {169},
  pages = {53--81},
  doi = {10.1016/j.trb.2023.01.004},
  url = {https://doi.org/10.1016/j.trb.2023.01.004}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2023.01.004) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2023.01.004)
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
