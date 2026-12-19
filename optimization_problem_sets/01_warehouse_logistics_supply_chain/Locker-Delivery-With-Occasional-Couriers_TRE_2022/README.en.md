# Coordinating Locker Supply, Home Delivery and Occasional Couriers

**English** · [简体中文](README.md#chinese)

**P0331** · Warehousing, Logistics and Supply Chains

**Source paper:** 2-echelon lastmile delivery with lockers and occasional couriers

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0331 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0331 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A parcel operator coordinates depot-based home delivery, locker replenishment, locker-based local fleets, and occasional deliveries by collection customers. Each home-delivery customer receives exactly one service, and a collection customer may deliver at most one additional eligible order. Locker replenishment must cover personal collections, occasional deliveries, and local-fleet demand while respecting locker and fleet capacities. The objective minimizes travel by the three fleet types and compensation for occasional couriers. Collection locations and all orders are fixed for this single planning period.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

dos Santos, André Gustavo; Viana, Ana; Pedroso, João Pedro. (2022). 2-echelon lastmile delivery with lockers and occasional couriers. Transportation Research Part E: Logistics and Transportation Review, 162, Article 102714. [DOI: 10.1016/j.tre.2022.102714](https://doi.org/10.1016/j.tre.2022.102714)

```bibtex
@article{P0331,
  author = {dos Santos, Andr{\'{e}} Gustavo and Viana, Ana and Pedroso, Jo{\~{a}}o Pedro},
  title = {{2-echelon lastmile delivery with lockers and occasional couriers}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2022},
  volume = {162},
  pages = {102714},
  doi = {10.1016/j.tre.2022.102714},
  url = {https://doi.org/10.1016/j.tre.2022.102714}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2022.102714) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2022.102714)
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

Each large instance serves 126 customers through 63 lockers in one two-echelon delivery network. Each pair of pickup requests exceeds half a replenishment vehicle’s capacity, so a trip can serve at most one locker. Courier offers are sampled within the original fee range, with one offer per customer below the fleet’s minimum incoming arc cost. The resulting lower bound certifies the physical routes returned by the complete two-echelon model.
