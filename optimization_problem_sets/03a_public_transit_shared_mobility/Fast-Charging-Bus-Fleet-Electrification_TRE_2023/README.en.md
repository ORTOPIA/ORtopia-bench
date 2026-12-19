# Bus Fleet and Fast-Charging Infrastructure Design

**English** · [简体中文](README.md#chinese)

**P0159** · Public Transit and Shared Mobility

Energy and Infrastructure. Plan bus charging infrastructure by choosing charger equipment, quantities, or locations.

**Source paper:** Designing fast-charge urban electric bus services: An Integer Linear Programming model

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0159 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0159 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A transport authority plans bus electrification together with fast-charging infrastructure. It decides which vehicles to purchase or retain, which charging technologies to use, and where to add charging points, plugs, and power connections. The plan must respect passenger capacity and service-frequency requirements as well as technology compatibility, site limits, power availability, and capital and operating budgets. Its overall assessment rewards electric-bus service while limiting retained conventional capacity and new infrastructure requirements.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Battaïa, Olga; Dolgui, Alexandre; Guschinsky, Nikolai; Kovalyov, Mikhail Y. (2023). Designing fast-charge urban electric bus services: An Integer Linear Programming model. Transportation Research Part E: Logistics and Transportation Review, 171, Article 103065. [DOI: 10.1016/j.tre.2023.103065](https://doi.org/10.1016/j.tre.2023.103065)

```bibtex
@article{P0159,
  author = {Batta{\"{\i}}a, Olga and Dolgui, Alexandre and Guschinsky, Nikolai and Kovalyov, Mikhail Y.},
  title = {{Designing fast-charge urban electric bus services: An Integer Linear Programming model}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {171},
  pages = {103065},
  doi = {10.1016/j.tre.2023.103065},
  url = {https://doi.org/10.1016/j.tre.2023.103065}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2023.103065) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2023.103065)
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

## Million-variable large instances

Four bus routes share infrastructure budgets and substations. Route three chooses among charging patterns that all include a compulsory site. The three cases have at least 1,048,576, 2,097,152, 4,194,304 direct decision variables, respectively.

```bash
python generator.py --scale large --charging-options --size 20 --seed 20261591 --time-limit 3600 --out generated/I001
```
