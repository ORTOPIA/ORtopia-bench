# High-speed rail parcel capacity and assignment

**English** · [简体中文](README.md#chinese)

**P0195** · Aviation, Railways and Maritime Ports

Warehousing, Logistics and Supply Chains. Assign freight orders with different origins and destinations to train services while organizing rail freight capacity.

**Source paper:** An optimization model for express delivery with high-speed railway

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0195 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0195 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0195 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A high-speed rail parcel operator reserves train compartments and decides whether to run candidate freight trains before demand and spare passenger-train capacity are known. Once a scenario becomes clear, it allocates parcels among available services or rejects demand. Capacity limits apply to train categories, onboard loads along routes, and station handling. Reserved compartments replace the relevant unreserved spare capacity rather than supplementing it. The aim is to maximize expected net profit after delay penalties, rejected demand, reservations, and freight-service costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Zhen, Lu; Fan, Tianyi; Li, Haolin; Wang, Shuaian; Tan, Zheyi. (2023). An optimization model for express delivery with high-speed railway. Transportation Research Part E: Logistics and Transportation Review, 176, Article 103206. [DOI: 10.1016/j.tre.2023.103206](https://doi.org/10.1016/j.tre.2023.103206)

```bibtex
@article{P0195,
  author = {Zhen, Lu and Fan, Tianyi and Li, Haolin and Wang, Shuaian and Tan, Zheyi},
  title = {{An optimization model for express delivery with high-speed railway}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {176},
  pages = {103206},
  doi = {10.1016/j.tre.2023.103206},
  url = {https://doi.org/10.1016/j.tre.2023.103206}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2023.103206) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2023.103206)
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
