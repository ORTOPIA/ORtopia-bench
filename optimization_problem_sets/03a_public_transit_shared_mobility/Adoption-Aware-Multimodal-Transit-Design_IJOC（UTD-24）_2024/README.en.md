# Multimodal Transit Network Design with Potential Rider Adoption

**English** · [简体中文](README.md#chinese)

**P0027** · Public Transit and Shared Mobility

**Source paper:** Path-Based Formulations for the Design of On-demand Multimodal Transit Systems with Adoption Awareness

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0027 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A transit operator designs a multimodal network by choosing hub-to-hub services and arranging journeys for existing and potential riders. Mandatory services must remain open, and each hub must balance its incoming and outgoing open services. Potential riders have candidate and reference journeys against which the network's travel expense is compared. The operator weighs service-opening costs, the travel burden of established demand, and the cost contributions of attractive candidate paths for latent demand. The objective is to minimize the combined expense under these network and adoption-related rules.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Guan, Hongzhao; Basciftci, Beste; Van Hentenryck, Pascal. (2024). Path-Based Formulations for the Design of On-demand Multimodal Transit Systems with Adoption Awareness. INFORMS Journal on Computing, 36(6), 1459–1480. [DOI: 10.1287/ijoc.2023.0014](https://doi.org/10.1287/ijoc.2023.0014)

```bibtex
@article{P0027,
  author = {Guan, Hongzhao and Basciftci, Beste and Van Hentenryck, Pascal},
  title = {{Path-Based Formulations for the Design of On-demand Multimodal Transit Systems with Adoption Awareness}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {6},
  pages = {1459--1480},
  doi = {10.1287/ijoc.2023.0014},
  url = {https://doi.org/10.1287/ijoc.2023.0014}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2023.0014) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2023.0014)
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
