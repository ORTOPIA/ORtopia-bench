# Multimodal Freight Frequencies, Prices and Shipper Choices

**English** · [简体中文](README.md#chinese)

**P0028** · Warehousing, Logistics and Supply Chains

Finance and Business. Set freight-service prices and evaluate shippers’ choices.

**Source paper:** Integrated multimodal freight service network design and pricing with a competing service integrator and heterogeneous shipper classes

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0028 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0028 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A multimodal freight operator chooses monthly departure frequencies and prices the transport paths offered to shippers. Shipper classes value time and reliability differently and may use a competitor or decline service. Frequencies determine capacity and waiting on non-truck links, selected paths must meet delivery deadlines, and shipment volumes cannot exceed available capacity. Demand may be split among eligible choices. The operator coordinates prices, frequencies, and freight allocation to maximize net profit after transport, departure, waiting, and unused-capacity costs.
<!-- benchmark:scenario-summary:end -->


The large cases contain 580,000, 580,001 and 580,002 bookings sharing one monthly sea, rail and road network with common frequencies and capacities. Sixteen shipment classes have 28 deadline-feasible route options. The carrier can quote each eligible booking–route pair individually, giving 1,015,000, 1,015,002 and 1,015,004 prices. Gurobi optimizes the original class quantities and service frequencies. Shipment quantities lift the solution to individual bookings, and the checker evaluates their original constraints. Alternative solutions exercise both external delivery of every booking and actual carrier sales on each route class.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Wang, Zhenjie; Zhang, Dezhi; Tavasszy, Lóránt; Fazi, Stefano. (2023). Integrated multimodal freight service network design and pricing with a competing service integrator and heterogeneous shipper classes. Transportation Research Part E: Logistics and Transportation Review, 179, Article 103290. [DOI: 10.1016/j.tre.2023.103290](https://doi.org/10.1016/j.tre.2023.103290)

```bibtex
@article{P0028,
  author = {Wang, Zhenjie and Zhang, Dezhi and Tavasszy, L{\'{o}}r{\'{a}}nt and Fazi, Stefano},
  title = {{Integrated multimodal freight service network design and pricing with a competing service integrator and heterogeneous shipper classes}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {179},
  pages = {103290},
  doi = {10.1016/j.tre.2023.103290},
  url = {https://doi.org/10.1016/j.tre.2023.103290}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2023.103290) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2023.103290)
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
