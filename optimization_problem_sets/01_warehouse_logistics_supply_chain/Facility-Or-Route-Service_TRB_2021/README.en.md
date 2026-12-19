# Choosing Facility Capacity, Direct Service and Delivery Routes

**English** · [简体中文](README.md#chinese)

**P0414** · Warehousing, Logistics and Supply Chains

**Source paper:** The location-or-routing problem

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0414 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0414 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A service planner combines candidate facilities with supplied feasible delivery paths so that every customer receives exactly one service. Customers may be served directly by an eligible facility or by a selected delivery path. The planner chooses facility quantities, paths, direct assignments, and vehicle departures. Facility capacity must cover both directly assigned demand and demand on paths departing from it. The objective minimizes weighted facility costs, path travel costs, and direct-service distances while satisfying coverage and vehicle requirements.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Arslan, Okan. (2021). The location-or-routing problem. Transportation Research Part B: Methodological, 147, 1–21. [DOI: 10.1016/j.trb.2021.02.010](https://doi.org/10.1016/j.trb.2021.02.010)

```bibtex
@article{P0414,
  author = {Arslan, Okan},
  title = {{The location-or-routing problem}},
  journal = {Transportation Research Part B: Methodological},
  year = {2021},
  volume = {147},
  pages = {1--21},
  doi = {10.1016/j.trb.2021.02.010},
  url = {https://doi.org/10.1016/j.trb.2021.02.010}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2021.02.010) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2021.02.010) · [www.sciencedirect.com](https://www.sciencedirect.com/science/article/pii/S0191261521000394) · [www.sciencedirect.com](https://www.sciencedirect.com/journal/transportation-research-part-b-methodological/vol/147/suppl/C)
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

Every facility can directly serve every customer. Exchanging the customers of any two facilities preserves coverage and both capacities. Vehicle payload limits each feasible tour to one customer. The three cases have at least 1,000,000, 1,002,001, 1,004,004 direct decision variables, respectively.

```bash
python generator.py --scale large --service-market --size 1000 --seed 20264141 --time-limit 3600 --out generated/I001
```
