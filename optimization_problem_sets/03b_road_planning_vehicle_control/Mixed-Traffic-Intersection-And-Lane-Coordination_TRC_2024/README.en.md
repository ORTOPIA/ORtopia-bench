# Signal timings and arrival lanes at a mixed-traffic intersection

**English** · [简体中文](README.md#chinese)

**P0190** · Road Planning and Vehicle Control

**Source paper:** Infrastructure-Assisted cooperative driving and intersection management in mixed traffic conditions

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0190 mathematical model, page 1 of 4](assets/mathematical_model_en/page-01.svg)

![P0190 mathematical model, page 2 of 4](assets/mathematical_model_en/page-02.svg)

![P0190 mathematical model, page 3 of 4](assets/mathematical_model_en/page-03.svg)

![P0190 mathematical model, page 4 of 4](assets/mathematical_model_en/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An intersection manager coordinates signal durations, stop-line arrival times, and adjacent-lane movements for connected automated and ordinary vehicles. Automated vehicles may receive lane-change instructions, while ordinary vehicles follow their observed behavior. Plans must respect the signal sequence, green-time limits, safe gaps, prohibited lane-change areas, vehicle acceleration capabilities, and queue discharge order. Competing vehicles cannot enter the same gap. The objective combines total vehicle delay with the number of lane changes; detailed speed trajectories are determined separately.
<!-- benchmark:scenario-summary:end -->


Two lanes share a signalized intersection, with 500,000, 500,001 or 500,002 vehicles per lane. The respective instances choose 1,000,000, 1,000,002 and 1,000,004 actual stop-line crossing times. Paired vehicles leave no merging gap. The shared signals, discharge headways, queues and dual-ring barriers constrain all traffic. One feasible signal plan leaves an independent quarter-second adjustment interval for each crossing.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Ying, Jun; Feng, Yiheng. (2024). Infrastructure-Assisted cooperative driving and intersection management in mixed traffic conditions. Transportation Research Part C: Emerging Technologies, 158, Article 104443. [DOI: 10.1016/j.trc.2023.104443](https://doi.org/10.1016/j.trc.2023.104443)

```bibtex
@article{P0190,
  author = {Ying, Jun and Feng, Yiheng},
  title = {{Infrastructure-Assisted cooperative driving and intersection management in mixed traffic conditions}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {158},
  pages = {104443},
  doi = {10.1016/j.trc.2023.104443},
  url = {https://doi.org/10.1016/j.trc.2023.104443}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2023.104443) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2023.104443)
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
