# Train Platoon Scheduling with Fleet Reuse and Passenger Queues

**English** · [简体中文](README.md#chinese)

**P0151** · Urban Rail Transit

**Source paper:** A branch-and-cut algorithm for scheduling train platoons in urban rail networks

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0151 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0151 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A rail operator chooses train formation sizes and running times while managing a limited stock of vehicles through departures, returns, uncoupling, and recoupling. Trains sharing infrastructure must maintain safe sequencing, and departures may use only vehicles ready at the depot. Passengers arrive over time; those unable to board remain queued for later services, whose capacity is also limited. The operator coordinates train sizes and timings to reduce the passenger backlog remaining after successive services.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Chai, Simin; Yin, Jiateng; D’Ariano, Andrea; Liu, Ronghui; Yang, Lixing; Tang, Tao. (2024). A branch-and-cut algorithm for scheduling train platoons in urban rail networks. Transportation Research Part B: Methodological, 181, Article 102891. [DOI: 10.1016/j.trb.2024.102891](https://doi.org/10.1016/j.trb.2024.102891)

```bibtex
@article{P0151,
  author = {Chai, Simin and Yin, Jiateng and D'Ariano, Andrea and Liu, Ronghui and Yang, Lixing and Tang, Tao},
  title = {{A branch-and-cut algorithm for scheduling train platoons in urban rail networks}},
  journal = {Transportation Research Part B: Methodological},
  year = {2024},
  volume = {181},
  pages = {102891},
  doi = {10.1016/j.trb.2024.102891},
  url = {https://doi.org/10.1016/j.trb.2024.102891}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2024.102891) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2024.102891)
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

Each pair of opposing trains can choose its precedence on the shared track. Depot stocks admit either direction first and the order within each direction follows the source model. The three cases have at least 1,002,001, 1,022,121, 1,042,441 direct decision variables, respectively.

```bash
python generator.py --scale large --platoon-demand --balanced-fleet --size 48048 --seed 20261511 --time-limit 3600 --out generated/I001
```
