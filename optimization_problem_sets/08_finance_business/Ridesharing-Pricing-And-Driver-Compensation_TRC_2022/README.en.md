# Twelve-hour regional ride-sharing prices and driver pay

**English** · [简体中文](README.md#chinese)

**P0115** · Finance and Business

**Source paper:** Reinforcement learning for ridesharing: An extended survey

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0115 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A ridesharing provider chooses passenger prices and driver payments hour by hour over a twelve-hour operating period, responding to regional demand and vehicle availability. Each permitted combination has a supplied immediate net revenue and probabilities for the next operating state. Later decisions may adapt to the newly observed conditions. Using the predefined price and payment menu, the provider balances present earnings against future supply–demand changes to maximize expected discounted net revenue across the given operating scenario.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Qin, Zhiwei (Tony); Zhu, Hongtu; Ye, Jieping. (2022). Reinforcement learning for ridesharing: An extended survey. Transportation Research Part C: Emerging Technologies, 144, Article 103852. [DOI: 10.1016/j.trc.2022.103852](https://doi.org/10.1016/j.trc.2022.103852)

```bibtex
@article{P0115,
  author = {Qin, Zhiwei (Tony) and Zhu, Hongtu and Ye, Jieping},
  title = {{Reinforcement learning for ridesharing: An extended survey}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2022},
  volume = {144},
  pages = {103852},
  doi = {10.1016/j.trc.2022.103852},
  url = {https://doi.org/10.1016/j.trc.2022.103852}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2022.103852) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2022.103852)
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

## Large instances with a shared driver-trip reserve

The original twelve-hour model has nine supply/demand regimes per hour and 216 joint fare and wage quotes for three service areas. It has 23,328 pricing policy probabilities and 109 state values. The large cases are marked `coupled_extension`. Premium-pay bookings across the three areas use one reserve. Each decision debits the ceiling of the total expected premium trips across the areas, with the unused balance carried to the next hour. The original market transitions, driver supply, passenger demand and quoted rewards are preserved. The platform observes the opening balance and chooses a distribution of quotes at each subsequent state.

| Instance | Maximum opening reserve | Adjustable policy probabilities π | Independent probability directions | Bellman columns × rows | Occupation LP columns × rows |
| --- | ---: | ---: | ---: | ---: | ---: |
| I001 | 348 | 7,330,118 | 7,292,426 | 1,112,829 × 2,163,019 | 1,838,746 × 37,692 |
| I002 | 354 | 7,443,262 | 7,404,922 | 1,129,110 × 2,194,662 | 1,867,260 × 38,340 |
| I003 | 360 | 7,683,059 | 7,644,071 | 1,150,340 × 2,236,955 | 1,927,665 × 38,988 |

The original policy-evaluation formulation contains the probability of every affordable quote, one value per operating state and a terminal value. Its rows are the two policy normalization and evaluation equations per operating state plus one terminal equation. Its separate dimensions are 7,367,811 columns and 75,385 equalities, 7,481,603 columns and 76,681 equalities, 7,722,048 columns and 77,977 equalities.

The direct choices are the probabilities π of affordable quotes at reachable market states, with a unit-sum constraint per state. Forward support propagation starts from the opening distribution. Occupation-flow replay and backward policy evaluation both recover the market return. The Bellman variables are state values and expected continuation returns. Each physically distinguishable successor market and trip-balance distribution receives one expectation equation; terminal rewards enter the quote comparison directly. The table gives each independently solved Gurobi LP’s presolve input counts. Dynamic programming supplies an initial set of actual occupation columns and Bellman quote rows. Full action pricing and full separation check all affordable quotes after optimization.

Run `python generator.py --scale large --size 9 --reserve-trips 348 --seed 20261122 --time-limit 3600 --out generated/I001` in this directory. I002 and I003 use 354 and 360 trips, with seeds 20261123 and 20261124. The older six-trip accounting is reproducible using `--reserve-blocks`.

## Submitting a randomized pricing policy

For a large instance, each state in `decisions.policy_action_index` accepts an action index, a probability vector in the input action order, or a sparse probability map. For example, `{"0": 0.25, "8": 0.75}` assigns 25% to action 0 and 75% to action 8. Supply every operating state and reserve balance. Probabilities must sum to one and every action with positive probability must be affordable at that balance. The checker recomputes the state values and expected initial return.
