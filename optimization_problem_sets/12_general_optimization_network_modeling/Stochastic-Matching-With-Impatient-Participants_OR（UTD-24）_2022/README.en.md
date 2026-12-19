# Long-run matching of impatient arrivals

**English** · [简体中文](README.md#chinese)

**P0059** · General Optimization and Network Modeling

**Source paper:** Dynamic Stochastic Matching Under Limited Time

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0059 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0059 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A matching service receives participants of different types over time. Arrivals are uncertain, and people may leave when their patience runs out. After each arrival or departure, the service decides whom to match immediately and whom to leave waiting for a future opportunity. Matches within or across types can have different rewards. Using only observed information and currently available participants, the service balances better future matches against the risk of losing waiting people, aiming to improve long-run reward per unit of time.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Aouad, Ali; Sarıtaç, Ömer. (2022). Dynamic Stochastic Matching Under Limited Time. Operations Research, 70(4), 2349–2383. [DOI: 10.1287/opre.2022.2293](https://doi.org/10.1287/opre.2022.2293)

```bibtex
@article{P0059,
  author = {Aouad, Ali and Sar{\i}ta{\c{c}}, {\"{O}}mer},
  title = {{Dynamic Stochastic Matching Under Limited Time}},
  journal = {Operations Research},
  year = {2022},
  volume = {70},
  number = {4},
  pages = {2349--2383},
  doi = {10.1287/opre.2022.2293},
  url = {https://doi.org/10.1287/opre.2022.2293}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2022.2293) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2022.2293) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.2022.2293) · [www.omersaritac.com](https://www.omersaritac.com/) · [ink.library.smu.edu.sg](https://ink.library.smu.edu.sg/lkcsb_research/7606/) · [smusg.elsevierpure.com](https://smusg.elsevierpure.com/en/publications/dynamic-stochastic-matching-under-limited-time/)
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

The three large instances have 1,000,000, 1,000,002 and 1,000,004 participant types. Each type earns a same-type matching reward and shares positive cross-type rewards with its two neighbors on one cycle. Other type pairs can be completed with zero reward as in the original model. There is a positive-probability arrival history with one person of every type. Every cycle edge is selectable at this state, and choosing both edges incident to one type would use the same person twice. HiGHS loads one integer column and one necessary participant-capacity row per type before presolve. Each column has two nonzeros. These counts exclude unavailable same-type pairs and zero-reward completion edges.

The original bias function certifies the optimum over the infinite horizon. A submission gives `ring_policy` and `objective_value`. A policy can wait throughout, or first make all same-type matches and then match remaining singletons of selected disjoint type pairs. Cross matches may be given by edge indices, a residue class, a bitset or a list of type pairs. The checker enforces participant capacity and computes the submitted policy’s average reward from the stationary probabilities of each pair. For example, `{"same_type":"pair_all","cross_edges":{"encoding":"residue","period":2,"offset":1}}` enables every odd-numbered cycle edge. The generated `stage_model_check.json` reports the actual HiGHS matrix dimensions.

```bash
python ../../../tools/run_timed_instance.py -- python generator.py --scale large --type-ring --types 1000000 --seed 20265901 --time-limit 3600 --out generated/I001
```
