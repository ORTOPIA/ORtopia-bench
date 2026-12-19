# Placing Quantum Bits While Accounting for Noise

**English** · [简体中文](README.md#chinese)

**P0049** · Information and Quantum Technology

**Source paper:** Optimized Noise Suppression for Quantum Circuits

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0049 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0049 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A quantum computing operator assigns the logical qubits of a layered circuit to physical hardware and chooses directed connections for two-qubit gates. Each hardware qubit can host at most one logical qubit, and every layer uses the same set of physical qubits. Gate endpoints must match the assigned positions and the direction of a real hardware connection. Noise varies across qubits and connections, while nearby occupied qubits can suffer crosstalk. Using the supplied measurements, the operator balances movement distance between layers against gate, readout, and crosstalk noise to reduce the combined cost.
<!-- benchmark:scenario-summary:end -->


A single circuit spans 62,500, 62,501 or 62,502 consecutive layers. Each of four logical qubits can use at least four physical sites on each layer, giving 1,000,000, 1,000,016 and 1,000,032 selectable placement variables. A 120-state dynamic program optimizes gate noise, spectator effects and migration across the full circuit. Gurobi checks the original model on blocks with fixed globally optimized endpoints. The checker verifies placements, gates, migration costs and occupied hardware throughout.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Wagner, Friedrich; Egger, Daniel J.; Liers, Frauke. (2025). Optimized Noise Suppression for Quantum Circuits. INFORMS Journal on Computing, 37(1), 22–41. [DOI: 10.1287/ijoc.2024.0551](https://doi.org/10.1287/ijoc.2024.0551)

```bibtex
@article{P0049,
  author = {Wagner, Friedrich and Egger, Daniel J. and Liers, Frauke},
  title = {{Optimized Noise Suppression for Quantum Circuits}},
  journal = {INFORMS Journal on Computing},
  year = {2025},
  volume = {37},
  number = {1},
  pages = {22--41},
  doi = {10.1287/ijoc.2024.0551},
  url = {https://doi.org/10.1287/ijoc.2024.0551}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2024.0551) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2024.0551)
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
