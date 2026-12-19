# Vehicle Route Selection and Partial Delivery Planning Problem

**English** · [简体中文](README.md#chinese)

**P0462** · Warehousing, Logistics and Supply Chains

**Source paper:** Fair Stochastic Vehicle Routing with Partial Deliveries

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Routes meeting the collective-fill-rate threshold are selected before demand is revealed. Limited stock is then allocated as customers are visited; partial deliveries are allowed and each customer belongs to exactly one route.

Counts in the illustration are schematic and do not represent a solved instance.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 2 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 2 pages](assets/mathematical_model/page-02.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A fleet of identical vehicles leaves a depot to distribute limited stock. The routes are chosen in advance, but each customer’s actual demand is revealed only upon arrival, so partial deliveries are allowed. Every route must meet a collective fill-rate requirement. The dispatcher selects complete depot-to-depot routes that visit each customer exactly once and minimize total transportation cost.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Kinable, Joris; Sluijk, Natasja; Gendreau, Michel; Rei, Walter; Van Woensel, Tom. (2026). Fair Stochastic Vehicle Routing with Partial Deliveries. Transportation Science, 60(2), 264–283. [DOI: 10.1287/trsc.2024.0556](https://doi.org/10.1287/trsc.2024.0556)

```bibtex
@article{P0462,
  author = {Kinable, Joris and Sluijk, Natasja and Gendreau, Michel and Rei, Walter and Van Woensel, Tom},
  title = {{Fair Stochastic Vehicle Routing with Partial Deliveries}},
  journal = {Transportation Science},
  year = {2026},
  volume = {60},
  number = {2},
  pages = {264--283},
  doi = {10.1287/trsc.2024.0556},
  url = {https://doi.org/10.1287/trsc.2024.0556}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/trsc.2024.0556) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/trsc.2024.0556) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/trsc.2024.0556) · [Paper PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Complete selected model and source qualifications |
| [generator.py](generator.py) | Standalone instance construction, solving and checking |
| [data_instances/README.en.md](data_instances/README.en.md) | Three small, four medium and three large instances, with results |
| [problem_description/with_symbols](problem_description/with_symbols) | Chinese and English symbolic descriptions |
| [problem_description/without_symbols](problem_description/without_symbols) | Chinese and English plain-language descriptions |
| [solver_code](solver_code) | Solver, mathematical checker and source manifest |

## Selected model and input scope

Small instances I001, I002 and I003 contain 10,000 × 100, 10,404 × 102, 10,816 × 104 variables × constraints, respectively (complete route-cover model for one customer network).

Each large case has at least one million customers. The original fill-rate recursion admits one- and two-stop routes. Neighbouring customers have directional direct tariffs. Other pairs cost the detour through the depot plus a penalty, so serving them separately strictly dominates. Gurobi solves the resulting 3n-column, n-row cover. An independent weighted matching calculation certifies the optimum for the original route set.


The checker uses NetworkX to solve a minimum-cost cover of the admissible singleton and two-customer routes independently.

The ten instances use directed travel costs and independent customer demands with the same two positive possible quantities. Integer and continuous allocations give the same route-length cutoff on these inputs. Verification considers every eligible visit order and recomputes the minimum cost of an exact cover.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

## Generate, solve and check

Run the commands from this problem directory. Solving the small and large instances requires a valid Gurobi license.

```shell
python -m pip install "gurobipy>=13" numpy scipy networkx
```

The generator writes graded inputs to a new directory, `new_inputs`. The solve and check examples use the supplied small instance I001.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

<!-- benchmark:standard-submission:start -->
## Standard submissions

All ten instances share [solution_template.json](solution_template.json). In a copy, set `instance_sha256` to the SHA-256 of the selected instance file’s raw bytes. Fill in the fields below under `decisions`, remove the top-level `template` marker, and save the file as `my_solution.json`.

Decision fields are `selected_routes`.

- `selected_routes` — List of routes, each containing one-based customer IDs in visit order.

Feasible service-qualified routes form an exact cover; the submitted directed travel cost must attain the recomputed minimum. Every optimum cover is accepted.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->
