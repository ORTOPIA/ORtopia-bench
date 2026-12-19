# Joint charging scheduling of electric buses and active power flexibility integration

**English** · [简体中文](README.md#chinese)

**P0481** · Public Transit and Shared Mobility

Two-stage electric bus fleet scheduling and charging dispatch

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

First, choose a minimum-purchase-cost fleet for the fixed timetable. Given that assignment, schedule terminus and overnight depot charging alongside distribution-grid dispatch and registered customers’ demand response.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/4](assets/mathematical_model/page-01.svg)

![Mathematical model 2/4](assets/mathematical_model/page-02.svg)

![Mathematical model 3/4](assets/mathematical_model/page-03.svg)

![Mathematical model 4/4](assets/mathematical_model/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

A transit operator must run every trip in a fixed timetable. It first buys the least-cost fleet capable of covering the timetable and assigns each bus a sequence of trips. The distribution-network operator then plans charging for those particular buses. A bus can use the terminal assigned to the preceding trip during a compatible layover. After its final return, it can charge at the depot until it must leave for its first trip the next service day. Two operating arrangements matter to the operator. A rating can apply to each bus connection individually, or all buses at a station can also have to share that station’s rated power.

The network operator buys electricity at scenario-dependent prices, uses available solar generation and offers payments to three aggregators for curtailing registered customers’ loads. An aggregator decides how much demand to curtail and how much to restore at other times, accounting for customer compensation and any demand left unserved. The operator seeks the lowest expected electricity and incentive cost compatible with the buses’ energy requirements, optimal aggregator responses and feeder voltage and power-flow constraints. The benchmark gives separate costs for the two charging arrangements on each fixed fleet schedule. Its ten timetables, chain feeders, impedances, profiles and scenario realizations are synthetic. Charger locations and ratings, battery parameters, demand totals and flexibility fractions draw on the paper. The paper’s 316-trip Skövde case is a separate application.

The finite costs use nonnegative curtailed and restored power. Only the aggregator to which a customer is registered can deliver that customer's curtailment or restoration, and an unregistered pair also has zero unmet energy. The paper describes registered customers and gives three disjoint groups in its case study. Its displayed bounds and payment sums do not fully encode these physical restrictions. Without nonnegativity, equal negative curtailment and restoration can drive the operator's payment arbitrarily low. Without the registration restriction, an equal positive adjustment on an unregistered pair at an arbitrarily negative offer has the same effect. The ten benchmarks apply scenario-specific solar availability at each time; the printed solar ceiling has only node and scenario indices. Zero capacitor injections supply the feeder witness. Capacitors are decisions in the paper, and the economic lower bound covers their other choices as well.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `objective`, `verified`, `certificate`, `cyclic_verified`, `cyclic_certificate`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

First-stage minimum fleet, fixed selected fleet optimum, finite-day and cyclic charging including the unmasked printed relaxation, exact positive-payment equilibrium with independently certified physical feeder and signed-slack alternative bounds.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


Bus charging and demand response share one distribution feeder. Two market factors with eight levels each give 64 joint outcomes. Registered customers can vary curtailment by node, period and market outcome under their energy budget. Each case has at least 1,520,640 direct decision variables.

<!-- benchmark:paper-citation:start -->
## Paper reference

Arsalan Najafi, Kun Gao, Hua Wang, Michal Jasinski, Omkar Parishwad, Shaohua Cui, Xiaohan Liu (2025). Joint charging scheduling of electric buses and active power flexibility integration. *Transportation Research Part E: Logistics and Transportation Review*. [DOI](https://doi.org/10.1016/j.tre.2025.104038) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
