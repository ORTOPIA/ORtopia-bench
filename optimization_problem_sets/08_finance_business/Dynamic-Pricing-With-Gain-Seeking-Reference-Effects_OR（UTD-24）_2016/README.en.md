# Technical Note - Dynamic Pricing with Gain-Seeking Reference Price Effects

**English** · [简体中文](README.md#chinese)

**P0499** · Finance and Business

Infinite-horizon pricing with gain-seeking reference-dependent demand

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The firm sets its price against customers’ reference price. An equal-sized discount has a stronger demand effect than a surcharge, and today’s price updates the reference used next period.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/2](assets/mathematical_model/page-01.svg)

![Mathematical model 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

Weekly shelf pricing with a remembered price

A supermarket sets one shelf price each week for a canned-tuna product. Shoppers judge it against a reference price formed from the prices they have seen. A discount relative to that reference attracts a stronger aggregate demand response per unit of price difference than an equally large surcharge. A discount also brings down the reference price for the next week, changing how shoppers will judge the next offer.

The pricing manager knows the base demand intercept b>0, the direct price sensitivity a>0, the gain and loss sensitivities η⁺>η⁻≥0, and a cap U satisfying b/(2a)≤U≤b/(a+η⁻). Each week the manager can post any real price p from zero through U. At reference price r, start with base sales b−ap. If p is below r, add η⁺ times the discount r−p. If p is above r, subtract η⁻ times the surcharge p−r. At equal prices, use base sales. Marginal cost is zero, so weekly profit is the posted price times these sales.

The first reference price r₀ is given in [0,U]. After each week the new reference is αr+(1−α)p, where the fixed memory factor satisfies 0≤α<1. Choose prices for all weeks to maximize total discounted profit. The first week's weight is one, and each subsequent weight equals the preceding weight times a fixed γ in [0,1). When γ is zero, only the first week's profit contributes. An answer gives the maximum from r₀ and a price sequence or rule that attains it.

For a concrete planning case, the paper's rescaled canned-tuna example uses b=581.96, a=569.39, η⁺=2671.2, η⁻=0, U=1, r₀=0.8, α=0 and γ=0.9. Here this week's shelf price becomes next week's reference. These figures can be used directly in the weekly decision above over the infinite horizon.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `actions`, `certificate`, `value`, `lower_bound`, `upper_bound`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The piecewise demand law and reference-price transition are checked on the admissible price interval. The Bellman certificate covers the generated continuous-state inputs.

Runtime requirements include Python 3.10+ (standard library)

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Zhenyu Hu, Xin Chen, Peng Hu (2016). Technical Note - Dynamic Pricing with Gain-Seeking Reference Price Effects. *Operations Research*. [DOI](https://doi.org/10.1287/opre.2015.1445) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## Large instances · explicit trading trajectory

The original infinite-horizon Bellman solver certifies the continuous price policy and continuation value on the full reference-price interval. For each large case, the generator also sets a reporting horizon T exceeding one million actual trading dates. It sets α=0 and γ=1−j/10⁶, so the reference updates to the previous price and discounted returns extend well beyond these dates. The optimizer explicitly instantiates T posted prices and T successive reference prices in one linked sparse system. Its equations impose the optimal Bellman face and the original reference update at each date. The independent checker first certifies the infinite-horizon Bellman solution, then decodes both full trajectories and verifies all prices and transitions. Coordinates are normalized by b/a. Time ticks are the original business periods; the infinite continuation is retained.
