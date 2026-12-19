# Privacy-Preserving Dynamic Personalized Pricing with Demand Learning

**English** · [简体中文](README.md#chinese)

**P0498** · Finance and Business

Demand, decisions and revenue

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The price selector combines current customer features with statistics released by the private learning procedure. Only that procedure reads earlier transactions.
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

A retailer sells one product with unlimited inventory. For each customer, it observes personal information, quotes a price between zero and one, and then observes demand. Later quotes can reveal information about earlier purchases. The retailer therefore learns from private summaries of completed transactions. Its business objective is expected cumulative revenue. To evaluate its pricing policy, we compare what it earns with what a seller who knows demand could earn under the same pricing restrictions and under unrestricted pricing.

The selected implementation follows the timing in §6.1. One covariance tree serves the entire horizon. After customer j, for 1 ≤ j < T, it incorporates that customer's feature and releases a noisy sum through row j. The first adaptive quote uses the release from the last exploration customer. Every later quote uses the preceding release, including the final quote, which uses R_(T−1). The retailer then records the final purchase and the transaction sequence ends.

In the seven small and medium scalar cases, each customer's context is fixed in advance on the eighth-grid from zero to one. The feature equals half of one plus that context. A fresh draw after the quote determines whether the customer buys, with a logistic probability that can vary by customer. Every opening exploration quote must be uniform. Subsequently, a strict covariance-doubling test and a cap on calls govern when the retailer refits demand to all earlier observations. The fit uses a Gaussian linear perturbation and a radius-two constraint. When several prices maximize the capped score, select the largest.

Report expected revenue under the policy and under a fully informed seller free to choose each price. Calculate regret relative to that benchmark. For each replay, also report actual purchase receipts and predictable revenue computed from the offered prices and purchase probabilities.

For each of the seven scalar inputs, replay every offer and purchase in each of 128 replications. To evaluate privacy of future public prices, compare neighboring customer records with a common exploration-price sequence. State separately the privacy guarantee for internal summaries under ideal independent Gaussian perturbations. The saved diagnostic traces include purchases and perturbations.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields for scalar inputs. `instance_id`, `input_sha256`, `status`, `d`, `T`, `T0`, `release_convention`, `price_selection`, `actions_replication_id`, `actions`, `replications`, `decision_count`, `covariance_update_count`, `mle_call_count`, `calibration`, `bounds`, `mean_bounds_by_period`, `expected_online_revenue`, `expected_regret`, `known_parameter_benchmark`, `public_price_projection_privacy_on_scalar_family`, `companion_EC1_control`, `synthetic_internal_replications`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

Evaluate the causal preceding-release timing of Algorithm 1 with one horizon-wide tree, public tie-breaking by largest maximizer, 128 seeded replications per scalar input and the price-independent Bernoulli-logit feature. Recompute histories, perturbations, fits, ideal expected earnings and regret relative to the unconstrained informed seller, and the public-price privacy projection. Retain policy_evaluated status and diagnose the ideal-vs-seeded privacy distinction.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Xi Chen, David Simchi-Levi, Yining Wang (2021). Privacy-Preserving Dynamic Personalized Pricing with Demand Learning. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2021.4129) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## Large instances

Each case has one single-product trajectory, with 8,589,934,592, 8,589,934,592 or 17,179,869,184 exploration offers followed by seven adaptive offers. The three cases fit 1,000,003, 1,020,011 and 1,048,576 explicit logistic demand coefficients. A customer observation involves two adjacent attributes on one connected ring. Every attribute has both realized purchases and failures. The PrivateMLE uses the original radius-two constraint, an independently perturbed Gaussian score and the strict determinant-doubling gate. Prices, Gaussian inputs and covariance states are excluded from the direct count.

Both privacy budgets are 1 and both delta values are 0.025. Strong regularization keeps the used noisy covariances positive definite. Separate uniform price and purchase streams reproduce every visit. The dense symmetric Gaussian matrices use a chi-squared radial draw, recursive beta splits and independent signs, so any entry can be replayed. Actual traces and Frobenius bounds certify the determinant and price comparisons without materializing the full matrix. The checker regenerates the customer history and verifies every component of the original likelihood score.

The original PrivateMLE permits a vector estimate. Here its feature matrix $X=0.8 I+0.6P$ uses a cyclic shift $P$, so its smallest singular value is at least 0.2. Each feature class includes purchases and failures. Changing one record in each chosen class changes the likelihood score along linearly independent directions. All three estimates lie strictly inside the radius-two ball. Every coordinate can therefore move both ways, and the two-sided tangent space has the full estimator dimension. Each seeded result reports realized earnings, expected policy earnings, the informed seller’s benchmark and regret.

Submit the native result directly or place the whole object under `decisions` in the shared template, remove `template` and fill in the exact input SHA-256. Each `mle_calls[k].theta` accepts a dense array of finite numbers or the length-tagged compressed little-endian float64 representation. The standalone verifier independently replays every offer and purchase, the seven matrix gates and the entire estimate. Its report includes predictable revenue given the offers, coordinate sensitivity and sphere residuals.

```shell
python solver_code/independent_private_fit.py data_instances/large/I001/instance.json data_instances/large/I001/solution.json
```

[Blank large-instance submission template](solution_template.large.json)
