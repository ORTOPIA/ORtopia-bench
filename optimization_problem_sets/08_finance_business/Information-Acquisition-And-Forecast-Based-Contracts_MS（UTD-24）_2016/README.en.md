# Provision of Incentives for Information Acquisition: Forecast-Based Contracts vs. Menus of Linear Contracts

**English** · [简体中文](README.md#chinese)

**P0472** · Finance and Business

Producer Contract-Menu Design and Seller Information-Acquisition Decisions

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The producer first offers a commission contract menu. The seller chooses how precisely to acquire information and reports it. Initial production and sales effort precede demand realization, after which emergency production can cover a shortfall.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/3](assets/mathematical_model/page-01.svg)

![Mathematical model 2/3](assets/mathematical_model/page-02.svg)

![Mathematical model 3/3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

## Scenario and background

A risk-neutral producer delegates selling to a risk-neutral seller who also has access to customers and can acquire market information. Better information helps the producer plan initial production, while selling effort increases demand. Both activities are costly to the seller, and neither effort nor the seller's private signal is observable to the producer.

The producer offers a menu of linear compensation contracts before information acquisition. Each contract specifies a commission on realized sales and a fixed transfer. After accepting the menu, the seller chooses information precision, observes a private signal, and selects a contract by reporting a posterior mean. The producer then chooses initial production. Subsequently, the seller exerts sales effort, demand is realized, excess demand is met through emergency production or leftover inventory is salvaged, and compensation is paid. Rejection ends the relationship. After acceptance, the seller cannot renege, regardless of the signal received.

The selected formulation is the complete global P2 with functional menus and induced seller decisions. Production and the seller's effort response are optimized analytically, but global reporting and information-acquisition incentives remain part of the model.

## Sets, domains, and indices

- `\mathbb{R}` is the domain of actual posterior means `\mu_{ps}` and reported posterior means `\widehat{\mu}_{ps}`. Both range over the entire real line. There is no truncation, report grid, or finite menu cardinality.
- `\sigma` and the alternative information choice `\sigma'` range over real values strictly greater than zero and no greater than one. Zero is excluded and one is included. No positive numerical lower bound replaces the open endpoint.
- `I` denotes the producer's information at the production stage under truthful reporting. It contains `\mu_{ps}` and `\sigma`. It is an information collection, not an allocation index set or an additional constraint.
- The subscript ps in `\mu_{ps}` and `\sigma_{ps}^2` denotes posterior quantities, not an index over components.
- There are no finite abstract index sets. Menu values are indexed by real reports, and reporting incentive comparisons cover every pair of real actual types and reports.

## Parameters and fixed functions

### Demand and uncertainty parameters

- `\mu_\theta` is the finite real prior mean of market conditions. It is also the ex ante mean of the posterior mean at every admissible information choice. No sign restriction is imposed.
- `\sigma_\theta^2` is the finite, nonnegative prior market-condition variance. Strict positivity is not universally imposed.
- `\sigma_\varepsilon^2` is the finite, nonnegative variance of independent demand noise. Zero is permitted.

### Operations parameters

- `c` is the initial-production unit cost.
- `c'` is the emergency-production unit cost.
- `v` is the unit salvage value.

These three parameters are finite real scalars. The salvage value must be strictly below the initial-production cost, which must be strictly below the emergency-production cost. The emergency-production cost must be strictly below the sales price, which is one plus `c`. This normalizes the sales margin to one. No separate nonnegativity requirement is imposed on these cost primitives.

- `\phi(\cdot)` is the standard normal density.
- `\Phi^{-1}(\cdot)` is the inverse standard normal cumulative distribution function.
- `\rho` is a derived operations mismatch-cost coefficient. To obtain it, divide the difference between `c'` and `c` by the difference between `c'` and `v`, evaluate `\Phi^{-1}(\cdot)` at that ratio, evaluate `\phi(\cdot)` at the resulting quantile, and multiply that density value by the difference between `c'` and `v`. The strict cost ordering puts the ratio strictly between zero and one and makes `\rho` strictly positive. It is not an independent input, and the quantile argument must not be clipped.

### Effort costs and reservation income

- `\Gamma(\cdot)` is the fixed information-acquisition cost function on the information-choice domain. It is nonnegative, is zero at one, has a strictly negative first derivative, and has a strictly positive second derivative throughout the printed domain, including its stated endpoint interpretation. Its general functional form remains abstract.
- `k` is an optional finite, strictly positive coefficient for a reciprocal information-cost family. In that family, evaluate `\Gamma(\cdot)` by taking the reciprocal of the information choice, subtracting one, and multiplying by `k`. This is an optional choice of input function, not a restriction on general P2 or a replacement formulation.
- `V(a)` is the fixed sales-effort cost: one half of the square of `a`. Its coefficient is not adjustable.
- The seller's reservation expected net income is normalized to zero. This is an ex ante reservation value, not a lower bound on each realized type's profit.

## Decision variables and dependent quantities

### Producer decision variables

- `\alpha(\cdot)` is the commission function. The producer chooses a finite, real, nonnegative commission at every real report. No finite parameterization or pointwise upper bound is specified.
- `\beta(\cdot)` is the fixed-transfer function. The producer chooses a signed real transfer at every real report. There is no sign restriction, limited-liability condition, or finite parameterization.

These two functions constitute the contract menu and are the producer's only maximization variables in P2.

### Seller decision variables

- `\sigma` is the seller's information choice before observing the signal. It is induced by IC2 and is not an independently optimized producer variable.
- `\sigma'` is the dummy alternative choice in the nested global information maximization. It has the same domain as `\sigma` and is not an additional leader variable.
- `\widehat{\mu}_{ps}` is the seller's report after observing the actual type `\mu_{ps}`. Every real report is available for every real type.
- `a` is the seller's nonnegative sales effort after contract selection. It has no finite upper bound. Its optimal value can be substituted analytically.

### Random and derived quantities

`\theta` is the market condition, `\varepsilon` is demand noise, `\eta` is signal noise, `s` is the private signal, and `x` is realized demand. They are not independently chosen producer variables or fixed sampled input values. The seller may select the signal-noise scale `\sigma_\eta`, or equivalently the information choice `\sigma`, subject to the boundary qualifications below.

`\mu_{ps}` and `\sigma_{ps}^2` are the posterior mean and variance. `w(x,\mu_{ps})` denotes compensation indexed by demand and the reported posterior mean. `\pi(\mu_{ps},\widehat{\mu}_{ps})` denotes optimized seller profit for an actual type and a selected report; `\pi(\mu_{ps})` denotes truthful profit; and `\widehat{\pi}(\sigma)` denotes ex ante expected net seller profit. These are dependent quantities, not independent input parameters. `\Pi` denotes the producer's objective value.

## Demand, signal, and posterior definitions

The market condition `\theta` is normally distributed with mean `\mu_\theta` and variance `\sigma_\theta^2`. Demand noise `\varepsilon` is normally distributed with zero mean and variance `\sigma_\varepsilon^2`, independently of `\theta`. Demand `x` is obtained by adding `\theta`, `a`, and `\varepsilon`. Demand is not truncated at zero.

Signal noise `\eta` is normally distributed with zero mean and variance `\sigma_\eta^2`, independently of both `\theta` and `\varepsilon`. The signal `s` is obtained by adding `\theta` and `\eta`. A larger `\sigma_\eta` means less informative market information.

The square of `\sigma` is defined as the ratio of `\sigma_\eta^2` to the sum of `\sigma_\eta^2` and `\sigma_\theta^2`. Conditional on `s`, the market condition is normal with mean `\mu_{ps}` and variance `\sigma_{ps}^2`. The posterior mean is the weighted average of `\mu_\theta` and `s`, with the square of `\sigma` as the prior-mean weight and one minus that square as the signal weight. The posterior variance is `\sigma_\theta^2` multiplied by the square of `\sigma`.

Before observing the signal, `\mu_{ps}` is normal with mean `\mu_\theta` and variance obtained by multiplying `\sigma_\theta^2` by one minus the square of `\sigma`. This directly stated distribution governs P2 expectations. When its variance is zero, an expectation is evaluated at `\mu_\theta`, rather than against a density with a zero denominator.

Conditional on `\mu_{ps}` and effort `a`, demand is normal. Its mean is the sum of `\mu_{ps}` and `a`; its variance is the sum of `\sigma_\varepsilon^2` and the product of `\sigma_\theta^2` with the square of `\sigma`.

Zero information-choice value is described as revealing the exact market condition but is excluded. As `\sigma` approaches one, the posterior approaches the prior and the signal contains no useful information; one remains admissible. No additional finite-signal construction at one or zero-denominator convention for degenerate signal-variance ratios is imposed. Allowing zero prior variance does not by itself resolve those signal-level issues.

## Compensation definition

For every real report and realized demand `x`, compensation `w(x,\mu_{ps})` is calculated by multiplying `x` by the commission at the reported posterior mean and adding the fixed transfer at that report. When the seller reports `\widehat{\mu}_{ps}`, both `\alpha(\cdot)` and `\beta(\cdot)` are evaluated at that report. Compensation itself has no sign restriction.

For actual type `\mu_{ps}` and effort `a`, expected compensation uses the same reported commission and transfer, with realized demand replaced by the sum of the actual posterior mean and effort. Reporting does not change the actual conditional demand mean except through the seller's ensuing effort choice.

## Objective

The producer chooses `\alpha(\cdot)` and `\beta(\cdot)` to maximize `\Pi`. Evaluate the objective at the seller-induced `\sigma`, using the corresponding posterior-mean distribution over `\mathbb{R}`.

First take the expectation of the actual posterior mean plus the truthful commission. From this amount subtract the expectation of one half of the squared truthful commission, the information-acquisition cost `\Gamma(\sigma)`, the optimized operations mismatch cost, and the seller's ex ante net profit `\widehat{\pi}(\sigma)`.

The optimized operations mismatch cost is `\rho` multiplied by the square root of the conditional demand variance. That variance is obtained by adding `\sigma_\varepsilon^2` to `\sigma_\theta^2` multiplied by the square of `\sigma`. The first expectation represents normalized expected sales revenue, the second represents induced sales-effort cost, and the remaining deductions account for information acquisition, production mismatch, and the income retained by the seller. The fixed-transfer function affects the objective through seller profits and induced behavior, even though it is not displayed as a separate deduction.

## Constraints and defining relationships

### IC1

For every actual `\mu_{ps}` in `\mathbb{R}` and every report `\widehat{\mu}_{ps}` in `\mathbb{R}`, truthful optimized profit `\pi(\mu_{ps})` must be at least as large as deviation profit `\pi(\mu_{ps},\widehat{\mu}_{ps})`. Both profits incorporate optimal subsequent sales effort. This is global reporting incentive compatibility, not a local or first-order condition. It continues to cover all real types and reports when the actual type distribution is degenerate.

### IC2

With `\alpha(\cdot)` and `\beta(\cdot)` held fixed, `\sigma` is specified as the argmax of `\widehat{\pi}(\sigma')` over every strictly positive `\sigma'` no greater than one. Each alternative changes both the posterior-mean distribution used in the expectation and the acquisition cost. This is one global information-acquisition condition and determines the information choice entering the producer's objective.

The printed equality-to-argmax convention is retained. No uniqueness assumption, first-order replacement, or rule for selecting among multiple maximizers is added. In particular, the producer is not granted the right to select a favorable seller maximizer.

### IR

At the induced `\sigma`, `\widehat{\pi}(\sigma)` must be at least zero. This ensures participation before information acquisition. It does not require nonnegative profit for every realized posterior mean and does not impose interim participation or post-acceptance reneging rights.

### Commission domain

For every `\mu_{ps}` in `\mathbb{R}`, `\alpha(\mu_{ps})` must be nonnegative. The same pointwise restriction applies when the function is evaluated at any report `\widehat{\mu}_{ps}`. There is no upper bound. This ensures a nondecreasing linear compensation schedule and makes the unconstrained quadratic effort optimum feasible under nonnegative effort.

### Optimized seller profit definition

For every actual `\mu_{ps}` and report `\widehat{\mu}_{ps}` in `\mathbb{R}`, define `\pi(\mu_{ps},\widehat{\mu}_{ps})` by maximizing over all nonnegative `a`. The maximized quantity is the reported commission multiplied by the sum of the actual posterior mean and effort, plus the reported fixed transfer, less one half of squared effort. The already-incurred information-acquisition cost is excluded.

The quadratic effort problem is strictly concave and has a unique maximizer: `a` takes the value of `\alpha(\widehat{\mu}_{ps})`. Consequently, optimized profit is calculated by multiplying the reported commission by the actual posterior mean, adding one half of the square of that commission, and adding the reported fixed transfer. This is an exact dependent-profit definition, not an extra producer restriction.

### Truthful seller profit definition

For every `\mu_{ps}` in `\mathbb{R}`, `\pi(\mu_{ps})` is the optimized seller profit when the report is the actual posterior mean. Calculate it by adding half of `\alpha(\mu_{ps})` to `\mu_{ps}`, multiplying the resulting amount by `\alpha(\mu_{ps})`, and adding `\beta(\mu_{ps})`. This excludes sunk information cost and need not be nonnegative for each type.

### Truthful effort identity

For every `\mu_{ps}` in `\mathbb{R}`, truthful effort `a(\mu_{ps})` takes the value of `\alpha(\mu_{ps})`. This is the derived seller best response, not an independently chosen producer effort or an additional restriction on a new producer variable.

### Ex ante seller profit definition

For every admissible `\sigma`, `\widehat{\pi}(\sigma)` is calculated by taking the expectation of `\pi(\mu_{ps})` under the precision-dependent posterior-mean distribution and subtracting `\Gamma(\sigma)`. The distribution has mean `\mu_\theta` and variance obtained by multiplying `\sigma_\theta^2` by one minus the square of `\sigma`.

Apply the identical procedure at every alternative `\sigma'` when evaluating IC2, holding the menu fixed. If posterior-mean variance is zero, evaluate truthful profit at `\mu_\theta`. This definition measures expected seller income net of both optimally incurred selling cost and information-acquisition cost.

## Operations and the eliminated production decision

`q` denotes initial production in the underlying operations calculation. For an inventory imbalance `z`, `L(z)` charges the difference between `c` and `v` on the positive part of `z`, and the difference between `c'` and `c` on the positive part of its negative. Add these two charges to obtain mismatch loss. The producer's profit before seller compensation is demand `x` less this loss evaluated at initial production minus demand.

For a signal `s` and signal-contingent effort `a(s)`, conditional demand has mean equal to the posterior mean plus that effort and the same conditional variance described above. Optimized production `q(s)` is this conditional mean plus the conditional standard deviation multiplied by the standard normal quantile used in defining `\rho`. Its conditional expected mismatch loss is the conditional standard deviation multiplied by `\rho`.

Under truthful reporting, `I` contains the posterior mean and the precision inferred from seller optimization, and effort follows the truthful effort identity. The same optimized mismatch cost therefore enters P2. Production has already been eliminated: there is no additional production optimization, nonnegativity restriction on `q`, or inventory constraint on the menu.

## Formulation scope and unresolved implementation issues

This is an infinite-dimensional functional optimization with global reporting comparisons and a nested global information choice. No finite menu representation, truncated type space, quadrature replacement, sampled incentive constraints, or first-order relaxation is part of the formulation.

A complete admissible function space, general measurability and integrability requirements, conditions ensuring attainment of the information maximum, and outcome selection when maximizers are multiple remain unspecified. They must not be supplied as invented constraints. An exact finite-dimensional Gurobi representation is therefore not established. The directly stated degenerate posterior-mean expectation rule does not resolve the separate signal-level boundary issues.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `mathematical_model_sha256`, `status`, `parameters`, `actions`, `objective`, `certificate`, `page_18`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The P2 menu optimizes truthful reports, acquisition precision and seller effort. Each input also includes a shard of the paper’s 675 parameter settings.

Runtime requirements include Python 3.10+ (standard library)

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Fangruo Chen, Guoming Lai, Wenqiang Xiao (2016). Provision of Incentives for Information Acquisition: Forecast-Based Contracts vs. Menus of Linear Contracts. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2015.2193) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## Large instances · continuous commissions and rents

P2 offers a menu of commissions and salaries to one seller with a continuous private posterior report. Each large case publishes a complete continuous piecewise-linear commission contract. Its N market-report bands span [h,h+S], where h is the clipping threshold of the optimal contract and S is the prior standard deviation. Each endpoint commission is a contract coordinate; rent at each endpoint is a state linked by the integral of the same schedule. Inside each band the commission interpolates linearly and the rent is its exact integral. The inactive left tail is flat, and the final slope extends across the right tail. The source optimum α(r)=b(r−h)₊ belongs exactly to this contract class. The native sparse system imposes the original optimality condition at each knot and the rent envelope between adjacent knots. All real type reports and possible acquisition choices continue to satisfy global IC1, IC2 and participation under the original independent proof. Counts refer only to the primary contract. The separate historical 675-parameter study does not contribute variables.

Each positive report knot has its own selectable commission. Rates interpolate linearly between adjacent knots. Rent follows by integrating the common schedule, and the original certificate verifies incentives and participation over the continuous report domain. The direct decision counts for I001, I002 and I003 are at least 1,000,118, 1,000,227 and 1,000,336, respectively.


## Empirical instance

[Data provenance, calibrated inputs, solution and independent verification](empirical_data/empirical_01/README.md)
