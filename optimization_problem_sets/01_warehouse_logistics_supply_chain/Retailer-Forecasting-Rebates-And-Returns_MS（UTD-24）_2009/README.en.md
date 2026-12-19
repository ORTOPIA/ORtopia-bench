# Incentives for Retailer Forecasting: Rebates vs. Returns

**English** · [简体中文](README.md#chinese)

**P0471** · Warehousing, Logistics and Supply Chains

Manufacturer Rebate Contract Design and Retailer Forecasting Decisions

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

After the manufacturer offers a rebate contract or menu, the retailer may pay for a private demand signal before accepting or rejecting an offer. The manufacturer pays the retailer a rebate on units actually sold.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/5](assets/mathematical_model/page-01.svg)

![Mathematical model 2/5](assets/mathematical_model/page-02.svg)

![Mathematical model 3/5](assets/mathematical_model/page-03.svg)

![Mathematical model 4/5](assets/mathematical_model/page-04.svg)

![Mathematical model 5/5](assets/mathematical_model/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

## Scenario and modeling scope

A manufacturer supplies one product to a retailer for one selling period. Demand is exogenous and uncertain. Before ordering, the retailer can pay for forecasting that privately reveals either a favorable or an unfavorable demand signal. Forecasting can improve the match between production and demand, but the manufacturer cannot observe whether the retailer forecasts or which signal she receives. A rebate contract therefore influences both information acquisition and the retailer’s subsequent contract choice.

The manufacturer chooses the quantity, the rebate paid per unit actually sold to consumers, and the total transfer paid by the retailer upon acceptance. Production occurs before the selling season. Unsold inventory has negligible salvage value, and rejecting the offer provides a reservation profit of zero.

The complete model consists of two alternative optimization problems. The no-forecasting problem offers one contract and induces acceptance without forecasting. The forecasting problem offers two contracts and induces forecasting followed by signal-dependent contract selection. Each problem is optimized separately, and their optimal manufacturer profits determine the final regime. Their constraints must not be imposed simultaneously on a single menu.

The sequence of events is:

1. The manufacturer offers the contract or menu.
2. The retailer decides whether to forecast and, if she does, privately observes the signal.
3. The retailer chooses an offered contract or rejects the offer.
4. Upon acceptance, the manufacturer produces the contracted quantity and receives the total transfer.
5. Demand is realized, sales occur, and the manufacturer pays the sales rebate.

The selected formulation retains both complete optimization problems and their endogenous comparison. Analytical optimal-contract characterizations are not substituted for these problems. Returns contracts, linear-transfer restrictions, additional signals, multiple products, multiple periods, and continuous forecasting effort are outside the scope.

## Sets and indices

- `S` identifies the retailer’s demand information. Its possible labels are `H`, `L`, and `N`.
- `H` denotes the favorable forecasting signal, and `L` denotes the unfavorable forecasting signal.
- `N` denotes unconditional demand information when forecasting is not used. It is not a third forecasting signal.
- `C` identifies an offered contract. In the no-forecasting problem, its only label is `N`. In the forecasting problem, its labels are `H` and `L`.
- `x` is a nonnegative demand threshold used when describing distributions. The symbol `q` denotes a generic nonnegative quantity when describing a quantity-dependent function; it is not an additional contract decision.

Both conditional signals and all required cross-contract payoffs remain in the model even when a signal has zero probability.

## Parameters and demand information

- `p` is the fixed retail revenue per unit sold.
- `c` is the production cost per contracted unit, incurred before demand is realized.
- `k` is the forecasting cost. It is deducted once from the retailer’s ex ante profit when she forecasts. It is already sunk when she makes a post-signal acceptance or contract-selection decision.
- `\lambda` is the probability of signal `H`. It can range from zero through one, inclusive. The probability of signal `L` is the complement of `\lambda`.
- `D_H` and `D_L` are nonnegative random demands conditional on the respective signals. Their cumulative distribution functions are `F_H` and `F_L`.
- `D_N` is nonnegative unconditional random demand, with cumulative distribution function `F_N`. Its law is derived from the conditional laws rather than specified independently.
- `F_S` denotes the distribution corresponding to information label `S`. The survival function `\bar F_S` gives one minus the corresponding cumulative distribution value at each threshold.
- `E` denotes expectation under the distribution of the demand random variable being evaluated.
- The retailer’s reservation and rejection profit is fixed at zero, not a variable benchmark parameter.

At every nonnegative threshold `x`, `F_N` is the weighted average of `F_H` and `F_L`, using `\lambda` for the high-signal weight and its complement for the low-signal weight. At every such threshold, `F_H` must be no greater than `F_L`. Thus favorable-signal demand first-order stochastically dominates unfavorable-signal demand.

The conditional distributions and `k` are common knowledge. Only the retailer observes her forecasting decision and any realized signal. No joint coupling or independence assumption between `D_H` and `D_L` is required. Strictly increasing distribution functions are not a universal restriction; discrete distributions are admissible.

The scalar inputs `p`, `c`, and `k` are finite real numbers. No additional universal sign bounds or strict price-cost ordering are imposed. In particular, numerical restrictions used to generate convenient instances must not become restrictions of the general model. The probability endpoints for `\lambda` remain admissible in the original optimization problems, even where an analytical characterization would involve an undefined division.

## Decision variables and defined quantities

For each contract label `C` in the applicable regime:

- `q_C` is the manufacturer-chosen order and production quantity.
- `r_C` is the manufacturer-chosen rebate per unit actually sold to consumers.
- `t_C` is the manufacturer-chosen total transfer paid by the retailer upon acceptance. It is not a per-unit wholesale price.

These are continuous, nonnegative variables without supplied finite upper bounds. The no-forecasting decisions are `q_N`, `r_N`, and `t_N`. The forecasting decisions are `q_H`, `r_H`, `t_H`, `q_L`, `r_L`, and `t_L`.

For each conditional information label and each applicable contract, a continuous nonnegative expected-sales auxiliary records expected realized sales. Realized sales are the smaller of the contract quantity and realized demand. These auxiliaries are defined functions of the contract quantities, not fixed input expectations or independent economic choices. Unconditional expected sales are obtained from the conditional auxiliaries using the signal probabilities.

`R^r(S,C)` denotes the retailer’s expected profit under information label `S` when choosing contract `C`, before deducting any forecasting cost. The superscript `r` identifies the rebate-contract form. These profit auxiliaries are continuous and unrestricted in sign unless a participation constraint below imposes nonnegativity.

In the no-forecasting problem only, a nonnegative acceptance-payoff auxiliary is retained separately for each of `H` and `L`. It records the better of accepting the single contract and rejecting it after that signal. Its exact definition appears below.

## Objectives and regime selection

### OBJ--N

Choose `q_N`, `r_N`, and `t_N` to maximize the manufacturer’s expected profit under unconditional demand `D_N`. Begin with the transfer `t_N`; subtract production cost, calculated by multiplying `c` by `q_N`; then subtract the expected rebate payment, calculated by multiplying `r_N` by expected sales under `D_N` at quantity `q_N`.

This objective is subject only to the no-forecasting incentive and participation constraints and the applicable definitions and domains. Its optimal value is `\mathcal M_N^r`.

### OBJ--F

Choose the two contracts indexed by `H` and `L` to maximize the manufacturer’s expected profit when the retailer forecasts and selects the intended contract after each signal.

For signal `H`, take `t_H`, subtract production cost based on `c` and `q_H`, and subtract the rebate payment based on `r_H` and expected sales under `D_H` at quantity `q_H`. Weight that profit by `\lambda`. For signal `L`, calculate the corresponding profit using `t_L`, `q_L`, `r_L`, and `D_L`, and weight it by the complement of `\lambda`. Maximize the total of these two weighted profits.

This objective is subject only to the forecasting incentive and participation constraints and the applicable definitions and domains. Its optimal value is `\mathcal M_F^r`. The manufacturer does not directly pay `k`; forecasting cost affects this problem through retailer incentives and participation.

### Endogenous regime comparison

`\mathcal M^r` denotes the larger available optimized manufacturer profit. When the forecasting problem has a solution, induce forecasting only if `\mathcal M_F^r` is strictly greater than `\mathcal M_N^r`. Equality selects the no-forecasting contract. If the forecasting problem has no solution, do not induce forecasting.

A time limit, numerical failure, or unresolved optimality gap does not establish that a problem has no solution. Separate feasibility and optimization status must be retained for the two problems. A regime decision requires certified optimal values or bounds sufficient to establish the specified comparison. Overlapping numerical value intervals do not justify an invented tie tolerance. If a finite attained optimum is not established, report that limitation rather than assign an artificial profit.

## No-forecasting constraints

### IC

This constraint applies only to the single contract indexed by `N`. The unconditional acceptance profit `R^r(N,N)` must be at least the retailer’s expected payoff from forecasting and then optimally accepting or rejecting that same contract.

To calculate the forecasting alternative, take the larger of `R^r(H,N)` and zero and weight it by `\lambda`. Take the larger of `R^r(L,N)` and zero and weight it by the complement of `\lambda`. Add the weighted acceptance payoffs and deduct `k` once. Requiring unconditional acceptance profit to be no smaller discourages private forecasting while preserving the retailer’s ability to reject after either signal.

### IR

This constraint applies only to the single contract indexed by `N`. Require `R^r(N,N)` to be nonnegative. It ensures that the retailer prefers accepting without forecasting to taking the zero reservation profit.

## Forecasting constraints

### IC1

In the forecasting problem, require `R^r(H,H)` to be at least `R^r(H,L)`. After observing `H`, the retailer must weakly prefer the intended high-signal contract to the low-signal contract. Forecasting cost is already sunk and is not deducted in this comparison.

### IC2

In the forecasting problem, require `R^r(L,L)` to be at least `R^r(L,H)`. After observing `L`, the retailer must weakly prefer the intended low-signal contract to the high-signal contract. Forecasting cost is already sunk and is not deducted in this comparison.

### IR1

In the forecasting problem, require `R^r(H,H)` to be nonnegative. After observing `H`, the retailer must weakly prefer accepting the intended contract to rejection. This is interim participation before any additional deduction of forecasting cost, because that cost has already been incurred.

### IR2

In the forecasting problem, require `R^r(L,L)` to be nonnegative. After observing `L`, the retailer must weakly prefer accepting the intended contract to rejection. The already-incurred forecasting cost is not deducted again.

### IC3

In the forecasting problem, form the retailer’s ex ante net forecasting payoff by weighting `R^r(H,H)` by `\lambda`, weighting `R^r(L,L)` by the complement of `\lambda`, adding the weighted profits, and deducting `k` once. Require this payoff to be at least `R^r(N,H)`.

This comparison prevents the retailer from bypassing forecasting and accepting contract `H` under unconditional demand information.

### IC4

In the forecasting problem, use the same ex ante net forecasting payoff: the probability-weighted total of `R^r(H,H)` and `R^r(L,L)`, with `k` deducted once. Require it to be at least `R^r(N,L)`.

This comparison prevents the retailer from bypassing forecasting and accepting contract `L` under unconditional demand information.

### IR3

In the forecasting problem, require the probability-weighted total of `R^r(H,H)` and `R^r(L,L)`, after deducting `k` once, to be nonnegative. The weights are `\lambda` for `H` and its complement for `L`.

This is ex ante participation: before paying for information, the retailer must weakly prefer forecasting and subsequent intended contract selection to rejecting the offer outright.

## Exact definitions and domain constraints

### Exact conditional expected-sales definitions

For each `S` labeled `H` or `L`, and every contract `C` in the applicable problem, require the expected-sales auxiliary to equal the expectation of the smaller of `q_C` and `D_S`. Equivalently, it is the area under `\bar F_S` from zero to `q_C`. This binds the auxiliary to the exact expected-sales function at the endogenous quantity.

For finite discrete demand, use every support value and its probability. At any quantity, calculate expected sales by taking the smaller of that quantity and each support value, weighting each result by its probability, and adding the results. The graph is exactly piecewise linear, with a constant right tail after the largest support value. An exact encoding can use zero, every support value, and one point one unit beyond the largest support value as knots; coincident knots are retained only once. The quantity itself remains unbounded above.

For exponential demand, the rate is strictly positive. Exact expected sales are calculated by taking one minus the exponential of the negative rate multiplied by the quantity, and dividing the result by the rate. This requires the exact nonlinear function, not a fitted or static piecewise-linear approximation.

Unconditional expected sales under `D_N` are the `\lambda`-weighted high-signal expected sales plus the low-signal expected sales weighted by its complement. No independently specified unconditional expected-sales function is permitted.

### Retailer expected-profit definitions

For every `S` labeled `H`, `L`, or `N`, and every applicable contract `C`, define `R^r(S,C)` as follows: add the retail price `p` and rebate `r_C`; multiply that combined per-unit revenue by expected sales under `D_S` at quantity `q_C`; then deduct the total transfer `t_C`.

These definitions exclude `k`. When `S` is `N`, expected sales must use the conditional mixture described above. Consequently, `R^r(N,C)` is also the probability-weighted average of `R^r(H,C)` and `R^r(L,C)`. These are exact profit definitions, not additional participation requirements; off-path or cross-contract profits may be negative.

### Exact acceptance-payoff definitions

For each `S` labeled `H` or `L`, in the no-forecasting problem only, require the acceptance-payoff auxiliary to equal the larger of `R^r(S,N)` and zero. It equals the profit from accepting whenever that profit is nonnegative and equals zero otherwise.

This exact maximum represents the retailer’s optimal post-signal acceptance decision. Merely requiring the auxiliary to exceed both candidate payoffs would not be the stated definition.

### Nonnegative quantities

For every applicable contract `C`, require `q_C` to be nonnegative and continuous. No finite quantity upper bound is supplied. This excludes negative orders without imposing an integrated-system quantity bound or an ordering between the two forecasting quantities.

### Nonnegative rebates

For every applicable contract `C`, require `r_C` to be nonnegative and continuous. No finite rebate upper bound is supplied. Rebates remain decisions in both regimes; neither `r_N` nor `r_L` is fixed to zero as a feasibility restriction.

### Nonnegative transfers

For every applicable contract `C`, require `t_C` to be nonnegative and continuous. Each chosen transfer is a finite total payment, with no supplied finite upper bound. There is no requirement that the transfer be proportional to quantity or ordered across contracts.

## Fidelity and exact-representation qualifications

The general mathematical model allows nonnegative demand laws satisfying the stated mixture and stochastic-order requirements. Finite discrete and exponential laws provide particular exact computational representations, not a restriction that all demand must belong to those classes. Discrete distributions must be normalized and validated using all atoms. Stochastic order must hold at every nonnegative threshold; for two finite discrete laws it can be checked at the union of their support points. For two exponential laws, the high-signal rate must be no greater than the low-signal rate. Mixed encodings require checking values and one-sided limits at discrete support points and the limit at infinity.

An unsupported demand law must not silently be replaced by sampling, quadrature, tail truncation, or a fitted graph. For finite discrete demand, exact piecewise-linear expected-sales graphs, exact maximum constraints, and quadratic profit relationships preserve the complete problems. Exponential demand requires an exact nonlinear representation. Any solver-version limitation must be reported rather than concealed by an approximation.

No monotonic ordering of contract quantities, rebates, or transfers is added. No upper bound tying a rebate to `p`, no linear wholesale-price restriction, and no requirement of negative low-signal profit under the single offer is imposed.

The quantities `q_N^I`, `q_H^I`, and `q_L^I`, the functions `\Gamma` and `\Delta`, and starred optimal-contract coordinates belong to analytical characterizations, not additional decision restrictions in this formulation. Those characterizations are not used to fix decisions or replace either optimization block. Ambiguous denominator grouping and unspecified inverse or zero-denominator conventions therefore receive no invented interpretation.

The transfer-function notation `T^r` has a finite nonnegative codomain but also an off-menu description using infinity. These descriptions are not reconciled by introducing an infinite transfer variable. The selected complete optimization blocks use the finite nonnegative contract coordinates described above.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `selected_regime`, `objective`, `actions`, `regimes`, `certificate`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

Both the forecasting menu and the single no-forecast contract are evaluated under incentive and participation constraints before comparing manufacturer profits.

Runtime requirements include Python 3.10+ (standard library)

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Terry A. Taylor, Wenqiang Xiao (2009). Incentives for Retailer Forecasting: Rebates vs. Returns. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.1090.1045) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## Million-variable large instances

The high and low forecast signals each have a discrete demand distribution. An offered contract sets one order quantity q across all outcomes. Its realized sale at demand D equals min(q,D). The large instances represent each of these conditional sales explicitly. Dimensions cover the chosen contract regime. The checker reconciles each sale, incentive compatibility, participation and expected profit.

```bash
python generator.py --scale large --out generated
python generator.py --solve --instance generated/large/I001/instance.json --time-limit 3600 --output generated/large/I001/solution.json
python generator.py --check --instance generated/large/I001/instance.json --solution generated/large/I001/solution.json
```
