# Supplier trade-credit contract optimization

## Scenario and background

One supplier sells one product to one retailer facing uncertain demand. The retailer has limited initial cash and can finance inventory through internal funds, a senior bank loan, and supplier trade credit. Trade credit transfers part of the demand and default risk to the supplier, so contract prices affect both inventory decisions and the financing portfolio.

The supplier first chooses the cash unit price `w_c` and credit unit price `w_t`. The retailer then chooses its order and financing allocation. Delivery and cash payment occur before demand is realized; repayment occurs afterward. Equal prices represent net terms, while a lower cash price represents two-part terms with an early-payment discount.

All parties are risk-neutral and have symmetric information. There is no moral hazard. Financial markets are perfectly competitive except for recovery deadweight costs. Unmet demand is lost, and only future sales revenue can repay external liabilities. The bank is senior to the supplier.

## Model scope

The objective is the full contract-design objective (7), including the response without external financing. The general economic model is hierarchical: the supplier chooses prices and must anticipate the retailer’s global optimum, rather than choose a convenient retailer stationary point.

The complete finite computational formulation described here applies to demand uniformly distributed between zero and `U`, with strictly positive `U`, strictly positive `c` no greater than one, and strictly positive `K`. It preserves all three financing regimes. Its quadratic expressions and indicator constraints are exact for this input family; they do not discretize demand or approximate the retailer response. Other increasing-failure-rate distributions remain admissible in the general economic model but are not covered by this finite construction.

## Sets and indices

- Demand and local order quantities have the nonnegative real domain. There is no finite demand-scenario set, entity partition, or scenario tree.
- `J` is the internal residual-index set containing the integers from one through thirteen. It is a fixed implementation layout, not an economic input.
- `j` indexes `r_j` over `J`.
- `x` is a demand-integration argument, and `\theta` is a generic nonnegative threshold argument. Neither represents an additional entity index.
- `\Theta` belongs only to the conditional threshold analysis discussed under scope limitations; it is not the feasible set substituted for the full contract-design model.

## Parameters

### Fixed economic inputs

- `c`: finite unit production cost. The registered uniform construction requires it to be strictly positive and no greater than one. This is the construction’s supported domain, not a newly asserted universal lower bound for the general model.
- `K`: finite, strictly positive initial retailer cash, without a universal upper bound.
- `\alpha_b`: bank recovery deadweight-cost proportion, between zero and one inclusive.
- `\alpha_t`: supplier recovery deadweight-cost proportion, between zero and one inclusive. A zero recovery-cost proportion means no deadweight loss for that creditor.
- `p`: retail selling price, fixed at one.
- `s`: salvage price, fixed at zero.
- `r_f`: risk-free rate, fixed at zero.
- `U`: strictly positive upper endpoint of demand in the registered uniform family.

### Demand and derived functions

- `\widetilde D`: stochastic demand; `D` is its realized value.
- `F`: the fixed, absolutely continuous demand cumulative distribution function. In the general model it is supported on the nonnegative real domain and has an increasing failure rate. In the registered family it is zero below zero, increases linearly from zero to one between zero and `U`, and is one from `U` onward.
- `f`: density derived from `F`, not an independently chosen input. For uniform demand it is the reciprocal of `U` in the interior of the support and zero outside the support. Its values at isolated endpoints do not affect integration.
- `\bar F`: survival function, obtained by subtracting `F` from one. For uniform demand it is one below zero, decreases linearly from one to zero between zero and `U`, and is zero thereafter.
- `h`: hazard function, obtained by dividing `f` by `\bar F` wherever the denominator is positive and the density is defined. For uniform demand its interior value is the reciprocal of the difference between `U` and the argument; its right limit at zero is the reciprocal of `U`.
- `g`: generalized failure-rate function, obtained by multiplying the argument by `h`. For uniform demand its interior value is the argument divided by the difference between `U` and that argument, with right limit zero at zero.
- `\hat F_b`: marginal bank-repayment function, not a cumulative distribution function. Where defined, take one minus the product of `\alpha_b` and `g`, and multiply by `\bar F`. Its integral determines competitive bank principal. The uniform construction obtains its zero-threshold marginal from expected recovery, rather than assigning an arbitrary endpoint density.
- `\bar F^{-1}` and `\hat F_b^{-1}`: inverse-function notation used in the printed response characterization, only where the corresponding inverse is defined. The uniform construction does not require an invented endpoint inverse convention.

Optional synthetic data ranges restrict `U` to between one and two, `c` to between one quarter and three quarters, and `K` to between one sixteenth and one eighth of `U`. These are data-generation choices, not feasibility restrictions. Both recovery-cost proportions retain their entire closed unit interval.

## Decision variables and endogenous quantities

### Supplier decisions

- `w_c`: continuous cash unit price.
- `w_t`: continuous credit unit price.
- `\Pi_s`: supplier expected profit, the quantity maximized.

### Local retailer decisions

- `q`: continuous total order, nonnegative and without an imposed finite upper bound in the local economic problem.
- `q_c`: continuous cash-price quantity, between zero and `q`. These purchases may use both internal cash and bank borrowing.
- `q_t`: continuous trade-credit quantity, the part of `q` not purchased at the cash price.
- `\theta_b`: nonnegative bank repayment threshold.
- `\theta_t`: total repayment threshold, no smaller than `\theta_b`.
- `\Pi_r`: retailer expected profit, maximized at the lower level.

### Induced response and implementation variables

- `q^w`, `q_c^w`, `q_t^w`, `\theta_b^w`, and `\theta_t^w`: the five continuous retailer-response coordinates induced by the current contract. They inherit the corresponding nonnegativity, allocation, and threshold-ordering conditions.
- `z_0`, `z_b`, and `z_t`: binary indicators selecting the no-financing, bank-only, and trade-credit response blocks, respectively. They are endogenous, not input regime labels.
- `r_j`: unrestricted continuous residual for each `j` in `J`. Its definition always applies; its zero or nonnegative requirement applies only when the associated block is selected.

The finite master allocates the two prices, five response coordinates, three indicators, and thirteen residuals. The five local retailer coordinates are used to define and establish the response, not allocated as an additional retailer copy.

### Reporting quantities and expression macros

`B` is the bank principal: subtract `K` from the cash payment obtained by multiplying `w_c` and `q_c`, and retain zero if the result is negative. `r_b` is the bank interest rate. When `B` is positive, subtract `B` from `\theta_b` and divide by `B` to obtain `r_b`; no rate is defined at zero principal. Equivalently, `\theta_b` is principal multiplied by one plus the bank interest rate whenever that rate is defined.

`d_t` is the early-payment discount, obtained by subtracting the ratio of `w_c` to `w_t` from one. The supported positive cost makes this ratio well-defined.

`\kappa^{nb}`, `\kappa_r^b`, `C`, `R`, `m`, `b_0`, `q_{\mathrm{tr}}`, and `\tau_b` are decision-dependent expressions defined below, not additional input parameters. Superscript `w` denotes a response to the current contract; superscript `*` denotes an optimal contract and its induced quantities.

## Objective

Maximize `\Pi_s` over `w_c` and `w_t`, with every induced quantity constrained to be the retailer’s global best response.

First subtract production cost, calculated by multiplying `c` by `q^w`. Add initial cash sales revenue, calculated by multiplying `w_c` by `q_c^w`. Add expected supplier recovery when demand lies between `\theta_b^w` and `\theta_t^w`: integrate the excess of the demand argument over `\theta_b^w` against `F` across that interval, and multiply the result by one minus `\alpha_t`. Finally add full nominal trade-credit repayment, calculated as the difference between the two thresholds multiplied by survival `\bar F` at `\theta_t^w`.

For the uniform family, the response envelope keeps both thresholds within the demand support. The recovery integral is therefore the square of their difference divided by twice `U`; survival at the upper threshold is one minus that threshold divided by `U`. Substitution gives an exact quadratic objective. The externally financed representation (8) is not substituted as a universal objective.

## Constraint families

All families below are scalar unless an index or function-argument scope is explicitly stated. Conditional branch rules do not restrict contracts outside their stated branch.

### Cash-price production-cost bound

Require `w_c` to be at least `c`. The supplier cannot set the cash price below unit production cost.

### Ordered contract prices

Require `w_t` to be at least `w_c`. Equality permits net terms; a strict difference permits an early-payment discount.

### Credit-price upper bound

Require `w_t` to be no greater than one, the normalized retail price.

### Retailer total-order domain

Within the local retailer optimization, require `q` to be nonnegative. Do not impose the uniform response envelope on all local feasible orders.

### Retailer cash-price quantity domain

Within the local retailer optimization, require `q_c` to be nonnegative and no greater than `q`. This is an inventory-allocation restriction, not an internal-cash budget cap.

### Retailer quantity split

Within the local retailer optimization, require `q_t` to equal the amount remaining after subtracting `q_c` from `q`. Thus every ordered unit belongs to exactly one purchasing category, and `q_t` is nonnegative.

### Retailer threshold domain

Within the local retailer optimization, require `\theta_b` to be nonnegative and `\theta_t` to be no smaller than `\theta_b`.

### Retailer repayment identity

Within the local retailer optimization, obtain `\theta_t` by adding `\theta_b` to the nominal trade-credit obligation, calculated by multiplying `w_t` by the difference between `q` and `q_c`. This is repayment identity (1).

### Unexhausted-cash allocation

If the cash payment, calculated from `w_c` and `q_c`, is strictly below `K`, require `q_t` to be zero. Trade credit is not used while cash remains unexhausted.

### Unexhausted-cash bank threshold

Under the same strict unexhausted-cash condition, require `\theta_b` to be zero. No bank loan is used in this case.

### Conditional competitive bank pricing

If the cash payment is at least `K`, require its excess over `K` to equal the integral of `\hat F_b` from zero to `\theta_b`. This is competitive bank pricing (2), imposed only in the cash-exhausted case.

Equivalently, expected recovery equals principal: add bank recovery in default, obtained by integrating the demand argument against `F` from zero to `\theta_b` and multiplying by one minus `\alpha_b`, to full repayment `\theta_b` multiplied by survival at that threshold. The uniform construction uses this recovery identity to justify endpoint values.

### Retailer global best-response requirement

For every candidate contract, require the five induced response coordinates to attain the retailer’s global maximum over all local choices satisfying the preceding local rules.

When cash payment is strictly below `K`, `\Pi_r` is the integral of `\bar F` from zero to `q`, less cash purchase expenditure obtained from `w_c` and `q`. When cash payment is at least `K`, `\Pi_r` is the integral of `\bar F` from `\theta_t` to `q`, less `K`. Compare both cases; do not optimize only within a predetermined financing regime. Integrals retain their ordinary signed meaning if their limits are reversed.

### Response total-order domain

Require `q^w` to be nonnegative.

### Response cash-price quantity domain

Require `q_c^w` to be nonnegative and no greater than `q^w`.

### Response quantity split

Require `q_t^w` to equal the difference obtained by subtracting `q_c^w` from `q^w`. It is consequently nonnegative.

### Response threshold domain

Require `\theta_b^w` to be nonnegative and `\theta_t^w` to be no smaller than `\theta_b^w`.

### Response repayment identity

Require `\theta_t^w` to equal `\theta_b^w` plus the nominal trade-credit obligation obtained by multiplying `w_t` by the difference between `q^w` and `q_c^w`.

### No-financing transition definition

For a contract at which the inverse is defined, obtain `\kappa^{nb}` by evaluating `\bar F^{-1}` at `w_c` and multiplying the result by `w_c`. For uniform demand, this is `U` multiplied by `w_c` and by one minus `w_c`. It is the cash needed to fund the unconstrained cash-price order.

### Printed bank-transition expression

Define `\kappa_r^b` on the domain of the printed inverses as follows. First evaluate `\hat F_b^{-1}` at the ratio of `w_c` to `w_t`. At that threshold, evaluate `g`, multiply by `\alpha_b`, and subtract from one. Divide `w_c` by the resulting value, evaluate `\bar F^{-1}` at that quotient, and multiply by `w_c`. Finally subtract the integral of `\hat F_b` from zero to the threshold obtained in the first step.

The separately printed branch symbol `\kappa^b` has no independent general definition. Do not silently identify it with `\kappa_r^b`. The uniform construction instead uses the independently derived `\tau_b`.

### Auxiliary response-function definition

For every nonnegative argument at which its denominator is nonzero, define `C` by adding `K` to the integral of `\hat F_b` from zero to that argument, dividing this total by `\hat F_b` at the argument, and subtracting the argument. In the uniform combined-financing block, the denominator is strictly positive.

### No-external-financing total order

When `K` is at least `\kappa^{nb}` for the current `w_c`, require `q^w` to be `\bar F^{-1}` evaluated at `w_c`. For uniform demand, multiply `U` by one minus `w_c` to obtain this order. The lower boundary is included.

### No-external-financing allocation

Under the same no-financing condition, require `q_c^w` to equal `q^w`. All inventory is purchased at the cash price.

### No-external-financing bank threshold

Under the same no-financing condition, require `\theta_b^w` to be zero.

### No-external-financing total threshold

Under the same no-financing condition, require `\theta_t^w` to be zero. There are no external liabilities.

### Bank-only total order

Within the uniform family, when `K` is at least `\tau_b` but strictly below `\kappa^{nb}`, obtain `q^w` by evaluating `\bar F^{-1}` at the following argument: divide `w_c` by one minus the product of `\alpha_b` and `g` evaluated at `\theta_b^w`. The polynomial construction below also covers the zero-threshold boundary without requiring arbitrary endpoint hazard values.

### Bank-only allocation

Under the same bank-only condition, require `q_c^w` to equal `q^w`. No inventory is purchased on trade credit.

### Bank-only total threshold

Under the same bank-only condition, require `\theta_t^w` to equal `\theta_b^w`.

### Bank-only threshold equation

Under the same bank-only condition, multiply `w_c` by the order specified in Bank-only total order, then subtract the integral of `\hat F_b` from zero to `\theta_b^w`. Require the result to equal `K`. This is threshold equation (5). The finite construction enforces its polynomial equivalent on the efficient repayment range.

### Combined-financing bank threshold

Within the uniform family, when `K` is strictly positive and strictly below `\tau_b`, require `\theta_b^w` to be obtained by multiplying `U` by one minus the ratio of `w_c` to `w_t`, then dividing by one plus `\alpha_b`. Net terms therefore permit a zero bank threshold; the regime label does not require a positive bank loan.

### Combined-financing cash-price quantity

Under the same combined-financing condition, add `K` to the integral of `\hat F_b` from zero to `\theta_b^w`, and divide by `w_c` to obtain `q_c^w`. Positive supported cost ensures a positive denominator.

### Combined-financing marginal response

Under the same combined-financing condition, require `w_t` multiplied by `\bar F` evaluated at `\theta_t^w` to equal `\bar F` evaluated at `q^w`. This is the marginal response condition, also numbered (70). Its use here is supported by global-response analysis, not stationarity alone.

### Combined-financing joint response equation

Under the same combined-financing condition, add `\theta_t^w` to `C` evaluated at `\theta_b^w`, and multiply that total by `\bar F` evaluated at `\theta_t^w`. Require this to equal `q^w` multiplied by `\bar F` evaluated at `q^w`. This is equation (6).

In the finite construction, repayment, bank pricing, and the marginal bank condition imply that the first total is `w_t` multiplied by `q^w`. Consequently this family follows exactly from the marginal response family; it is not omitted as an approximation.

### Uniform recovery and transition definitions

These definitions apply only to the registered uniform family and are expressions of current decisions.

- `R`: for a threshold between zero and `U`, subtract from that threshold its square multiplied by one plus `\alpha_b` and divided by twice `U`. This is expected bank recovery.
- `m`: subtract from one the threshold multiplied by one plus `\alpha_b` and divided by `U`. This is the derivative of `R` in the interior and its justified right derivative at zero. At zero it has value one.
- `b_0`: multiply `U` by one minus the ratio of `w_c` to `w_t`, then divide by one plus `\alpha_b`. This is the bank threshold minimizing total repayment at a fixed order when the bank-only restriction does not bind.
- `q_{\mathrm{tr}}`: add `U` multiplied by one minus `w_t` to `w_t` multiplied by `b_0`.
- `\tau_b`: multiply `w_c` by `q_{\mathrm{tr}}`, then subtract `R` evaluated at `b_0`.

The transition `\tau_b` is no greater than `\kappa^{nb}`. It may be negative, in which case the combined-financing interval is empty for positive `K`; do not truncate it to zero. Where the printed inverse expressions are defined, direct substitution establishes agreement between `\tau_b` and `\kappa_r^b` within this uniform family only.

### Uniform induced-response envelope

For uniform responses, require `\theta_t^w` to be no greater than `q^w`, and `q^w` to be no greater than `U`. Also require `\theta_b^w` multiplied by one plus `\alpha_b` to be no greater than `U`.

These are derived properties of global best responses, not additional bounds on all local retailer decisions. They retain the efficient bank-recovery branch and exclude oversized orders that cannot be optimal.

### Uniform endogenous regime selection

Require each of `z_0`, `z_b`, and `z_t` to be binary and require exactly one to have value one. The blocks are closed and may overlap at transition boundaries, but any overlapping labels produce the same economic response. No positive tolerance replaces a strict economic branch boundary.

### Uniform polynomial residual definitions

For every `j` in `J`, define `r_j` unconditionally by the following instructions. All these expressions are at most quadratic because `U` and `\alpha_b` are fixed.

- `r_1`: subtract `U` multiplied by one minus `w_c` from `q^w`.
- `r_2`: subtract `q^w` from `q_c^w`.
- `r_3`: use `\theta_b^w` itself.
- `r_4`: use `\theta_t^w` itself.
- `r_5`: subtract the product of `w_c` and `q^w` from `K`.
- `r_6`: subtract `q^w` from `q_c^w`; this deliberately duplicates `r_2` for a different block.
- `r_7`: subtract `\theta_b^w` from `\theta_t^w`.
- `r_8`: multiply `w_c` by `q^w`, then subtract `K` and `R` evaluated at `\theta_b^w`.
- `r_9`: multiply one minus the ratio of `q^w` to `U` by `m` evaluated at `\theta_b^w`. From this subtract `w_c` multiplied by one minus the ratio of `\theta_b^w` to `U`.
- `r_{10}`: multiply `w_t` by `m` evaluated at `\theta_b^w`, then subtract `w_c`.
- `r_{11}`: use the same definition as `r_{10}`, with a separate residual for the combined block.
- `r_{12}`: multiply `w_c` by `q_c^w`, then subtract `K` and `R` evaluated at `\theta_b^w`.
- `r_{13}`: multiply `w_t` by one minus the ratio of `\theta_t^w` to `U`; from this subtract one minus the ratio of `q^w` to `U`.

### Uniform exact response activation

If `z_0` has value one, require `r_1`, `r_2`, `r_3`, and `r_4` to be zero, and require `r_5` to be nonnegative.

If `z_b` has value one, require `r_6`, `r_7`, `r_8`, and `r_9` to be zero, and require `r_{10}` to be nonnegative.

If `z_t` has value one, require `r_{11}`, `r_{12}`, and `r_{13}` to be zero.

These are thirteen linear indicator constraints on residual variables. The residual definitions contain the nonlinear expressions. Inactive residuals retain their definitions but receive no sign or zero requirement from that inactive block. No arbitrary big-M constant or quadratic indicator is needed.

## Why the finite response construction is exact

For uniform demand, expected bank recovery increases up to the threshold obtained by dividing `U` by one plus `\alpha_b`. An inefficient larger repayment threshold can be replaced by a smaller threshold realizing the same principal. Whenever retailer surplus is positive, this improves the retailer’s payoff. Orders above `U` and total repayment thresholds at or above the order cannot be globally optimal at a cash price below one. These arguments establish the response envelope without changing the original local domains.

At a fixed order after cash exhaustion, substitute competitive bank pricing into the repayment identity. The resulting total repayment is strictly convex in the efficient bank threshold. Its unconstrained minimizer is `b_0`; if insufficient principal is needed to reach that threshold, the bank-only principal condition binds instead.

After minimizing repayment at each order, the retailer’s marginal payoff strictly decreases through the internally financed and bank-only regions. It also strictly decreases through the combined region when `w_t` is below one. When `w_t` is one, the combined-region marginal payoff is strictly negative, so there is no optimal flat segment. Payoff and marginal payoff agree at the regime junctions. The resulting order, financing allocation, and thresholds are unique.

At the no-financing boundary, the bank-only and no-financing blocks give the same zero-bank-threshold response. At the bank-to-trade-credit boundary, the bank-only and combined blocks give the same order with zero trade-credit quantity. This justifies the closed indicator blocks. When `w_c` is one, price ordering forces `w_t` to be one, and the unique retailer optimum has all five response coordinates zero.

## Reconstruction and scope safeguards

A finite implementation uses variable bounds for prices and response nonnegativity, the shared price-ordering, allocation, repayment, envelope, and regime-selection rows, all thirteen residual definitions, and all thirteen activations. This gives twenty-three variables, including three binaries, and thirty-five constraint objects excluding bounds: fourteen ordinary linear rows, eight quadratic rows, and thirteen linear indicators. The objective is quadratic. A Gurobi implementation must enable nonconvex quadratic optimization; no solver execution or performance guarantee is asserted.

`B`, `d_t`, and `r_b` are reports, not fixed inputs. No zero-principal value is assigned to `r_b`. No arbitrary endpoint value of `f` or zero-denominator convention is added.

The threshold set `\Theta` and smaller-root quantity function `Q` belong to conditional external-financing analysis and do not replace the price-domain model. Derivative and necessary-optimality conditions (9) through (13) are not imposed on every feasible contract. The operative combined-financing bank marginal uses the ratio of cash price to credit price, as in condition (69), not its complement. The undefined general symbol `\kappa^b` remains distinct from the printed `\kappa_r^b`; the uniform transition is justified independently.

Retailer participation extensions, price-only comparison models, empirical regressions, and artificial replications of products or demand scenarios are outside this model.
