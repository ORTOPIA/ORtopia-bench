# FP purchase subsidy with endogenous pricing

## Scenario and model scope

A sponsor, such as a government or an international agency, has a fixed budget for increasing consumption of a socially beneficial product. Examples include food, health products, and environmentally beneficial products. Demand is uncertain and depends on the selling price. A for-profit firm controls both the quantity brought to market and the selling price.

The sponsor first chooses a purchase subsidy paid for every unit the firm brings to market, including units that remain unsold. After observing the subsidy, the firm chooses its price and distribution quantity to maximize expected profit. Both firm decisions precede demand realization. The sponsor seeks to maximize the expected consumption resulting from those profit-maximizing decisions.

The selected formulation uses the finite best responses of the original expected-profit problem. Its registered demand input is a continuous uniform distribution whose support depends on price. This is a specified family of admissible input data, not a claim about an empirical demand distribution. The firm's price remains endogenous, and its quantity comparison domain remains uncapped.

## Sets and indices

The admissible price interval, `[\underline p,\bar p]`, is the complete closed real interval with lower endpoint `\underline p` and upper endpoint `\bar p`. Both endpoints are included. This continuous decision domain is not a discrete index set.

The labels `F` and `P` identify the for-profit firm and the purchase subsidy, respectively. They are not index sets. There are no product, time, or scenario indices in this formulation.

The symbol `x` is a real demand threshold and the integration argument for expected sales. The symbol `\theta` is the probability argument and integration argument for inverse survival. In the global optimality definition, `u` and `z` denote a candidate price and quantity, while `v` and `w` denote an arbitrary competing price and quantity. These are comparison arguments, not additional decisions.

## Parameters and demand definitions

The primary numerical data are:

- `\underline p`: the fixed lower admissible selling price, measured in money per product unit.
- `\bar p`: the fixed upper admissible selling price, in the same units.
- `c`: the marginal cost of each unit brought to market, including unsold units.
- `b`: the sponsor's available budget, measured in money. It is distinct from endogenous expenditure `b_{FP}(r_P)`.
- `A`: the support intercept of the registered uniform demand law, measured in product units.
- `B`: the positive coefficient describing how the demand-support endpoint decreases with price, measured in product units per unit of price.

These six inputs are finite rational-valued numbers. The registered family requires `c` and `B` to be strictly positive, `\underline p` to be strictly greater than `c`, and `\bar p` to be at least `\underline p`. It also requires `A` to be strictly greater than the product of `B` and `\bar p`, and `b` to be nonnegative. These are restrictions on the selected input family. Equal price endpoints and a zero budget are permitted.

For each admissible price `p`, the abbreviation `U(p)` means the amount obtained by subtracting the product of `B` and `p` from `A`. It is a strictly positive data function, not a decision variable.

The demand quantities and functions are defined as follows:

- `D(p)` is uniformly distributed between zero and `U(p)`. The demand family is fixed as input, although the firm chooses the price at which it is evaluated. Demand is continuous, nonnegative, nondegenerate, and bounded at every admissible price.
- `F_D(x,p)` is the cumulative distribution function of `D(p)`. For any admissible `p`, it returns zero when `x` is nonpositive, returns `x` divided by `U(p)` when `x` lies strictly between zero and `U(p)`, and returns one when `x` reaches or exceeds `U(p)`.
- `\bar F_D(x,p)` is the survival function, obtained by subtracting `F_D(x,p)` from one. It therefore returns one at nonpositive thresholds, one less the quotient of `x` and `U(p)` inside the support, and zero at or above the upper support endpoint.
- `\bar F_D^{inv}(\theta,p)` is the inverse of survival restricted to the demand-support interval. Its probability argument `\theta` must lie between zero and one, inclusive. It returns `U(p)` multiplied by the difference between one and `\theta`. At probability zero it returns `U(p)`; at probability one it returns zero. Arguments outside this probability range are rejected, not clipped. No inverse convention for other demand laws is introduced.
- `\mu_D(p)` is the expectation of `D(p)`. For this uniform family it is half of `U(p)`.
- `\bar d(p)` is the finite upper endpoint of demand support. For this family it is `U(p)`. It is not an upper bound on the firm's quantity decision.
- `d` denotes realized demand. If a realization is supplied for a realized-profit diagnostic, it must be nonnegative and no greater than `U(p)` at the price actually evaluated. Checking its support only at the lowest admissible price is insufficient. This diagnostic condition does not restrict the optimization decisions.

All derived demand functions must come from the same `A` and `B`; they cannot be specified independently. Mean and support functions remain mathematically defined even when their optional serialized descriptors are absent. Those descriptors are required when full-cost diagnostics are requested, and a supplied realization is required when realized-profit diagnostics are requested. Both diagnostic requests are optional and default to false.

Expectations use the complete continuous distribution. Only the marginal demand law at the evaluated price is needed; no joint distribution or independence assumption across different prices is required.

## Decision variables and objective

There are exactly three original scalar continuous decisions:

- `r_P` is the sponsor's subsidy per unit brought to market.
- `p` is the firm's selling price.
- `q` is the firm's distribution quantity.

There are no integer or binary decisions. The response functions, expected consumption, expenditure, and profit are endogenous evaluations rather than independent input parameters or additional independent decisions.

The sponsor maximizes `s_{FP}^{*}(r_P)`, the expected consumption induced by the firm's selected optimal price and quantity. The choice must satisfy the sponsor budget and all response requirements below. The sponsor's objective concerns consumption; the firm's separate objective concerns expected profit.

## Constraint families and defining relationships

### Sponsor budget

At the chosen scalar subsidy `r_P`, induced expenditure `b_{FP}(r_P)` must not exceed the fixed budget `b`. Expenditure is assessed on the firm's selected distribution quantity, including units not sold. This restriction applies to the sponsor's induced outcome and does not restrict the quantities considered in the firm's profit comparisons.

### Subsidy domain

The scalar decision `r_P` may be any finite nonnegative real number in its declared domain. No upper subsidy bound is imposed as a primitive domain constraint. Whether a subsidy admits a finite firm response is determined by the original-profit optimality requirement below.

### Firm quantity domain

The scalar decision `q` may be any finite nonnegative real number. The firm must be allowed to compare quantities above `\bar d(p)` as well as quantities within demand support. There is no quantity cap and no integrality restriction.

### Firm price domain

The scalar decision `p` must belong to the entire admissible price interval, including `\underline p` and `\bar p`. No price grid or additional price restriction is imposed. Positive prices follow from the registered input conditions.

### Printed optimal price response and its uniform evaluation

This response is defined for the registered inputs when `r_P` lies between zero and `c`, inclusive. For each candidate admissible price `p`, subtract `r_P` from `c` and divide by `p`. Integrate `\bar F_D^{inv}(\theta,p)` with respect to `\theta` from that quotient to one, and multiply the resulting integral by `p`. The response `p_{FP}^{*}(r_P)` is the smallest price attaining the global maximum of this quantity over the complete price interval.

Its exact uniform-family evaluation proceeds as follows. Multiply the difference between `c` and `r_P` by eight, `A`, and `B`; add the square of `A`; take the nonnegative square root; then add `A`. Divide this final sum by four times `B`. If the resulting value is below `\underline p`, use `\underline p`; if it is above `\bar p`, use `\bar p`; otherwise retain it. This yields the unique optimal price for the registered family. Restricting this price to the original interval does not authorize clipping probability arguments. No inverse evaluation is performed when the finite response set is empty.

### Printed optimal quantity response and its uniform evaluation

For registered inputs and a subsidy between zero and `c`, inclusive, `q_{FP}^{*}(r_P)` is obtained by evaluating `\bar F_D^{inv}(\theta,p)` at the selected price `p_{FP}^{*}(r_P)`, with probability argument given by the difference between `c` and `r_P` divided by that selected price.

Equivalently, subtract `B` times the selected price from `A`, then multiply that support length by one less the same probability argument. At a subsidy equal to `c`, the response is the support endpoint. At that subsidy, all quantities at or above the support endpoint yield the same maximal profit at the selected price, so the smallest-optimizer rule selects the endpoint. This result follows from optimizing over the uncapped quantity domain.

### Link firm price decision to response

At the sponsor's chosen subsidy, the firm's decision `p` must equal `p_{FP}^{*}(r_P)`. The price therefore remains an endogenous optimal response, including when the exact analytic evaluation is used.

### Link firm quantity decision to response

At the sponsor's chosen subsidy, the firm's decision `q` must equal `q_{FP}^{*}(r_P)`. The induced distribution quantity must be the selected profit-maximizing response.

### Expected-sales definition

For every nonnegative finite `q` and every admissible `p`, `\hat s(q,p)` is the integral of `\bar F_D(x,p)` with respect to `x` from zero to `q`. It is also the expected value of the smaller of `q` and `D(p)`, so it measures expected sales and consumption.

For the uniform family, when `q` is no greater than `U(p)`, calculate its square, divide that square by twice `U(p)`, and subtract the quotient from `q`. When `q` is at least `U(p)`, expected sales are half of `U(p)`. The two descriptions agree at the support endpoint. This definition covers the whole nonnegative quantity domain and does not impose a quantity limit.

### Induced consumption definition

For registered inputs and a subsidy between zero and `c`, inclusive, `s_{FP}^{*}(r_P)` is `\hat s(q,p)` evaluated at `q_{FP}^{*}(r_P)` and `p_{FP}^{*}(r_P)`.

Its exact uniform evaluation first subtracts `B` times the selected price from `A` and takes half of that amount. Separately, divide the difference between `c` and `r_P` by the selected price, square the quotient, and subtract it from one. Multiply these two resulting amounts. This endogenous consumption value is the sponsor's objective.

### Induced expenditure definition

Whenever a finite selected response exists, `b_{FP}(r_P)` is the product of `r_P` and `q_{FP}^{*}(r_P)`. Thus the sponsor pays for all units brought to market. Expected sales do not replace distribution quantity in this accounting definition.

### Fixed-price quantity-response construction

For every admissible `p` and every subsidy between zero and `c`, inclusive, `q_{FP}(r_P,p)` is the inverse-survival quantity at that price, using the difference between `c` and `r_P` divided by `p` as its probability argument. The registered input conditions make the denominator positive and the probability argument valid throughout this scope.

For uniform demand, subtract `B` times `p` from `A`, and multiply the result by one less that probability argument. Equivalently, at this quantity response, subtracting `p` times the survival probability at that quantity from `c` recovers `r_P`. This construction supplies the quantity optimum for each candidate price; it does not fix the firm's price or replace the endogenous-price problem.

### Realized-profit definition

For finite admissible decisions and realized demand `d`, `\pi_P(q,p,d,r_P)` consists of sales revenue, less distribution cost, plus purchase-subsidy receipts. Sales revenue is `p` multiplied by the smaller of `q` and `d`. Distribution cost is `c` multiplied by `q`, and subsidy receipts are `r_P` multiplied by `q`. The minimum operation in the realized-sales term means taking the smaller of its two arguments. This identity imposes neither a break-even requirement nor a loss-probability restriction.

### Firm expected-profit definition

For every nonnegative finite `q`, admissible `p`, and nonnegative finite `r_P`, `\phi(p,q,r_P)` is the expectation of `\pi_P(q,p,d,r_P)` when demand is distributed as `D(p)`.

Equivalently, multiply the integral of `\bar F_D(x,p)` from zero to `q` by `p`, and subtract `q` multiplied by the difference between `c` and `r_P`. At a fixed subsidy, the firm maximizes this expected profit over the complete admissible price interval and all nonnegative finite quantities. The sponsor's budget is not part of that comparison domain.

### Original-profit finite-best-response interpretation

For every nonnegative finite `r_P`, `\mathcal B(r_P)` is the set of all finite candidate firm choices whose price `u` is admissible and whose quantity `z` is nonnegative, and whose expected profit is at least as large as that of every competing admissible price `v` and nonnegative finite quantity `w`. Both candidate and competing profits are evaluated using `\phi(p,q,r_P)` with the same fixed subsidy. This is global optimality over the full firm domain.

The operator `\operatorname{sel}_{\min}` first selects the smallest optimal price in `\mathcal B(r_P)` and then the smallest optimal quantity at that price. The firm's decisions `p` and `q` must be those selected values. For the registered family, the optimal price is unique. An empty best-response set has no selected outcome and cannot supply a feasible sponsor outcome.

Under the registered input conditions, this set is nonempty exactly when the nonnegative subsidy does not exceed `c`. At larger subsidies, once distribution covers all demand, expected sales revenue is `p` times `\mu_D(p)`, while the remaining quantity-dependent profit is the excess of `r_P` over `c` multiplied by `q`. Increasing quantity then increases profit without bound. The absence of a finite response follows from original-profit optimality; it is not an added subsidy cap or a quantity restriction.

## Full-cost boundary and interpretive qualifications

The symbol `p_\mu` denotes the smallest admissible price maximizing price multiplied by mean demand. For the registered family, divide `A` by twice `B`, then restrict the result to the original price interval by using the nearest endpoint if necessary. At a subsidy equal to `c`, the selected price is `p_\mu`, the selected quantity is `\bar d(p_\mu)`, expected consumption is `\mu_D(p_\mu)`, and expenditure is `c` multiplied by `\bar d(p_\mu)`.

For this registered family, selected quantity, induced consumption, and induced expenditure are continuous and strictly increasing as subsidy rises from zero to `c`; selected price is continuous and nonincreasing. Consequently, if `b` covers full-cost expenditure, the unique optimal subsidy is `c`. Otherwise, the optimal subsidy is the unique value below `c` whose induced expenditure equals `b`; a zero budget gives a zero subsidy. These are analytic characterizations of the specified model.

A conflicting printed extension assigns the support-endpoint quantity `\bar d(p)` and price `p_\mu` to subsidies at or above full cost, retaining `p` as printed in the quantity statement. Its assertion of a finite response above `c` conflicts with the uncapped original profit problem. That conflict remains unresolved. The selected finite-best-response interpretation does not implement that extension, add a quantity cap, extend inverse survival outside its probability range, or claim equivalence to the conflicting assertion.

No hazard-order premise is a feasibility constraint. The printed conditional monotonicity discussion concerns subsidies from zero through `c`, but its parenthetical describes a hazard rate decreasing with `p`, whereas its proof requires the ratio of survival at `x` to survival at `q` to increase with `p` whenever `x` is smaller than `q`. These directions conflict: for positive differentiable survival, a hazard decreasing with price makes that ratio decrease. Neither reading is imposed on this model. The uniform-family response and monotonicity characterizations follow from its specified demand law and original-profit optimization.

The formulation uses exact expectations and exact uniform-family response evaluations, without demand sampling or decision discretization. An implemented exact algebraic adapter or an exact Gurobi encoding is not established by these mathematical definitions.
