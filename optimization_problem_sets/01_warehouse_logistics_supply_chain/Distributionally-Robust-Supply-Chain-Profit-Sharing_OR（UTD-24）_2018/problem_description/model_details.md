# Model M: Common-information profit sharing, final `\alpha` formulation

## Scenario and selected model

A supplier and a retailer negotiate a profit-sharing agreement when selling price and demand are uncertain. Both parties know the same first and second moments of these quantities, but their joint probability distribution is unknown. They evaluate decisions against the worst distribution consistent with that information. Price and demand may be dependent.

The interaction has three stages. First, the retailer chooses the supplier’s profit share `\gamma`. Second, the supplier chooses the unit wholesale price `w`. Third, the retailer chooses capacity `Q`. The supplier incurs unit cost `f`. The wholesale payment `c(Q)` is the product of `w` and `Q`, and unused capacity has zero salvage value.

The selected final model is a scalar nonconvex nonlinear maximization in `\alpha`. The wholesale price, capacity, and profit share are eliminated decision roles recovered from this scalar. The closed-form capacity response and the global supplier response determine the interpretation and interval construction. They do not introduce additional independent outer decisions.

## Sets and indices

`\Phi(\boldsymbol{\Sigma}_0)` is the distributional ambiguity set. It contains every joint probability law of nonnegative scalar selling price `P_s` and nonnegative scalar demand `D` whose five prescribed first and second moments match `\boldsymbol{\Sigma}_0`. No independence assumption or parametric distribution is imposed.

All decisions and moment quantities are scalar, apart from the moments matrix. There are no product, period, scenario, network, or replication indices. Worst-case expectations range over the entire ambiguity set. A finite-support distribution used to certify moment realizability does not restrict that set to its support points.

## Parameters and defining relationships

### Shared moment information

`\boldsymbol{\Sigma}_0` is the fixed three-by-three moments matrix shared by both parties. Its row and column order is selling price, demand, and the constant one. The notation `\boldsymbol{\Sigma}` denotes the moments matrix of a candidate joint law; membership in `\Phi(\boldsymbol{\Sigma}_0)` requires that matrix to match the prescribed matrix.

The entries have the following meanings:

- `E(P_s^2)` is the raw second moment of selling price, occupying the first diagonal entry.
- `E(D^2)` is the raw second moment of demand, occupying the second diagonal entry.
- The third diagonal entry is one.
- `E(P_sD)` is the raw price-demand cross moment, occupying the first-row second-column entry and its symmetric counterpart.
- `E(P_s)` is mean selling price, occupying the first-row third-column entry and its symmetric counterpart.
- `E(D)` is mean demand, occupying the second-row third-column entry and its symmetric counterpart.

All entries are finite. The matrix is symmetric, positive semidefinite, and entrywise nonnegative. It must be realizable by actual nonnegative random quantities; the listed matrix properties alone are not asserted to provide a complete realizability test. Each raw second moment is at least the square of its corresponding mean. The square of `E(P_sD)` cannot exceed the product of the two raw second moments. The cross moment is neither a covariance nor an assumed product of means.

`\sigma(D)` is the nonnegative square root obtained by subtracting the square of `E(D)` from `E(D^2)`. A negative variance indicates invalid data and must not be clipped. `\beta` is one quarter of `E(P_s^2)`. These quantities and all five moments are derived from `\boldsymbol{\Sigma}_0`, rather than independently supplied parameters.

One possible realizability certificate is a nonempty finite collection of nonnegative price-demand pairs with strictly positive probabilities totaling one. Their probability-weighted prices, demands, squared prices, squared demands, and price-demand products must reproduce the five prescribed moments. Such a certificate establishes the existence of an admissible law without changing the worst-case distributional problem.

### Cost and wholesale-price threshold

`f` is the fixed, finite, nonnegative supplier cost per unit of capacity.

`w^{UB}` is a derived wholesale-price threshold. Construct it as follows. Multiply `E(P_s^2)` by `E(D^2)`, subtract the square of `E(P_sD)`, and take the nonnegative square root. Multiply this square root by `\sigma(D)`. Subtract that result from the product of `E(P_sD)` and `E(D)`, then divide the difference by `E(D^2)`. Add `E(P_s)` and halve the result.

This construction requires a positive `E(D^2)` and a nonnegative square-root argument for numerical evaluation. The mandatory input premise is that `w^{UB}` strictly exceeds `f`. No replacement threshold is supplied when its denominator is zero.

### Globally constructed interval endpoints

`w_0` is the supplier’s global optimal wholesale response when the supplier’s profit share is zero. To construct it, maximize the product of the wholesale margin and the capacity response over every wholesale price from `f` through `w^{UB}`, including both endpoints. The margin is obtained by subtracting `f` from `w`; the response is `Q(w)` defined below. The stated response analysis places `w_0` strictly above `f` and no higher than `w^{UB}`.

A stationary point alone does not define `w_0`. Its construction requires global comparison over the full supplier interval. On the regular input subset described below, the supplier’s no-sharing objective is strictly concave and its maximizer is unique. Outside that subset, any unresolved nonuniqueness or undefined response must be reported without inventing a wholesale-price selection rule.

The printed endpoint symbols `w_u` and `w_l` have no separately stated definitions. The selected specification supplies a derived identification: `w_u` takes the constructed value of `w_0`, and `w_l` takes the value of `f`. This follows by applying the order-reversing wholesale-price transformation to the stated price range from `f` through `w_0`. These are derived execution aliases, not independently sampled bounds or separately printed definitions. In particular, `w^{UB}` cannot replace `w_u` merely for convenience.

`Q_l` is the capacity response evaluated at `w_0`. `Q_u` is the capacity response evaluated at `f`. These are response endpoints, distinct from the wholesale-price endpoint symbols.

## Decision variables and response meanings

`\alpha` is the sole independent continuous outer decision. It is the transformed wholesale price, not a profit share. For a specified `w`, `\alpha(w)` is obtained by subtracting `w` from half of `E(P_s)`.

`w` is the continuous stage-two wholesale-price decision. Its selected supplier-response domain runs from `f` through `w^{UB}`, with both endpoints included. The constructed outer interval corresponds to wholesale prices from `f` through `w_0`.

`Q` is the continuous, nonnegative stage-three capacity decision, with no separately specified finite upper bound. `\gamma` is the continuous stage-one supplier profit-share decision. The final response analysis uses shares from zero through one. These response domains describe the eliminated decisions; they are not additional outer constraints.

Before taking a worst case over distributions, `\Pi` is expected sales revenue less the wholesale payment. Sales revenue is selling price multiplied by the smaller of capacity and realized demand. The retailer’s payoff `\Pi_R` is `\Pi` multiplied by the portion remaining after subtracting `\gamma` from one. The supplier’s payoff `\Pi_S` is its share of `\Pi` plus the wholesale margin multiplied by capacity.

For a fixed wholesale price, `Q(w)` denotes a globally optimal nonnegative capacity for worst-case expected sales revenue less the wholesale payment. The worst-case expectation takes the infimum over `\Phi(\boldsymbol{\Sigma}_0)`. `\Pi(w)` denotes the corresponding optimal value. These definitions explain the response functions; the selected outer formulation uses their specified closed forms.

For wholesale prices no greater than `w^{UB}`, construct the closed-form response by subtracting the square of `\alpha(w)` from `\beta` and taking its positive square root. Divide the product of `\alpha(w)` and `\sigma(D)` by that square root, then add `E(D)` to obtain `Q(w)`, also denoted `Q^*` when describing the optimal capacity response.

The associated value `\Pi(w)`, also denoted `\Pi_{wst}`, is obtained by multiplying `\alpha(w)` by `E(D)`, subtracting the product of `\sigma(D)` and the same square root, and adding half of `E(P_sD)`.

The positive-response expression requires `\beta` to exceed the square of the applicable transformed price. At `w^{UB}`, retain the closed-form capacity branch wherever defined, together with the separate statement that profit is zero. Above `w^{UB}`, capacity is zero and the supplier payoff is stated to be zero. Retailer-response profit is stated to be zero at and above the threshold. Any disagreement between applicable expressions must be reported rather than resolved by replacing a boundary value.

`\Pi_1(w)` is the wholesale margin multiplied by `Q(w)`. For a fixed share, `\Pi_S(w,\gamma)` adds to this margin profit the product of `\gamma` and `\Pi(w)`. The response `w(\gamma)` is a global maximizer of that supplier payoff over the entire closed supplier interval. At unit share, the response is `f`; for shares below one and at least zero, the stated response strictly exceeds `f`.

## Objective

Maximize the retailer’s final profit over the scalar decision `\alpha`. There is no sum over an index set. Evaluate the objective through the following arithmetic in words, preserving every factor:

1. Subtract the square of `\alpha` from `\beta`. Take the positive square root of this radicand.
2. Form the capacity factor by dividing the product of `\alpha` and `\sigma(D)` by that square root and adding `E(D)`.
3. Form the wholesale-margin factor by subtracting `f` and `\alpha` from half of `E(P_s)`.
4. Multiply the wholesale-margin factor by `\sigma(D)` and `\beta`. Divide this numerator by the product of the capacity factor and the radicand raised to the power three halves.
5. Form the profit factor by multiplying `\alpha` by `E(D)`, subtracting the product of `\sigma(D)` and the square root from the first step, and adding half of `E(P_sD)`.
6. Multiply the fraction from the fourth step by the profit factor from the fifth step. This is the quantity maximized.

The fraction represents the retailer’s retained share in the final response expression, and the profit factor represents the associated worst-case profit. The objective retains its stated closed-interval scope. No cancellation at undefined points, limiting-value extension, or endpoint objective replacement is supplied.

## Constraint

### Printed alpha interval with derived execution endpoints

This is the sole explicit outer constraint family, applying to the single scalar `\alpha`. Its lower endpoint is obtained by subtracting `w_u` from half of `E(P_s)`. Its upper endpoint is obtained by subtracting `w_l` from half of `E(P_s)`. Both endpoints are included.

Using the derived execution aliases, the lower endpoint therefore subtracts the globally constructed `w_0`, while the upper endpoint subtracts `f`. The constraint restricts the transformed decision to the image of the stated wholesale-price range and contains two scalar bound restrictions. It must retain the entire closed interval. Response validation, recovered-share bounds, and regular-input checks do not become additional outer constraints.

## Recovery, inversion, and endpoint conventions

For an optimizer `\alpha^*`, obtain `w^*` by subtracting `\alpha^*` from half of `E(P_s)`. Obtain `Q^*` by evaluating the objective’s capacity factor at `\alpha^*`. Obtain `\gamma^*` by subtracting from one the fraction described in the fourth objective step, evaluated at `\alpha^*`. This recovery retains the same denominator and closed-interval scope as the stated expression.

The inverse response `\alpha(Q)` is also specified. When `Q` is at least `E(D)`, divide the square root of `\beta` by the square root of one plus the square of the following quotient: `\sigma(D)` divided by the difference obtained by subtracting `E(D)` from `Q`. When `Q` is below `E(D)`, use the negative of that quantity. Obtain `w(Q)` by subtracting `\alpha(Q)` from half of `E(P_s)`.

The branch containing capacity equal to mean demand includes a zero denominator in this inverse expression, and no value at that equality is supplied. The direct capacity response remains available without using this inverse: a zero transformed price gives mean demand whenever the direct response denominator is defined.

The response analysis places `Q` between `Q_l` and `Q_u`, including both endpoints, and places `w(Q)` between `f` and `w_0`. For capacity strictly between the quantity endpoints, obtain `\gamma(Q)` by using the same fraction as in share recovery, replacing the transformed price with `\alpha(Q)` and the capacity factor with `Q`, then subtracting that fraction from one.

Separate endpoint choices assign zero supplier share at `Q_l` and unit supplier share at `Q_u`. The stated response associates zero share exactly with wholesale price `w_0`, and unit share exactly with wholesale price `f`. These endpoint statements do not authorize overwriting the general recovery expression or the objective if their values disagree.

At unit supplier share, the retailer receives zero profit share and is indifferent on that payoff. The Strong Stackelberg Equilibrium convention requires the retailer, among its optimal capacity decisions, to select one maximizing the supplier’s payoff. This convention does not supply a wholesale-price tie rule.

For an interior supplier response, the first-order condition sets the derivative of the supplier payoff with respect to wholesale price to zero. Equivalently, `\gamma(Q)` is the negative of the derivative of `\Pi_1(w)` divided by the derivative of `\Pi(w)`, both evaluated at `w(Q)`. The derivative of the capacity response is the negative of the product of `\beta` and `\sigma(D)` divided by the response radicand raised to the power three halves. The derivative of `\Pi(w)` is negative `Q(w)`. The derivative of `\Pi_1(w)` adds `Q(w)` to the wholesale margin multiplied by the capacity derivative. Consequently, the supplier-payoff derivative adds the retailer’s retained share multiplied by `Q(w)` to the wholesale margin multiplied by the capacity derivative.

The first-order condition is necessary but potentially insufficient. The assertion that the recovered share induces the desired supplier response is retained with that qualification. Establishing an actual global response requires comparison with all competing supplier choices, including endpoints; such verification is not another outer constraint.

## Domain and completeness qualifications

Every derived quantity must agree with its defining dependency. A complete numerical interval requires successful global construction of `w_0` and both derived endpoint aliases. Missing or unsupported endpoint construction does not permit a fallback interval.

A regular input subset supports the stated global construction: demand has strictly positive standard deviation, `\beta` is positive, the threshold is defined and exceeds `f`, and the closed-form capacity is defined and strictly positive throughout the entire supplier interval. To check its radical throughout that interval, evaluate the transformed wholesale price at both supplier endpoints, take the larger squared value, and subtract it from `\beta`; the result must be positive. Positivity of the capacity response at `w^{UB}` then establishes positive capacity throughout that interval. On this subset the no-sharing supplier objective is strictly concave, ensuring a unique global `w_0`.

These regularity conditions restrict the supported input construction; they do not add universal model constraints or shorten either decision interval. Degenerate moments retain their original meaning, with undefined evaluations or unresolved response selection explicitly reported. No positive tolerance, clipped radical, omitted endpoint, or zero-denominator convention is introduced. The same denominator checks apply across the entire constructed outer interval, including its endpoints. The response and recovery statements remain subject to their stated scopes and consistency qualifications.

## Scope of the supplied results

Each case solves Model M under common information. Capacity and the contract decisions are recovered from the same profit-sharing relation, with endpoints evaluated under equation (22). The supplied cases have positive demand variance and satisfy the required denominator conditions. Numerical optimality uses the attainable retailer profit and a global upper bound at the stated tolerance.
