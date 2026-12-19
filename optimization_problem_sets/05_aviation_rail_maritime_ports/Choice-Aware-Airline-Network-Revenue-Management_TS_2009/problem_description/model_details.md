# Affine Approximate Dynamic Programming for Network Revenue Management with Customer Choice

## Scenario and selected formulation

An airline manages a network of flight legs with limited seat inventories. Each saleable product combines a flight itinerary with a fare class. Selling a product earns its fare and consumes seats on the legs used by that product. Because customers choose among the products currently offered, opening or closing one product can affect demand for other products.

The booking horizon contains discrete periods. In each period, either one customer arrives or no customer arrives. An arriving customer chooses an offered product or makes no purchase according to fixed, offer-set-dependent probabilities. The operational problem is to manage offers over time while accounting for the future revenue potential of remaining capacity.

The selected formulation is printed D1, consisting of objective (6), the complete inequality family (7), and fixed terminal affine coefficients. It is a finite continuous linear program that constructs an affine approximation to the dynamic-programming value function. It is not an exact reformulation of the original dynamic program. The optimized quantities are affine coefficients, not offer decisions or state probabilities. No experimental monotonicity restrictions, dual formulation, decomposition model, or particular customer-choice model is included.

## Sets and indices

- **Flight legs:** `i` indexes all flight legs, from one through `m`.
- **Products:** `N` is the complete product universe, containing the product indices from one through `n`. The index `j` identifies a product.
- **Decision periods:** `t` ranges from the first period through `\tau`, counted forward. The period immediately after `\tau` is the terminal period and contains fixed coefficients only.
- **States:** `X` is the full Cartesian product of the leg-specific integer capacity ranges. For leg `i`, the coordinate can be any integer from zero through `c_i`, inclusive. A state `x` is a vector with `m` coordinates, and `x_i` is the number of unsold seats on leg `i` at the beginning of a period. The initial state is `c`.
- **State-feasible products:** `N(x)` contains exactly those products in `N` for which the available quantity `x_i` is at least the required quantity `a_{ij}` on every leg `i`.
- **Offer sets:** `S` ranges over every subset of `N(x)` for each state `x`. The empty offer set is included and means that no product is offered. The symbol `\varnothing` denotes that empty set.

Every period, every state in `X`, and every feasible offer set at that state indexes a separate Bellman inequality. States are not restricted to those reachable from `c`. Neither `x` nor `S` is a decision variable of D1.

## Parameters and fixed inputs

### Network, capacities, and revenues

- `m` is the positive integer number of flight legs.
- `n` is the positive integer number of products.
- `\tau` is the positive integer number of decision periods.
- `c` is the initial capacity vector, with one entry `c_i` for each leg. Each `c_i` is a nonnegative integer. Zero capacity is permitted.
- `A` is the resource-consumption matrix, with `m` rows and `n` columns. Its entry `a_{ij}` is the nonnegative integer amount of capacity consumed on leg `i` by a purchase of product `j`. The row `A_i` contains the consumption amounts for leg `i` across all products. The column `A^j` contains the consumption amounts for product `j` across all legs.
- `f_j` is the finite real fare or revenue coefficient for product `j`, specified for every product in `N`. The selected formulation imposes no universal sign restriction on these coefficients.

The matrix `A` is not required to be binary. A consumption entry may exceed the corresponding initial capacity; such a product is simply excluded from `N(x)` whenever the required capacity is unavailable. No requirement that each product consume a positive total quantity is added.

### Arrival and choice probabilities

- `\lambda` is the probability of one customer arriving in a period. It lies between zero and one, inclusive. The probability of no arrival is the remainder after subtracting `\lambda` from one.
- `P_j(S)` is the probability that an arriving customer chooses product `j` when the offer set is `S`. It is supplied for every subset `S` of `N` and every product `j` belonging to that subset. Each probability lies between zero and one, inclusive. For each offer set, the total of its product-choice probabilities must not exceed one.
- `P_0(S)` is the conditional probability of no purchase given an arrival and offer set `S`. For every subset of `N`, it is obtained by subtracting the total of `P_j(S)` over all offered products from one. It is derived, not independently chosen. For the empty offer set, it is one.

The unconditional probability of purchasing an offered product is obtained by multiplying `\lambda` by `P_j(S)`. These probabilities depend on the offer set, but not on the period or the state beyond the offer set. No multinomial-logit specification, product-independence assumption, or additional cross-offer-set restriction is imposed. The choice-probability input covers all subsets of `N`, even subsets that cannot be offered at any state. Probabilities for products outside the given offer set are not needed.

### Terminal coefficients

- `\theta_{\tau+1}` is the fixed terminal offset, set to zero.
- `V_{\tau+1,i}` is the fixed terminal state coefficient for leg `i`, set to zero for every leg from one through `m`.

These quantities are fixed inputs rather than optimized variables.

## Decision variables and affine interpretation

- `\theta_t` is a continuous affine offset for each decision period `t` from one through `\tau`. It has no lower or upper bound and no sign restriction.
- `V_{t,i}` is a continuous affine state coefficient for each decision period `t` and each flight leg `i`. It also has no lower or upper bound and no sign restriction. It represents an estimated marginal value of one seat on that leg in that period.

The collections of optimized coefficients are denoted by `\theta` and `V`.

For any period and state, construct the affine value by multiplying each leg's coefficient `V_{t,i}` by its remaining capacity `x_i`, totaling those contributions over all legs, and adding `\theta_t`.

The quantity `v_t(x)` denotes the exact maximum expected revenue obtainable from period `t` through the last decision period when the starting state is `x`. Its underlying dynamic program chooses among all feasible offer sets. A purchase earns `f_j` and reduces the state by the consumption vector `A^j`; no arrival or no purchase leaves the state unchanged. Future revenue is zero at the terminal period for every state. This explains the value function being approximated, but `v_t(x)` is not an additional D1 variable, and its Bellman recursion is not an additional constraint family on the affine coefficients.

## Objective — initial affine value, equation (6)

Minimize the affine value at the beginning of the first period in the initial state `c`. Start with `\theta_1`. For each leg `i` from one through `m`, multiply the first-period coefficient `V_{1,i}` by the initial capacity `c_i`, and add all these leg contributions to the offset.

This objective selects the smallest initial affine valuation consistent with every Bellman inequality and the terminal assignments. It does not directly maximize realized sales revenue.

## Constraints

### Complete affine Bellman inequality family

Apply this rule separately for every decision period `t` from one through `\tau`, every state `x` in `X`, and every subset `S` of `N(x)`, including the empty set.

For each such combination, construct the following quantities in natural-language order:

1. **Current affine value:** Multiply `V_{t,i}` by `x_i` for each leg `i` from one through `m`, total the leg contributions, and add `\theta_t`.
2. **Expected remaining capacity on each leg:** For a fixed leg `i`, multiply `\lambda`, `P_j(S)`, and `a_{ij}` for each product `j` in `S`. Total these amounts over the offered products to obtain the expected capacity consumption on that leg during the current period. Subtract that consumption from `x_i`.
3. **Expected next-period affine value:** Multiply each leg's expected remaining capacity from the preceding step by `V_{t+1,i}`, total these contributions over all legs, and add `\theta_{t+1}`.
4. **Expected immediate revenue:** For each product `j` in `S`, multiply `\lambda`, `P_j(S)`, and `f_j`, and total the resulting contributions over all offered products.

Require the current affine value, after subtracting the expected next-period affine value, to be at least the expected immediate revenue. Equivalently in words, the current affine valuation must cover the expected immediate revenue together with the expected continuation valuation for every feasible offer set, not merely for a selected offer set.

The state coordinates, offer-set membership, probabilities, expected capacity decrements, and expected immediate revenues are fixed data within each indexed inequality. Only the affine coefficients are optimized, so every inequality is linear. Using expected remaining capacity in this calculation is valid because the continuation approximation is affine; it does not add a new state to `X` or a new variable.

In the final decision period, substitute the fixed terminal zeros for `\theta_{t+1}` and `V_{t+1,i}`. For an empty offer set, expected consumption and immediate revenue are both zero, so the current affine value at `x` must be at least the next-period affine value at the same state.

Retain all indexed inequalities, including those involving unreachable states, empty offers, or zero purchase probabilities. Do not sample constraints or omit state–offer-set pairs.

### Terminal offset assignment

Set `\theta_{\tau+1}` to zero in the terminal period immediately following `\tau`. This eliminates any constant continuation value after the booking horizon. It is a fixed parameter assignment, not an additional optimized offset. Substitute it directly into final-period inequalities rather than creating a terminal decision variable or a redundant solver constraint.

### Terminal state-coefficient assignments

Set `V_{\tau+1,i}` to zero for each flight leg `i` from one through `m`. These assignments eliminate the terminal value of remaining seats on every leg. They are fixed parameter assignments, not additional optimized state coefficients. Substitute them directly into final-period inequalities rather than creating terminal decision variables or redundant solver constraints.

## Model boundaries and reconstruction requirements

The unrestricted continuous coefficients, the stated objective, the complete affine Bellman inequality family, and the fixed terminal assignments define the entire optimization model. There are no separate capacity-allocation, integrality, nonnegativity, or monotonicity constraints on the affine coefficients. Capacity feasibility is already incorporated through `X` and `N(x)`.

All numerical inputs must be finite and satisfy the stated dimensions and domains. In particular, probabilities must be validated without clipping or renormalizing them, and `P_0(S)` must be derived consistently from the purchase probabilities. Any computational implementation must preserve unrestricted coefficient bounds and the full indexed constraint family. Synthetic instance sizes, memory budgets, and numerical residual tolerances are implementation choices, not additional mathematical restrictions on D1.
