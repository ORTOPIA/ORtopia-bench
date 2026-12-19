# ADP-2: Segment-level ad delivery planning

## Scenario and model scope

An online publisher allocates advertising opportunities between guaranteed campaigns sold in advance and non-guaranteed campaigns served through a spot market. Guaranteed campaigns require both a specified number of impressions and a minimum expected number of distinct people reached. Non-guaranteed campaigns generate revenue subject to campaign budgets. Audience targeting and uncertain advertising supply make these campaigns compete for the same resources.

ADP-2 plans one period. It chooses allocation proportions for individual viewer segments and maximizes its revenue measure while meeting the guaranteed delivery and reach requirements. Every decision is continuous. Once uncertainty budgets and reach interpolation coefficients have been computed, the complete optimization model is a linear program.

The revenue construction generally supplies a lower bound on the preceding robust revenue objective. The delivery transformation is exact for its preceding robust delivery requirement. The reach transformation is exact for the robust piecewise construction, including fractional uncertainty budgets, but that construction already uses a lower bound on expected reach. These qualifications do not establish exact equivalence to the original chance-constrained problem.

## Sets and indices

- `\mathcal V` is the finite, nonempty set of viewer segments, indexed by `v`. Every viewer belongs to exactly one finest segment.
- `\mathcal J` is the finite set of guaranteed campaigns, indexed by `j`. It may be empty.
- `\mathcal W` is the finite set of non-guaranteed campaigns, indexed by `w`. It may be empty. Guaranteed and non-guaranteed campaign identifiers have separate meanings even if their labels coincide.
- `\mathcal V_j` is the nonempty subset of `\mathcal V` targeted by guaranteed campaign `j`, for every `j` in `\mathcal J`. Nonemptiness is necessary for its uncertainty-budget calibration.
- `\mathcal V_w` is the subset of `\mathcal V` targeted by non-guaranteed campaign `w`, for every `w` in `\mathcal W`. This subset may be empty.
- `\mathcal J_v` contains exactly the campaigns in `\mathcal J` whose targeted segment sets contain `v`.
- `\mathcal W_v` contains exactly the campaigns in `\mathcal W` whose targeted segment sets contain `v`. Both reverse targeting sets are determined by the campaign targeting sets.
- `L` is the integer number of reach breakpoints and is at least two. `\mathcal L` is the set of interpolation-piece indices, consisting of the integers from one through one less than `L`. The index `l` identifies a piece when it ranges over `\mathcal L`, and identifies a breakpoint when it ranges from one through `L`.

Allocation and pair-specific auxiliary variables exist only for targeted segment-campaign pairs. Every sum over an empty index set is zero.

## Fixed parameters

### Contract, revenue, and supply data

- `D_j` is the impression demand of guaranteed campaign `j`, and `R_j` is its minimum expected reach, measured in distinct individuals. Both are supplied for every `j` in `\mathcal J`.
- `B_w` is the revenue budget of non-guaranteed campaign `w`, supplied for every `w` in `\mathcal W`.
- `N_v` is the population of segment `v`, supplied for every `v` in `\mathcal V`. It enters reach preprocessing only when that segment is targeted by a guaranteed campaign.
- `\varphi` is the number of available advertising slots per page. Its supplied value is at least one; no separate integrality restriction is imposed. It multiplies supply in the revenue and delivery expressions and acts as an exponent within the reach function.
- `e_{vw}` is the average revenue per impression from non-guaranteed campaign `w` on segment `v`, supplied for every `w` in `\mathcal W` and every `v` in `\mathcal V_w`. An unchanged bid can supply this rate; otherwise it can be estimated using effective cost per mille information. No particular estimation formula is prescribed.
- `\mu_v` is mean supply and the center of the supply interval for segment `v`. `\hat s_v` is that interval's half-width. Both are supplied for every `v` in `\mathcal V`. The lower endpoint is obtained by subtracting `\hat s_v` from `\mu_v`; the upper endpoint is obtained by adding it.
- `\varepsilon` is the exogenous revenue risk level. `\varepsilon^d_j` and `\varepsilon^r_j` are the exogenous delivery and reach risk levels for each guaranteed campaign `j`. They are probability-risk inputs between zero and one, inclusive, and are not fixed to experimental choices.

All numerical inputs are finite. Half-widths are nonnegative, and every segment targeted by a guaranteed campaign must have a strictly positive half-width because reach preprocessing divides by twice that half-width. Apart from the stated restrictions and function-definedness requirements, no additional universal sign, integer, or numerical bounds are imposed on demands, reach thresholds, campaign budgets, revenue rates, or mean supplies.

### Supply and audience assumptions

Individuals within a segment are homogeneous: an impression from that segment is equally likely to be supplied by any individual in it. `\tilde s_v` denotes random segment supply. Supplies are mutually independent, and each is symmetrically distributed on its specified supply interval with mean `\mu_v`. A corresponding supply symbol without a tilde denotes a realization.

`\tilde{\boldsymbol s}` collects the random supplies, and `\boldsymbol\mu` collects their means. `\Xi_{\tilde{\boldsymbol s}}` is the support consisting of all supply vectors whose components lie within their respective intervals. `\mathcal M` denotes the family of symmetric probability distributions on this support satisfying mutual independence. `\mathcal D_{\tilde{\boldsymbol s}}` consists of the distributions in that family with total probability one and mean vector `\boldsymbol\mu`.

These are distributional premises for calibration. The linear program does not require a particular marginal distribution, a supply realization, or a scenario tree. Revenue and delivery retain their explicit scaling by `\varphi`; the supply argument itself remains the exponent in the reach function described below.

## Uncertainty-budget preprocessing

### Calibration evaluator and inverse

`g` is a fixed calibration function. Its first argument, `n`, is a positive integer. Its second argument, denoted by `\Gamma` in its definition, is a real number between one and `n`, inclusive.

To evaluate `g`, first take the floor of half the sum of `\Gamma` and `n`. Use that integer as the binomial cutoff. Multiply the binomial coefficient choosing the cutoff from `n` by a weight obtained by subtracting half the sum of `\Gamma` and `n` from one and then adding the cutoff. Add the binomial coefficients choosing `m` from `n` for every integer `m` from one above the cutoff through `n`. Divide the entire result by two raised to the power `n`. An empty binomial tail contributes zero.

`g^{-1}` takes the positive integer `n` and a risk level. If the risk level is smaller than the reciprocal of two raised to the power `n`, it returns `n`. Otherwise, it returns the smallest real argument between one and `n`, inclusive, for which `g` does not exceed the risk level. The exceptional branch is saturation at `n`; it does not assert that the resulting value of `g` meets a risk level below that threshold. For `n` equal to one, the inverse always returns one. No integer rounding is applied.

### Fixed calibrated budgets

- `\Gamma` is obtained by applying `g^{-1}` to the number of segments in `\mathcal V` and the revenue risk level `\varepsilon`.
- `\Gamma^d_j` is obtained by applying `g^{-1}` to the number of segments in `\mathcal V_j` and the delivery risk level `\varepsilon^d_j`, for each `j` in `\mathcal J`.
- `\Gamma^r_j` is obtained by applying `g^{-1}` to the number of segments in `\mathcal V_j` and the reach risk level `\varepsilon^r_j`, for each `j` in `\mathcal J`.

These budgets are derived parameters, may be fractional, and lie between one and their respective segment counts. They are not independently chosen decisions or independently sampled inputs.

The construction also uses the uncertainty-set families `\mathcal F_{\phi}`, `\mathcal F_{\theta_j}`, and `\mathcal F_{\eta_j}`. Their components are respectively `\phi_v` over `\mathcal V`, and `\theta_{vj}` and `\eta_{vj}` over `\mathcal V_j` for each guaranteed campaign. Every component lies between negative one and zero. Within each set, the component total must be at least the negative of its corresponding budget: `\Gamma`, `\Gamma^d_j`, or `\Gamma^r_j`. These are uncertainty descriptions underlying the transformation, not additional decisions or constraints of ADP-2.

## Reach preprocessing

All reach functions, breakpoints, and coefficients are constructed only for segments targeted by at least one guaranteed campaign. Segment coefficients are shared by all guaranteed campaigns targeting that segment.

### Expected reach and the supply secant

`f_v` is the segment expected-reach function. Its arguments are supply `s` and allocation proportion `p`, with `p` between zero and one. To evaluate it, start with one, subtract the reciprocal of `N_v`, and add the result of raising one minus `p` to the power `\varphi` and dividing by `N_v`. Raise the resulting quantity to the power `s`, multiply by `N_v`, and subtract that result from `N_v`.

For each targeted guaranteed pair, `\tilde r_{vj}` is the random number of unique individuals reached. Its conditional expected value, given `\tilde s_v` and `p_{vj}`, is the evaluation of `f_v` at those arguments. The campaign's total conditional expected reach adds these segment contributions over `\mathcal V_j`.

`f^1_v` is a function of allocation. Evaluate `f_v` at the upper and lower supply endpoints using the same allocation argument. Subtract the lower-endpoint value from the upper-endpoint value, then divide by twice `\hat s_v`.

`f^2_v` is also a function of allocation. Multiply the lower-supply evaluation of `f_v` by the upper supply endpoint. Subtract the upper-supply evaluation of `f_v` multiplied by the lower supply endpoint. Divide the result by twice `\hat s_v`.

`F` is the secant function in supply for the segment under consideration. At supply `s` and allocation `p`, multiply `s` by the value of `f^1_v` at `p`, then add the value of `f^2_v` at `p`. In particular, the supply secant at mean supply is distinct from evaluating the original reach function directly at mean supply.

All divisions and powers must be real and finite wherever the construction requires them. `N_v` must be nonzero. A population greater than one ensures a positive power base throughout the allocation interval. A population of one additionally requires the lower supply endpoint to be strictly positive. Positive populations smaller than one can produce negative bases and do not support the required continuum of real supply exponents. The complete formal population domain is otherwise unspecified. No convention for zero half-width, zero raised to zero, or a negative power of zero is supplied.

### Fixed breakpoints

`\hat p^l_v` denotes breakpoint `l` for segment `v`. There are `L` breakpoints, strictly increasing from zero at the first breakpoint to one at the last. They are fixed data, distinct from allocation decisions.

For breakpoint selection, fix supply in `F` at `\mu_v`. At each allocation value, take the square root of the absolute value of the second derivative of `F` with respect to allocation. Integrate this quantity from zero to one to obtain total curvature weight. For each interior breakpoint indexed by `l`, the integral from zero to that breakpoint must equal the total curvature weight multiplied by the ratio of one less than `l` to one less than `L`.

For `L` equal to two, there are no interior selection conditions. Finite positive total curvature weight supports the ordered-root construction. If total curvature weight is zero, every strictly ordered interior selection satisfies the unnormalized conditions, so the conditions do not prescribe a unique choice; any tie choice must be identified. Undefined or nonintegrable curvature is not repaired by changing the construction. Integrable endpoint singularities are allowed.

### Adjacent-breakpoint coefficients

For every relevant segment `v` and every piece `l` in `\mathcal L`, use breakpoint `l` and the next breakpoint:

- `\alpha^l_v` is the secant slope of `f^1_v`: subtract its value at the lower breakpoint from its value at the upper breakpoint and divide by the difference between the upper and lower breakpoints.
- `\beta^l_v` is the secant intercept of `f^1_v`: multiply the upper breakpoint by the function value at the lower breakpoint, subtract the lower breakpoint multiplied by the function value at the upper breakpoint, and divide by the breakpoint difference.
- `\gamma^l_v` is the secant slope of `f^2_v`, obtained by subtracting its lower-breakpoint value from its upper-breakpoint value and dividing by the breakpoint difference.
- `\delta^l_v` is the secant intercept of `f^2_v`, obtained by multiplying the upper breakpoint by its lower-breakpoint value, subtracting the lower breakpoint multiplied by its upper-breakpoint value, and dividing by the breakpoint difference.

The breakpoint differences are strictly positive. These four coefficient families are derived data with no separately imposed sign or integrality restrictions.

### Affine functions used by the constraints

`a^l_v` is evaluated at `p_{vj}` by multiplying `\alpha^l_v` by that allocation, adding `\beta^l_v`, and multiplying the resulting total by `\hat s_v`.

`b^l_v` is evaluated at `p_{vj}` as follows. Multiply `\mu_v` by `\alpha^l_v` and add `\gamma^l_v` to obtain the allocation coefficient. Multiply that coefficient by `p_{vj}`, then add `\mu_v` multiplied by `\beta^l_v` and add `\delta^l_v`.

The underlying segment reach lower bound takes the minimum over every piece in `\mathcal L`. Each piece adds four terms: `\alpha^l_v` multiplied by supply and allocation, `\beta^l_v` multiplied by supply, `\gamma^l_v` multiplied by allocation, and `\delta^l_v`. This explains the approximation represented by the reach constraints; it does not introduce another constraint family.

Preprocessing must retain the specified functions, integrals, breakpoint conditions, and secant definitions. Numerical evaluation requires controlled error, but no universal numerical tolerance or finite approximation-error guarantee is prescribed. Numerical settings do not change the mathematical construction.

## Decision variables

- `\boldsymbol p` is the collective name for all targeted allocation proportions. It introduces no additional decision components.
- `p_{vj}` is the proportion of segment `v` allocated to guaranteed campaign `j`, for every `j` in `\mathcal J` and `v` in `\mathcal V_j`.
- `p_{vw}` is the proportion of segment `v` allocated to non-guaranteed campaign `w`, for every `w` in `\mathcal W` and `v` in `\mathcal V_w`.
- `x` is a scalar revenue-transformation auxiliary.
- `h_w` is a campaign revenue auxiliary for every `w` in `\mathcal W`.
- `m_{vw}` is a revenue auxiliary for every targeted non-guaranteed pair.
- `h^d_j` is a campaign delivery auxiliary for every `j` in `\mathcal J`, and `m^d_{vj}` is its segment-level counterpart for every `v` in `\mathcal V_j`.
- `h^r_j` is a campaign reach auxiliary for every `j` in `\mathcal J`, and `m^r_{vj}` is its segment-level counterpart for every `v` in `\mathcal V_j`.

All variables are continuous. Allocation intervals and auxiliary nonnegativity requirements are specified below. `x`, `h_w`, and `m^r_{vj}` have no separate sign restrictions or finite standalone bounds. In particular, `h_w` and `m^r_{vj}` must be allowed to take negative values. Although the constraints imply nonnegativity of `x` because `\mathcal V` is nonempty, no separate sign restriction is imposed on it. All auxiliaries are decisions rather than fixed inputs.

## Objective

Maximize the total of `h_w` over all `w` in `\mathcal W`, after subtracting `x` multiplied by the fixed revenue uncertainty budget `\Gamma`. The campaign auxiliaries represent the revenue contributions within ADP-2, while the scalar term applies the calibrated revenue uncertainty adjustment. This is the complete objective.

## Constraints

### revenue_segment_coupling_11

For every segment `v` in `\mathcal V`, `x` must be at least the total of `m_{vw}` over all `w` in `\mathcal W_v`. This couples the common revenue adjustment to every segment's non-guaranteed revenue auxiliaries. If no non-guaranteed campaign targets the segment, its total is zero.

### campaign_revenue_bound_12

For every campaign `w` in `\mathcal W`, subtract the total of `m_{vw}` over `\mathcal V_w` from `h_w`. The result must not exceed the total lower-endpoint revenue over the same segments. Each lower-endpoint contribution multiplies `\varphi`, `e_{vw}`, `p_{vw}`, and the supply obtained by subtracting `\hat s_v` from `\mu_v`. This links the campaign revenue auxiliary to its allocation and supply uncertainty while preserving the specified slot scaling.

### revenue_auxiliary_upper_bound_13

For every `w` in `\mathcal W` and every `v` in `\mathcal V_w`, `m_{vw}` must not exceed the result of multiplying `\varphi`, `e_{vw}`, `\hat s_v`, and `p_{vw}`. This limits the pair's revenue auxiliary using its allocated supply-uncertainty contribution. Because the bound depends on `p_{vw}`, it is a linear constraint rather than a fixed numerical upper bound.

### campaign_budget_14

For every `w` in `\mathcal W`, `h_w` must not exceed `B_w`. This caps the campaign revenue auxiliary by its budget and imposes no lower sign bound.

### guaranteed_delivery_15

For every guaranteed campaign `j` in `\mathcal J`, first total the mean delivery contributions over `\mathcal V_j`, each obtained by multiplying `\varphi`, `\mu_v`, and `p_{vj}`. Subtract the total of `m^d_{vj}` over those segments, then subtract `\Gamma^d_j` multiplied by `h^d_j`. The remaining amount must be at least `D_j`. This enforces the campaign's impression demand after the calibrated delivery uncertainty adjustment.

### delivery_auxiliary_coupling_16

For every `j` in `\mathcal J` and every `v` in `\mathcal V_j`, the total of `h^d_j` and `m^d_{vj}` must be at least the result of multiplying `\varphi`, `\hat s_v`, and `p_{vj}`. This connects the shared campaign delivery auxiliary and its segment counterpart to the allocated supply deviation used by the delivery requirement.

### guaranteed_reach_17

For every `j` in `\mathcal J`, total `m^r_{vj}` over `\mathcal V_j` and subtract `\Gamma^r_j` multiplied by `h^r_j`. The result must be at least `R_j`. This enforces the campaign's minimum expected-reach target within the robust piecewise reach construction.

### reach_uncertainty_piece_18

For every `j` in `\mathcal J`, every `v` in `\mathcal V_j`, and every `l` in `\mathcal L`, subtract `h^r_j` from `m^r_{vj}`. The result must not exceed the value of `b^l_v` at `p_{vj}` after subtracting the value of `a^l_v` at the same allocation. This couples the segment reach auxiliary to the campaign uncertainty auxiliary through each reach piece. Every piece is imposed simultaneously.

### reach_mean_piece_19

For every `j` in `\mathcal J`, every `v` in `\mathcal V_j`, and every `l` in `\mathcal L`, `m^r_{vj}` must not exceed the value of `b^l_v` at `p_{vj}`. This bounds the segment reach contribution by every mean-supply affine piece. All pieces are included, with no piece-selection decisions.

### segment_resource_capacity_20

For every segment `v` in `\mathcal V`, add `p_{vj}` over `\mathcal J_v` and `p_{vw}` over `\mathcal W_v`. The combined allocation must not exceed one. This prevents the campaigns from consuming more than the segment's available proportion and permits impressions to remain unallocated.

### guaranteed_allocation_domain_21

For every `j` in `\mathcal J` and every `v` in `\mathcal V_j`, `p_{vj}` lies between zero and one, inclusive. This makes each guaranteed allocation a valid continuous proportion.

### delivery_auxiliary_domain_21

For every `j` in `\mathcal J` and every `v` in `\mathcal V_j`, `m^d_{vj}` is nonnegative. This supplies the sign domain required by the delivery transformation, without a separate finite upper bound.

### non_guaranteed_allocation_domain_22

For every `w` in `\mathcal W` and every `v` in `\mathcal V_w`, `p_{vw}` lies between zero and one, inclusive. This makes each non-guaranteed allocation a valid continuous proportion.

### revenue_auxiliary_domain_22

For every `w` in `\mathcal W` and every `v` in `\mathcal V_w`, `m_{vw}` is nonnegative. Its allocation-dependent upper restriction is supplied by revenue_auxiliary_upper_bound_13.

### campaign_delivery_auxiliary_domain_23

For every `j` in `\mathcal J`, `h^d_j` is nonnegative. This supplies the campaign-level sign domain for the delivery transformation, without a separate finite upper bound.

### campaign_reach_auxiliary_domain_23

For every `j` in `\mathcal J`, `h^r_j` is nonnegative. This supplies the campaign-level sign domain for the reach transformation, without a separate finite upper bound.

These named families constitute the complete ADP-2 constraint system. Distributional premises, preprocessing conditions, predecessor uncertainty descriptions, and performance-gap statements are not additional optimization constraints.
