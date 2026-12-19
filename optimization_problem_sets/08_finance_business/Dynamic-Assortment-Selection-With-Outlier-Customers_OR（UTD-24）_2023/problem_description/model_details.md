# Robust dynamic assortment optimization with a known contamination upper bound

For the ten supplied environments, evaluate regret against the best assortment under the typical customer law in every period, including periods with an outlier. The retailer may use public revenues, capacity and observed history. Hidden utilities are available to the evaluator alone. On this family the capacity-sized set of highest-revenue items maximizes typical revenue throughout the certified utility box. Offering it in every period attains zero regret under all permitted contaminations. The paper’s initialization and epoch rules are evaluated separately over the portions where their actions are defined.

## Scenario and model scope

A retailer offers a capacity-limited selection of substitutable products to each arriving customer. Product revenues are known, but typical customers’ preferences must be learned from observed purchases. This setting arises in retailing and online advertising when historical demand information is limited. Some customers may behave atypically, and their purchases can distort preference estimates.

Typical customers follow a multinomial logit choice model. Outlier customers may follow arbitrary, changing choice laws, and their arrivals may depend on previous offers and purchases. The retailer knows an upper bound on contamination but does not observe customer types.

The selected problem is finite-horizon sequential policy design under Typically-Optimal-Typically-Evaluated regret, abbreviated TOTE. It includes the information protocol, the printed Algorithm 1 active-elimination construction, and its linked assortment computations. The printed construction has unresolved definitions and conflicting domain assertions. These are retained explicitly; the description does not assert that the complete construction is consistently executable.

## Sets and indices

- `[N]` is the item set, containing the integer identifiers from one through `N`. Zero is a separate no-purchase outcome.
- `t` indexes customer arrivals from the first through the `T`th period. All periods count, including outlier periods.
- `i` and `j` index items. In a must-have assortment computation, `i` identifies the required item. The symbol `\ell` can identify another offered item.
- The feasible-assortment family contains every subset of `[N]` with at most `K` items, including the empty set.
- `\mathcal G_{t-1}` is the retailer’s ordered history of earlier offered assortments and purchase outcomes.
- `\mathcal F_{t-1}` is the adversary’s larger ordered history, containing earlier contamination indicators, outlier laws, offers, and purchase outcomes.
- `\tau` indexes Algorithm 1 epochs, starting at zero and continuing through the nonnegative integers in the printed loop.
- `\mathcal A^{(\tau)}` is the active set before elimination in epoch `\tau`. The set `\mathcal A^{(\tau+1)}` contains the surviving targets sampled during that epoch.
- `\Psi` is the computed set of optional candidates with nonnegative scores in an Algorithm 2 iteration.

Feasible sets can be represented by increasing arrays of distinct item identifiers. A complete finite observation-history representation retains every feasible action and every supported outcome at every depth, including histories having zero probability under a particular environment. Assortments can be ordered by cardinality and then lexicographically, with no purchase preceding item outcomes for each assortment.

## Parameters, observations, and derived state

- `N` is the item count and `T` is the number of arrivals. Positive integer values define the selected nonempty-item setting. `K` is a nonnegative integer capacity. Capacity zero permits only empty sequential offers but makes must-have computations infeasible. Those computations require positive capacity. No independent restriction requires `K` to be at most `N`.
- `r_i` is the known revenue of item `i`, for every item in `[N]`. Each revenue lies in the closed interval from zero to one. All-zero revenues are permitted.
- `v_i` is the hidden typical-customer utility of item `i`, for every item in `[N]`. Each utility lies in the closed interval from zero to one, including zero. The outside-option utility `v_0` is fixed at one. No larger utility normalization is used.
- `\varepsilon` is the hidden true contamination bound, from zero inclusive to one exclusive. It bounds a pathwise count and is not a Bernoulli arrival probability. The known bound `\overline\varepsilon` is finite and at least `\varepsilon`; it has no separately imposed upper bound of one.
- `\mathfrak A_t` is the supplied adversary function for period `t`. Its outputs are the binary customer-type indicator `\phi_t` and the outlier law `Q_t`. For numerical representation, each history node can store the indicator and a probability row for every feasible offer. Every row is nonnegative and sums to one. Such rows directly describe offered-outcome laws; no global-vector renormalization is presumed.
- `i_t` is the observed purchase outcome. `P_t` is the actual customer choice model. It is distinct from the policy function `\mathfrak P_t`.
- `R(S;P)` denotes expected revenue for assortment `S` under choice model `P`. The names `R(S;\{v\})` and `R(S;v)` denote the same typical-model revenue. The name `R(S;\widehat v)` denotes revenue evaluated using estimated utilities.
- `\widehat v^{(\tau)}` is Algorithm 1’s estimated-utility state. Its coordinates are `\widehat v_i^{(\tau)}`. These are computed quantities, not hidden true utilities or independently chosen inputs.
- `\gamma^{(\tau)}` is the best estimated candidate revenue and is described as lying in the closed interval from zero to one. `\widehat\Delta_{\overline\varepsilon}(\tau)` is the elimination error width. Its reported unit-interval domain conflicts with its uncapped update.
- `T_0` is the base epoch-duration expression, and `T_\tau` is the duration expression for epoch `\tau`. Their interpretation as discrete numbers of arrivals is unresolved.
- `n_i` and `n_0(i)` are nonnegative integer counters, including zero, for target purchases and no-purchase outcomes associated with sampled target `i`. They reset each epoch. Target identities remain relevant even when different targets produce the same offered assortment.
- `\overline\varepsilon_\tau` is the computed epoch contamination upper bound. `N_\tau` is the number of surviving targets. Neither is independently supplied.
- `n` is Algorithm 2’s local candidate count. Within Algorithm 1, it counts `\mathcal A^{(\tau)}`, with a reversible mapping between local positions and original identifiers. It need not equal `N` or `N_\tau`.
- `\alpha` is a local revenue threshold, strictly above zero and at most one. `\delta` is the finite stopping-accuracy input of Algorithm 2. No numerical domain or invocation value is specified for it. A positive value is needed for the exact-arithmetic width-halving loop to terminate; a value above one skips the loop. These observations do not establish a feasible or exact return.
- `\alpha_\ell`, `\alpha_u`, and `\alpha_{\mathrm{mid}}` are the lower endpoint, upper endpoint, and midpoint of binary search. `\psi_j` is an optional-item score. Within Algorithm 2, `t` is a threshold-check scalar, separate from the customer-arrival index of the same name.

The retailer receives `N`, `T`, `K`, the revenues, and `\overline\varepsilon`, together with its own offers, purchase observations, and private randomization. The hidden utilities, `\varepsilon`, contamination indicators, outlier laws, adversary representation, and benchmark assortment are environment or evaluation information, not retailer inputs. Derived states and optional execution records cannot be assigned independently of their defining rules.

## Decision variables

The principal decisions are the randomized functions `\mathfrak P_t`, one for each arrival period. An exact behavioral representation assigns a distribution over the entire feasible-assortment family at every retailer observation history. Its continuous probability coordinates lie between zero and one. Identical observed histories use the same decision rule across hidden realizations; this does not restrict the policy to a deterministic schedule or a selected parametric family.

`S_t` is the random set offered in period `t`. The generic set `S` is a separately scoped decision in a benchmark, candidate optimization, or threshold computation. `S^*` is a typical-model maximizing benchmark. `S_\tau^{(i)}` is the optimized candidate containing target `i`. `S'` is the optional subset accompanying that target in a threshold test. `\widehat S` is Algorithm 2’s stored and returned assortment. Each set-valued decision can be represented by binary membership coordinates for its applicable candidate items. Those coordinates do not make realized offers an independently optimized deterministic schedule.

## Objective

Minimize `\operatorname{Regret}^{\mathrm{TOTE}}(T)` over admissible sequential policies. For every period from the first through the `T`th, take the typical-model expected revenue of `S^*` and subtract the typical-model expected revenue of `S_t`. Add these differences across all periods, then take the expectation over policy randomization and conditional purchase observations under the admissible environment.

Both revenues use the hidden typical utilities even when the actual arriving customer is an outlier. The benchmark is fixed by the typical-model assortment optimization described below. This criterion introduces neither a prior on utilities nor a minimax operator over environments. Local estimated-revenue maximization is an internal computation and does not replace the sequential objective.

## Sequential feasibility and information protocol

### offered_assortment_domain

For every arrival `t` and every realized history, `S_t` contains only items from `[N]`. This prevents offers of unavailable item identifiers.

### offered_assortment_capacity

For every arrival `t` and every realized history, the number of items in `S_t` is at most `K`. Empty offers remain permitted.

### policy_information_and_action

For each arrival `t`, `\mathcal G_{t-1}` contains all earlier pairs of offered assortment and observed outcome, represented by `S_\tau` and `i_\tau`. The randomized function `\mathfrak P_t` uses this history and authorized known inputs to produce `S_t`. In the behavioral representation, action probabilities at each history are nonnegative and sum to one over all feasible assortments. Hidden customer types and utilities cannot enter the retailer’s rule.

### adversary_information_and_timing

For each arrival `t`, `\mathcal F_{t-1}` contains all earlier values of `\phi_\tau`, `Q_\tau`, `S_\tau`, and `i_\tau`. The arbitrary measurable function `\mathfrak A_t` uses that past history to select `\phi_t` and `Q_t` before the current randomized offer is selected. The current offer subsequently determines which offered-outcome row of the already selected law applies. No stationarity or independent-arrival requirement is imposed.

### binary_contamination

For every arrival `t`, the environment indicator `\phi_t` is either zero or one. Zero means a typical customer, and one means an outlier. It is not a retailer decision.

### pathwise_contamination_budget

On every admissible environment path, add `\phi_t` over all `T` arrivals. This outlier count must be at most the product of `\varepsilon` and `T`, equivalently at most that product rounded down to an integer. The bound need not be exhausted and does not specify random independent contamination.

### purchase_support

At every arrival `t`, the single categorical observation `i_t` is either an item in `S_t` or zero. An item purchase earns its revenue `r_i`; zero means no purchase and earns no revenue.

### typical_purchase_law

At each arrival `t` with a typical customer, conditional on `S_t`, the probability of outcome `i` is its utility `v_i` divided by the outside-option utility `v_0` plus the utilities `v_j` added over all offered items `j`. This applies both to offered items and to outcome zero. Because `v_0` is one, the denominator is positive, and no purchase is a most probable outcome under the selected utility normalization.

### outlier_purchase_law

At each arrival `t` with an outlier, the probability of each offered item or no purchase is given by `Q_t` for the current `S_t`. Those probabilities are nonnegative and sum to one over precisely these outcomes. The law may change across periods and histories; it is not obtained by an unspecified normalization of a global vector.

### actual_customer_model

For every arrival `t`, `P_t` is the typical model `\{v\}` when `\phi_t` is zero and is `Q_t` when `\phi_t` is one. This determines the observations while leaving TOTE’s typical-model evaluation unchanged.

### expected_revenue_definition

For each feasible `S` and defined choice model `P`, compute `R(S;P)` by multiplying each offered item’s revenue `r_i` by its purchase probability under `P`, then adding these contributions over the items in `S`. The no-purchase outcome contributes zero.

### typical_revenue_definition

For every subset `S` of `[N]`, compute `R(S;\{v\})`, also named `R(S;v)`, by adding the products of `r_i` and `v_i` over items in `S`, then dividing that total by one plus the total of `v_i` over the same items. This is the revenue used in the benchmark and every TOTE term. The empty assortment has zero revenue.

### benchmark_optimization

For each instance, `S^*` is any subset of `[N]` with at most `K` items that attains the largest `R(S;\{v\})` among all such subsets. Hidden utilities define this benchmark, which is not supplied to the retailer. Ties allow different benchmark sets with the same revenue.

### estimated_revenue_definition

At every linked assortment invocation with defined estimates, compute `R(S;\widehat v)` by adding the products of `r_i` and `\widehat v_i` over items in `S`, then dividing by one plus the total of their estimated utilities. Consumed estimates must be defined and finite, and the denominator must be positive. This definition does not resolve conflicts in how the estimates are produced.

## Algorithm 1 construction

The initialization and epoch operations below retain their stated order. Candidates and their reference revenue are computed before elimination. Counters then reset, and the printed duration governs the sampling phase. Estimate and width updates follow that phase.

### initial_estimates

Before epoch zero, every item in `[N]` receives an estimated utility of one in `\widehat v^{(0)}`. This initializes all candidate computations.

### initial_error_width

At epoch zero, `\widehat\Delta_{\overline\varepsilon}(0)` is one. This supplies the initial elimination margin.

### initial_active_set

At epoch zero, `\mathcal A^{(0)}` contains every item in `[N]`. No item is initially eliminated.

### base_epoch_length

The single base expression `T_0` is obtained by multiplying 128, the square of the quantity obtained by adding one to `K`, `N`, and the natural logarithm of `T`. No integer rounding is specified. A horizon of one makes this expression zero.

### candidate_assortment_optimization

At each defined epoch `\tau`, and for every `i` in `\mathcal A^{(\tau)}`, select `S_\tau^{(i)}` to maximize estimated revenue using `\widehat v^{(\tau)}`. Eligible assortments contain `i`, use only items in `\mathcal A^{(\tau)}`, and contain at most `K` items. Any maximizer is allowed. This computation uses the pre-elimination set.

### best_candidate_revenue

At each defined epoch `\tau`, evaluate every `S_\tau^{(i)}` using `\widehat v^{(\tau)}`, with `i` ranging over `\mathcal A^{(\tau)}`. Set `\gamma^{(\tau)}` to the largest of these estimated revenues. It is the reference for elimination.

### active_elimination

At each defined epoch `\tau`, retain in `\mathcal A^{(\tau+1)}` exactly those items `i` from `\mathcal A^{(\tau)}` whose candidate estimated revenue, after adding twice `\widehat\Delta_{\overline\varepsilon}(\tau)`, is at least `\gamma^{(\tau)}`. Equality retains an item. The precomputed assortment for a surviving target can still contain items eliminated as targets.

### purchase_counter_initialization

At the beginning of the sampling phase of each epoch `\tau`, reset `n_i` to zero for every surviving target `i` in `\mathcal A^{(\tau+1)}`. Purchases from earlier epochs do not carry into these counters.

### no_purchase_counter_initialization

At the beginning of the sampling phase of each epoch `\tau`, reset `n_0(i)` to zero for every surviving target `i` in `\mathcal A^{(\tau+1)}`. Each target has its own no-purchase counter.

### geometric_epoch_length

For every nonnegative epoch index `\tau`, `T_\tau` is `T_0` multiplied by two raised to the power `\tau`. The printed loop requests this many consecutive periods. It supplies neither integer rounding nor a rule for a final partial epoch at the selling horizon.

### uniform_required_item_sampling

For each printed sampling round of epoch `\tau`, conditional on a defined schedule, sample target `i` uniformly from `\mathcal A^{(\tau+1)}`. Each surviving item has the same conditional selection probability. This fresh randomization occurs after the adversary’s current history-based output.

### offer_precomputed_candidate

In each executed Algorithm 1 round belonging to epoch `\tau`, use the sampled target `i` to choose the already computed `S_\tau^{(i)}` as the offered `S_t`. Do not recompute the candidate on the surviving set.

### purchase_counter_update

After observing `i_t` in each executed round, increase the sampled target’s `n_i` by one exactly when the customer purchased that target `i`. Otherwise leave that counter unchanged. A purchase of another offered item contributes nothing, and counters for other targets are not updated.

### no_purchase_counter_update

After observing `i_t` in each executed round, increase the sampled target’s `n_0(i)` by one exactly when the outcome is zero. Otherwise leave it unchanged. Purchases of other offered items increment neither counter for the sampled target.

### printed_estimate_update

At the end of a defined epoch `\tau`, for every surviving `i` in `\mathcal A^{(\tau+1)}`, divide `n_i` by `n_0(i)` and set `\widehat v_i^{(\tau+1)}` to the larger of that ratio and one. The printed operation is a maximum. A zero denominator has no specified interpretation, and a ratio above one produces an estimate above one. Neither pseudocounts nor rejection of possible histories is part of this rule.

### reported_estimate_domain_conflict

The stated domain describes every coordinate of `\widehat v^{(\tau)}` as lying between zero and one inclusive. This conflicts with the printed maximum update and is retained as an unresolved assertion. It does not authorize replacing the maximum with a minimum or restricting admissible purchase histories to force agreement. Updates for eliminated coordinates are not specified.

### epoch_contamination_upper_bound

For each defined epoch `\tau`, multiply `\overline\varepsilon` by `T`, divide by `T_\tau`, and take the smaller of that ratio and one to obtain `\overline\varepsilon_\tau`. Evaluation requires a nonzero duration. This quantity is an upper bound used in the width calculation, not the realized fraction of outliers.

### surviving_item_count

For each defined epoch `\tau`, `N_\tau` is the number of items in `\mathcal A^{(\tau+1)}`. It counts post-elimination sampling targets, rather than pre-elimination candidates.

### printed_error_width_update

For each defined epoch `\tau`, compare `T_\tau` with the product of `\overline\varepsilon` and `T` divided by four times the quantity obtained by adding one to `K`. If the duration is strictly smaller, set `\widehat\Delta_{\overline\varepsilon}(\tau+1)` to one. Equality uses the other branch.

In the other branch, form three quantities: half of `\overline\varepsilon_\tau`; the square root of the product of `\overline\varepsilon_\tau`, `N_\tau`, and the natural logarithm of `T`, divided by `T_\tau` inside the square root; and twice `N_\tau` times the natural logarithm of `T`, divided by three times `T_\tau`. Add these three quantities and multiply the result by sixteen, by `K`, and by the quantity obtained by adding one to `K`.

To that result, add sixteen times the square root of the product of `K`, `N_\tau`, and the natural logarithm of `T`, divided by `T_\tau` inside the square root. The resulting total is the next width. No cap is applied.

### reported_error_width_domain_conflict

The stated domain places `\widehat\Delta_{\overline\varepsilon}(\tau+1)` between zero and one inclusive for epoch widths. The uncapped update can exceed one, so this is an unresolved conflicting assertion. It does not authorize capping the update or excluding otherwise admissible inputs.

## Linked threshold computation and Algorithm 2

A generic invocation uses the candidate universe `[N]`; an Algorithm 1 invocation instead uses `\mathcal A^{(\tau)}` and current estimates. The linked optimization maximizes estimated revenue over capacity-feasible assortments containing `i`. Threshold tests determine whether a local revenue level is attainable. They do not impose every tested threshold on all sequential offers.

### linked_threshold_equivalence

For a local threshold `\alpha`, strictly positive and at most one, and defined nonnegative estimates, consider an eligible assortment `S` containing the required item. Its estimated revenue reaches `\alpha` exactly when the total of `r_j` times `\widehat v_j` over selected `j` is at least `\alpha` plus `\alpha` times the total of the selected estimates. Equivalently, subtract `\alpha` from each selected `r_j`, multiply each difference by `\widehat v_j`, and add over `S`; this total must be at least `\alpha`. The positive revenue denominator justifies these equivalent tests.

### optional_item_domain

In each local optional-subset feasibility problem, `S'` contains only candidate items other than required item `i`. The generic universe is `[N]`; inside Algorithm 1 it is `\mathcal A^{(\tau)}`. The full tested assortment consists of `i` together with `S'`.

### optional_item_capacity

In each optional-subset feasibility problem, `S'` contains at most one fewer item than `K`. This reserves one capacity position for required item `i` and permits an empty optional subset.

### optional_threshold_test

For each local threshold problem, subtract `\alpha` from `r_i` and multiply by `\widehat v_i`. Add the corresponding contributions obtained by subtracting `\alpha` from `r_j` and multiplying by `\widehat v_j` for every `j` in `S'`. The threshold is attainable exactly when some permitted `S'` makes this total at least `\alpha`.

For the exact optional-subset problem, the largest total is obtained by taking the largest positive optional contributions, up to one fewer than `K`, taking all positive contributions if fewer exist. Zero contributions and score ties can yield multiple witnesses. This mathematical characterization is separate from the literal selection requests printed in Algorithm 2.

### binary_search_lower_initialization

At the start of each Algorithm 2 invocation, initialize `\alpha_\ell` to zero as the lower search endpoint.

### binary_search_upper_initialization

At the start of each Algorithm 2 invocation, initialize `\alpha_u` to one as the upper search endpoint.

### stored_assortment_initialization

At the start of each Algorithm 2 invocation, initialize `\widehat S` to the empty set. This initial state does not contain required item `i`; the final must-have requirement is a separate output assertion.

### binary_search_iteration_guard

At each Algorithm 2 loop test, subtract `\alpha_\ell` from `\alpha_u`. Execute another iteration when this width is at least `\delta`, and stop when it is smaller. This is an iteration condition, not a feasibility restriction imposed on the returned state. No value of `\delta` for Algorithm 1 calls is specified.

### binary_search_midpoint

In every executed Algorithm 2 iteration, add `\alpha_\ell` and `\alpha_u` and divide by two to obtain `\alpha_{\mathrm{mid}}`. This becomes the current threshold.

### optional_score_definition

For every candidate `j` other than `i` in an executed iteration, subtract `\alpha_{\mathrm{mid}}` from `r_j` and multiply by `\widehat v_j` to obtain `\psi_j`. Sort these optional-item scores in descending order.

The printed assignment does not define `\psi_i`, although the following score calculation uses it. Independently, the required-item contribution in the optional threshold test identifies that coefficient by subtracting `\alpha_{\mathrm{mid}}` from `r_i` and multiplying by `\widehat v_i`. This derivation is not an additional printed assignment.

### nonnegative_score_set

For each executed iteration, `\Psi` contains exactly the candidate items `j` other than `i` whose `\psi_j` is nonnegative. Zero scores are retained by this predicate, even though the exact threshold characterization can select only positive contributions without changing its value.

### printed_threshold_score

In each iteration where the requested selection exists, the scalar `t` is obtained by adding `\psi_i` to the sum of exactly one fewer than `K` largest scores `\psi_j` among items in `\Psi`. This `t` is not an arrival index. The printed row does not specify what happens when too few eligible items exist; the at-most selection in the exact threshold problem is a distinct statement.

### successful_search_assortment_update

When the Algorithm 2 scalar `t` is at least `\alpha_{\mathrm{mid}}`, replace `\widehat S` with required item `i` together with exactly one fewer than `K` items from `\Psi` having the largest `\psi_j` values. Score ties allow multiple selections, but no tie-breaking or shortage rule is specified. This update stores a witness for the successful threshold check when the operation is defined.

### successful_search_lower_update

In every successful iteration, meaning that scalar `t` is at least `\alpha_{\mathrm{mid}}`, replace `\alpha_\ell` with `\alpha_{\mathrm{mid}}`. Keep the upper endpoint unchanged and repeat the width test.

### failed_search_upper_update

In every failed iteration, meaning that scalar `t` is smaller than `\alpha_{\mathrm{mid}}`, replace `\alpha_u` with `\alpha_{\mathrm{mid}}`. Keep the lower endpoint and stored `\widehat S` unchanged, then repeat the width test.

### stated_returned_assortment_capacity

At return from Algorithm 2, the stated output requirement is that `\widehat S` contain at most `K` items. This applies to the final stored assortment.

### stated_returned_assortment_required_item

At return from Algorithm 2, the stated output requirement is that `\widehat S` contain `i`. The printed initialization and updates do not guarantee this: if no iteration succeeds, the stored assortment remains empty.

### stated_returned_assortment_optimality

The stated output claim requires `\widehat S` to maximize `R(S;\widehat v)` over assortments containing `i` and having at most `K` items. Use `[N]` as the generic universe and `\mathcal A^{(\tau)}` for an Algorithm 1 invocation. No supplied finite-accuracy guarantee establishes that the printed binary search returns an exact maximizer.

For defined finite nonnegative estimates, a candidate universe containing `i`, and positive capacity, enumerating every eligible subset and selecting any largest estimated revenue implements this local maximizing operator exactly at the mathematical level, including all-zero revenues. This fact does not establish the exactness of the printed binary search or repair the sequential construction.

## Unresolved construction boundaries

The estimate ratio can be undefined on allowed purchase histories, and its printed maximum conflicts with the reported utility domain. The error-width expression conflicts with its reported upper bound. The epoch loop has no supported rounding or horizon-termination rule. Algorithm 2 additionally lacks a printed required-item score assignment, shortage handling, a specified invocation accuracy, and a guarantee that its stored output meets the stated must-have and optimality claims.

These issues do not create additional restrictions on the stochastic environment. No clipping, pseudocount, discarded history, rounded duration, terminal truncation, or invented accuracy schedule is part of the model. Exact local assortment optimization leaves these full-construction issues unresolved. The specified object remains the sequential TOTE policy design together with its information protocol and printed construction.

A compact submission lists a constant assortment in zero-based item order. The verifier checks that public revenues determine it within capacity, that it maximizes typical revenue throughout the certified utility range, and that zero TOTE regret is attained. A general history-dependent policy requires its own evaluation.
