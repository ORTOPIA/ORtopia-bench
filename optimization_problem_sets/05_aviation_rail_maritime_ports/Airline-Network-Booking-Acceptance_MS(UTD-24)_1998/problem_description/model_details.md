# Adapted stochastic network revenue-management control

## Scenario and formulation scope

An airline decides whether to accept itinerary requests before departure. Each itinerary consumes seats on one or more flight legs, so accepting a request can reduce the capacity available for later requests on several itineraries. Both arrivals and offered revenues are uncertain and may change as departure approaches. The aim is to maximize expected total revenue while respecting every leg's capacity. There are no cancellations, no-shows, or overselling.

Requests may involve groups. Different group sizes can be represented by separate itinerary columns, with seat consumption reflecting the group size and revenue reflecting the entire group booking.

The selected formulation retains the complete adapted stochastic control problem and represents its optimal value through an exact Bellman characterization. Its computational input family uses nonnegative integer capacities and seat consumptions, together with continuous uniform fares on mutually exclusive itinerary-arrival branches. These are restrictions of the selected input family, not universal assumptions about the general control problem. Fares remain continuous, and their expectations are integrated exactly.

Time counts backward. The starting horizon is `k`; decisions execute from `k` down to one. The indices `t` and `q` denote periods remaining, with `q` also indexing Bellman layers. Bellman values are constructed from layer zero upward. The starting inventory is `x`, while `y` denotes inventory at a particular decision epoch.

## Sets and indices

- `I` is the leg index set, containing the integers from one through `m`. The index `i` identifies a leg.
- `N` is the itinerary index set, containing the integers from one through `n`. The indices `j` and `\ell` identify itineraries. Columns for different group sizes are distinct members.
- `Q` contains the decision-time indices from one through `k`. It is empty when `k` is zero. Bellman values additionally have a time-zero layer. The index `s` is used when aggregating over time indices.
- `P_T` contains the request-law indices from one through `T`. It includes every controlled period and any additional observations admitted by the selected information encoding.
- `E_n` contains `e_0` and the vectors `e_j` for all `j` in `N`. These represent rejection and selection of a single itinerary, respectively.
- `\mathcal{S}` is the request support. It contains every vector obtained by scaling a member of `E_n` by a nonnegative magnitude `\alpha`. Equivalently, its vectors have nonnegative components and at most one positive component. The symbol `r` denotes a realized request vector, and `r^j` denotes its itinerary component.
- `\mathcal{B}` contains event labels from zero through `n`. Label zero represents no request. Label `j` represents a positive request for itinerary `j`.
- `\mathcal{X}(x)` is the complete integer inventory grid for the selected computational family. For every leg `i`, the corresponding component ranges over all integers from zero through `x^i`, inclusive. All combinations are included, even states unreachable from the specified starting inventory. States are ordered lexicographically.
- `\mathcal{H}_d` contains every length-`d` sequence of labels from `\mathcal{B}`. At depth zero it contains the empty sequence. These categorical histories are used for counting; they do not enumerate continuous fares or replace the request process with a finite scenario tree.
- `\mathcal{U}(y)` contains the actions in `E_n` whose seat consumption fits inventory `y` on every leg. The notation `\mathcal{U}(x)` has the same meaning when `x` denotes inventory at the current decision epoch, rather than necessarily the starting inventory.

## Parameters, network data, and request laws

### Dimensions and inventory

The parameters `m` and `n` are positive integers. The starting horizon `k` is a nonnegative integer; nonterminal instances have at least one decision period. The selected encoding supplies a finite positive integer `T` that is at least `k`, together with request distributions through `T`. The printed formulation does not define `T` or establish its relationship to the starting horizon; the selected relationship is an instance convention.

The matrix `A` has `m` rows and `n` columns. Its entry `a_{ij}` is the number of seats on leg `i` consumed by itinerary `j`. The notation `A^j` identifies column `j`, and `A_i` identifies row `i`. A zero entry means that the itinerary does not use the leg. Each column is a multiple of its itinerary's incidence vector: all positive entries in that column equal its group size. For a one-seat request, the column is the incidence vector itself. The selected computational family uses nonnegative integer entries.

The vector `x` contains the starting leg capacities, with component `x^i` for leg `i`. Its components are finite nonnegative integers in the selected computational family. The general model does not impose this integer-grid restriction or a universal numerical capacity bound. The symbol `y` labels current inventory states; it is not an additional freely chosen inventory variable.

The vector `e_0` is the zero vector with `n` components. For each itinerary `j`, the vector `e_j` has a one in component `j` and zeros elsewhere.

### Arrival probabilities and continuous fares

For every `t` in `P_T` and `j` in `N`, the parameter `p_t^j` is the probability of a positive itinerary-`j` arrival. Each probability lies between zero and one, inclusive. At each time, adding these probabilities over all itineraries must give at most one. The parameter `p_t^0` is the remainder after subtracting that total from one and is the no-arrival probability.

For every such time and itinerary, `b_t^j` is a finite, strictly positive fare endpoint. Conditional on selecting itinerary event `j`, the fare has a continuous uniform distribution between zero and `b_t^j`. Thus the fare is positive with probability one on that event. Endpoints are supplied even for zero-probability events; those events have zero weight and require no division by their arrival probability.

The input arrays for `p_t^j` and `b_t^j` each have `T` rows and `n` columns. Probabilities and endpoints can vary with time. No particular ordering of itinerary arrivals is assumed.

### Request process and distribution functions

The exogenous vector `R_t` is a random input, not a decision variable or a finite sample array. Its component `R_t^j` records the offered revenue for itinerary `j`. A positive component identifies the arriving itinerary; a zero component means no request for that itinerary. The zero vector means no request at all.

Independently at each time, select a label from `\mathcal{B}` using the probabilities just defined. Label zero produces `e_0`. Label `j` produces a request vector whose component `j` is the uniformly distributed fare and whose other components are zero. Consequently, `R_t` belongs to `\mathcal{S}`. Independence applies across time; components within a period are mutually exclusive, not independent.

The function `F_t(r)` is the joint cumulative distribution function of `R_t`. For a vector `r` with any negative component, its value is zero. Otherwise, begin with `p_t^0`. For each itinerary `j` in `N`, divide `r^j` by `b_t^j`, take the smaller of that ratio and one, multiply it by `p_t^j`, and add the result. This specifies the complete joint distribution without sampling.

The function `F_t^j(r)` is the unconditional cumulative distribution function of component `R_t^j`; its argument `r` is a scalar in this use. It includes the probability mass at zero. For a negative argument, its value is zero. From zero through `b_t^j`, inclusive, begin with one minus `p_t^j` and add `p_t^j` multiplied by the argument divided by `b_t^j`. At and above `b_t^j`, its value is one. The two descriptions agree at the upper endpoint. Its mean is obtained by multiplying `p_t^j` by `b_t^j` and dividing by two.

These laws satisfy the general requirements of known joint distributions supported on `\mathcal{S}`, independence across periods, continuity of each marginal at strictly positive revenue values, and finite component means. The general process is defined for positive time indices; the selected finite instance supplies the laws needed through `T`.

The symbol `\mathcal{F}_t` denotes the information sigma-algebra at decision time `t`. It is distinct from the distribution function `F_t(r)`. Its precise information restriction and the qualification concerning `T` are stated under Adaptation.

## Decision and endogenous variables

- `u_q(y,r)` is the acceptance rule for every `q` in `Q`, every `y` in `\mathcal{X}(x)`, and every `r` in `\mathcal{S}`. Each of its `n` components is binary. A component equal to one selects that itinerary, while zero does not. The notation `u_t` denotes the realized action process. At the starting epoch, `u_k(x,r)` denotes the vector rule, and `u_k^j(x,r^j)` denotes its itinerary component in the current-state description. The complete rule remains endogenous over the continuous request support.
- `J_q(y)` is a continuous, nonnegative optimal expected-revenue value for every `y` in `\mathcal{X}(x)` and every time layer from zero through `k`. Its upper bound is obtained by multiplying `p_s^j` by `b_s^j` for each time `s` from one through `q` and each itinerary `j` in `N`, then adding all those products. An empty time aggregation gives zero.
- `\Delta_{q,y,j}` is a continuous, nonnegative opportunity-cost threshold for every `q` in `Q`, every `y` in `\mathcal{X}(x)`, and every itinerary `j` whose column `A^j` fits `y` componentwise. Its upper bound is obtained by multiplying `p_s^\ell` by `b_s^\ell` and adding over all itineraries `\ell` in `N` and all times `s` from one through the period immediately preceding `q`. At the first Bellman layer this bound is zero. No threshold is defined or required for a capacity-infeasible itinerary.
- `G_{q,y,j}` is a continuous expected positive-surplus contribution for the same feasible time-state-itinerary triples as `\Delta_{q,y,j}`. It is nonnegative and cannot exceed half of `b_q^j`.

The value, threshold, and surplus quantities are endogenous reformulation quantities, not input parameters. Constructing their values recursively does not change that status or authorize fixing them arbitrarily before optimization.

## Objective

Maximize `J_k(x)`, the expected total revenue attainable from starting inventory `x` with `k` periods remaining. In the original control formulation, each realized `u_t` selects at most one component of `R_t`. The period revenue is the selected component, with zero revenue for rejection. Add these revenues over all `t` in `Q`, take their expectation under the joint request process, and maximize over acceptance processes satisfying the constraints below.

The Bellman equalities describe this same optimal value. They do not describe the revenue of every feasible original policy: an arbitrary feasible policy need not provide values satisfying the optimal Bellman equalities.

## Constraints

### Almost-sure cumulative capacity

For every leg `i` in `I`, determine the seats consumed in each period `t` in `Q` by multiplying each entry `a_{ij}` by the corresponding selected component of `u_t` and adding over `j` in `N`. Add that consumption across all controlled periods. The result must not exceed `x^i` with probability one. This preserves the original cumulative restriction on starting capacity, rather than merely limiting expected consumption.

### Zero-or-single-itinerary action

At every time `t` in `Q`, the action `u_t` must belong to `E_n`. It must therefore be either `e_0` or exactly one of the unit vectors `e_j`. Rejection is permitted, and at most one itinerary can be selected in a period. This original feasible-action condition contains no additional requirement matching the selected component to the realized request.

### Adaptation

For each `t` in `Q`, `u_t` must be measurable with respect to `\mathcal{F}_t`. This sigma-algebra is generated by the request vectors whose time indices run from `t` through the printed upper index `T`, inclusive. An action can depend on this information, but cannot use requests outside the permitted information set.

The printed generator reuses `k` as its request-index symbol, while the accompanying history description begins at the starting horizon `k`. The printed passages do not define `T` or explain its relationship to that horizon. This qualification is retained; `T` is not universally replaced by `k`.

In the selected instance encoding, `T` is at least `k`. Observations with larger indices than the starting horizon precede the controlled horizon because time counts backward. Their independence from requests within the horizon means they cannot improve the Bellman optimal value. A rule using current inventory and the current request is measurable under this encoding and attains the same optimum.

### Current-state action feasibility

For every `q` in `Q`, every `y` in `\mathcal{X}(x)`, and every realization `r` in `\mathcal{S}`, the action `u_q(y,r)` must belong to `\mathcal{U}(y)`. It must be a member of `E_n`, and its seat consumption computed using `A` must not exceed current inventory on any leg.

After a rejection, inventory remains unchanged. After selection of itinerary `j`, reduce each leg's inventory by the corresponding component of `A^j`, then continue with one fewer period remaining. Every feasible successor belongs to `\mathcal{X}(x)`. These transitions and the current-inventory checks preserve cumulative capacity along every execution of the reconstructed policy. They do not add a request-matching constraint to the original action set.

### Bellman boundary

For every state `y` in `\mathcal{X}(x)`, `J_0(y)` must be zero. Once no periods remain, no further revenue can be earned. The inherited boundary condition applies to every state in the general model; the finite representation enforces it at every grid state.

### Opportunity-cost definition

For every `q` in `Q`, every `y` in `\mathcal{X}(x)`, and every capacity-feasible itinerary `j` in `N`, `\Delta_{q,y,j}` must equal the difference between two values in the immediately preceding Bellman layer. Start with the value at inventory `y`, then subtract the value at the successor inventory obtained by removing column `A^j` from `y`.

This difference measures the future optimal revenue forgone by consuming the itinerary's seats now. Additional inventory cannot decrease optimal revenue, which supports the nonnegative threshold domain. The definition is not evaluated for infeasible itineraries.

### Exact continuous-revenue integration

For each feasible triple indexed by `q`, `y`, and `j`, `G_{q,y,j}` must equal the exact conditional expectation of the positive surplus of the fare above `\Delta_{q,y,j}`. The symbol `U_{qj}` denotes a fare with a continuous uniform distribution between zero and `b_q^j`. For each fare realization, subtract the threshold and retain the larger of the resulting surplus and zero.

The integration function is named `\phi`. Its local argument `b` is a strictly positive uniform endpoint, and its local argument `d` is a threshold. Its complete definition has three cases:

- When `d` is nonpositive, take half of `b` and subtract `d`.
- When `d` is strictly between zero and `b`, subtract `d` from `b`, square the difference, and divide by twice `b`.
- When `d` is at least `b`, return zero.

For the model, use `b_q^j` as the endpoint and `\Delta_{q,y,j}` as the threshold, and require `G_{q,y,j}` to equal the resulting function value. Adjacent cases agree at zero and at the endpoint. The model's thresholds are nonnegative, but the complete definition of `\phi` is retained.

These are exact defining equalities. Neither sampled fares, finite fare categories, approximate quadrature, nor an inequality envelope can replace this integration relation.

### Exact Bellman recursion

For every `q` in `Q` and every `y` in `\mathcal{X}(x)`, `J_q(y)` must equal the preceding Bellman layer's value at the same inventory plus the expected improvement from current arrivals. For every itinerary `j` whose column `A^j` fits `y`, multiply `p_q^j` by `G_{q,y,j}` and add these contributions. Include every feasible itinerary, even when its arrival probability is zero. If none is feasible, the value remains the preceding layer's value.

The unchanged-inventory value already accounts for rejection, no arrival, and capacity-infeasible requests. Accordingly, no separate positive-surplus contribution is needed for the no-arrival event.

This is the exact evaluation of the inherited Bellman characterization under the specified request law. That characterization maximizes expected immediate revenue plus the preceding layer's value at postdecision inventory, allowing a feasible action to be chosen after the current request is observed. Analytic integration of this comparison gives the recursion above without removing any decision stage or continuous fare realization.

### Optimal acceptance-rule representation

For every `q` in `Q` and every `y` in `\mathcal{X}(x)`, the rule `u_q(y,r)` must choose `e_0` when the request vector is zero.

For each itinerary `j` in `N` and every strictly positive fare magnitude `\alpha` on that itinerary's request branch, first check whether `A^j` fits `y` on every leg. If it does not, choose `e_0` without evaluating an undefined threshold. If it does, compare `\alpha` with `\Delta_{q,y,j}`. Choose `e_j` when the fare is at least the threshold, including equality; otherwise choose `e_0`. Every other component of the action is zero.

This defines the policy over the entire continuous support. It constructs an optimal representative of the original admissible process rather than adding request matching to the original feasible-action definition. For a feasible arriving itinerary, acceptance improves on rejection precisely when its fare covers the defined opportunity cost. Selecting a different, zero-revenue component cannot improve on rejection because it consumes inventory without immediate revenue and optimal future value is nondecreasing in inventory.

## Interpretation and construction qualifications

The printed distribution interpretation contains an inconsistency: it describes the conditional positive-fare cumulative distribution by dividing the unconditional value `F_t^j(r)` by the arrival probability obtained from one minus `F_t^j(0)`. Its numerator does not remove the mass at zero. That expression is retained as a documented inconsistency, not imposed or evaluated as a constraint. No convention is supplied for a zero denominator. The selected request law is instead specified directly by its event mixture and unconditional distribution functions, including zero-probability branches.

A universal revenue-support constant `C` belongs to separate asymptotic assumptions and is not imposed on the general adapted control problem. The bounded uniform endpoints used here are a choice of the selected input family.

The complete finite representation retains every inventory state, every time layer, and every feasible itinerary branch. Continuous revenue histories remain uncountable; categorical-history counts do not make them finite. Bellman values and complete threshold rules provide the exact representation for this input family.

A solver representation using disjunctions and quadratic equalities would require separate construction and validation, including any added selectors or auxiliary variables. No solver execution, numerical witness validation, measured resource use, or backend readiness is established here.
