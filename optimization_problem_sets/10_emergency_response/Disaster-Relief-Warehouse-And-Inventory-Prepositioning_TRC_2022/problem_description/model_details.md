# Distributionally robust warehouse location and relief inventory planning

## Scenario and formulation scope

Before a disaster season, an emergency management organization chooses warehouse locations and quantities of relief items to preposition. After disasters occur, it distributes usable inventory, procures additional supplies subject to availability, and incurs transportation, unused-inventory, and unmet-demand costs. Disaster occurrence, demand, inventory usability, procurement availability, and road capacity are uncertain. Their component means and supports are specified, while their joint probability distribution is unknown.

The selected model is formulation (10) with the complete worst-case recourse epigraph (9). It minimizes preparation costs and worst-case expected response costs over the mean-and-support ambiguity set. The first-stage supply available for prepositioning is unlimited. Post-disaster procurement is limited and described as more expensive, without a fixed numerical cost ratio. The general occurrence domain imposes neither exclusivity between disaster levels nor prescribed disaster counts.

## Sets and indices

- `\mathcal N` is the finite set of network nodes. `i` and `j` identify nodes.
- `I` is the set of candidate warehouse sites and is a subset of `\mathcal N`. The selected node-indexed decisions and displayed constraints use `I`. Every road endpoint must have the required site-indexed components. Taking all nodes as candidate sites satisfies this coverage requirement, but does not replace the stated subset relationship.
- `\mathcal A` is the set of directed road arcs, each identified by an ordered origin `i` and destination `j`. Reverse directions are distinct arcs. The set may be empty.
- `\mathcal T` is the finite set of relief-item types, indexed by `t`; it is not a time set.
- `L` is the finite set of disaster levels, indexed by `l`. The symbol `l'` is an alternative level index in the destination-capacity recourse constraint.
- `\mathcal R_q`, `\mathcal R_d`, `\mathcal R_\rho`, `\mathcal R_M`, and `\mathcal R_V` are the supports of occurrence, demand, usable inventory fraction, procurement availability, and affected road capacity, respectively.
- `\mathcal R` is the Cartesian product of these five supports. `\mathcal B` is its Borel sigma-field. `\mathcal P(\mathcal R)` denotes all probability measures on this measurable support, and `\mathbb P` denotes such a measure.
- `\mathcal F(\mathcal R,\mu)` is the ambiguity set of supported probability measures with the prescribed component means. `\mathbb E_{\mathbb P}` denotes expectation under `\mathbb P`.

## Fixed parameters and uncertain quantities

All numerical cost and capacity data are finite. The costs and capacity-consumption parameters listed below are nonnegative.

- For each node `i` in `\mathcal N`, `f_i` is the warehouse opening cost and `S_i` is warehouse storage capacity. The selected outer model uses their entries for sites in `I`.
- For each item `t` in `\mathcal T`, `s_t` is storage consumed per unit, `c_t^a` is acquisition cost, `c_t^p` is post-disaster procurement cost, `c_t^u` is the unmet-demand penalty, and `c_t^h` is the cost of unused inventory.
- For every item `t` in `\mathcal T` and arc in `\mathcal A`, `c^t_{i,j}` is unit transportation cost. For each item, `v_t` is arc capacity consumed per transported unit. Zero values of `s_t` and `v_t` are permitted.
- For every arc in `\mathcal A`, `\hat V_{i,j}` is nominal road capacity.

The uncertain vector `\xi` contains occurrence, demand, usable fraction, procurement availability, and affected capacity, in that order. For each site `i` in `I` and level `l` in `L`, `q_{i,l}` indicates whether that disaster level occurs at that site, and `\rho_{i,l}` describes the usable fraction of prepositioned inventory. For every item `t`, site `i`, and level `l`, `d_{t,i,l}` is demand and `M_{t,i,l}` is the procurement limit. For each arc and level, `V_{i,j,l}` is affected capacity associated with that disaster level at either endpoint. Occurrence components and interval realizations are uncertain inputs to recourse; the inner maximization chooses their worst-case realizations.

The fixed lower and upper support endpoints are `\underline d_{t,i,l}` and `\overline d_{t,i,l}`, `\underline\rho_{i,l}` and `\overline\rho_{i,l}`, `\underline M_{t,i,l}` and `\overline M_{t,i,l}`, and `\underline V_{i,j,l}` and `\overline V_{i,j,l}`. Each lower endpoint is nonnegative, and its finite upper endpoint is no smaller. Coincident endpoints are allowed. There is no universal additional upper bound of one on usable fractions and no universal requirement that affected capacities be below nominal capacities.

The fixed widths `\Delta d_{t,i,l}`, `\Delta\rho_{i,l}`, `\Delta M_{t,i,l}`, and `\Delta V_{i,j,l}` are obtained by subtracting each lower endpoint from its corresponding upper endpoint.

The fixed means are `\mu^q_{i,l}`, `\mu^d_{t,i,l}`, `\mu^\rho_{i,l}`, `\mu^M_{t,i,l}`, and `\mu^V_{i,j,l}`. Together they form `\mu`, in the same family order as `\xi`. Every occurrence mean lies between zero and one, inclusive; every other mean lies within its component interval. These means are unconditional component expectations and do not specify a joint distribution.

## Support and ambiguity requirements

### Support (3a)

For every site `i` in `I` and level `l` in `L`, `q_{i,l}` is either zero or one. These explicit components define the operative occurrence support `\mathcal R_q`; the unqualified printed exponent `N` is not assigned a new dimension. For each item `t` in `\mathcal T`, site `i` in `I`, and level `l` in `L`, `d_{t,i,l}` is nonnegative and lies between `\underline d_{t,i,l}` and `\overline d_{t,i,l}`, inclusive. These demand intervals define `\mathcal R_d`.

### Support (3b)

For every site `i` in `I` and level `l` in `L`, `\rho_{i,l}` is nonnegative and lies between `\underline\rho_{i,l}` and `\overline\rho_{i,l}`, inclusive. These intervals define `\mathcal R_\rho`.

### Support (3c)

For every item `t` in `\mathcal T`, site `i` in `I`, and level `l` in `L`, `M_{t,i,l}` is nonnegative and lies between `\underline M_{t,i,l}` and `\overline M_{t,i,l}`, inclusive. These intervals define `\mathcal R_M`. The level scope follows the explicit component and moment definitions despite the omitted level in the printed support quantifier.

### Support (3d)

For every arc in `\mathcal A` and level `l` in `L`, `V_{i,j,l}` is nonnegative and lies between `\underline V_{i,j,l}` and `\overline V_{i,j,l}`, inclusive. These intervals define `\mathcal R_V`.

### Ambiguity definition (4)

A measure `\mathbb P` belongs to `\mathcal F(\mathcal R,\mu)` precisely when it is a probability measure on `\mathcal R` and satisfies every component expectation below. The full interval interiors remain in the support. No independence, covariance, distribution-shape, or finite-scenario restriction is imposed.

### Demand moments (B.1b)

For each item `t` in `\mathcal T`, site `i` in `I`, and level `l` in `L`, the expectation of `d_{t,i,l}` under `\mathbb P` must equal `\mu^d_{t,i,l}`. The corresponding unrestricted moment multiplier is `\alpha_{t,i,l}`.

### Procurement moments (B.1c)

For each item `t` in `\mathcal T`, site `i` in `I`, and level `l` in `L`, the expectation of `M_{t,i,l}` under `\mathbb P` must equal `\mu^M_{t,i,l}`. Its unrestricted moment multiplier is `\phi_{t,i,l}`.

### Usable-fraction moments (B.1d)

For every site `i` in `I` and level `l` in `L`, the expectation of `\rho_{i,l}` under `\mathbb P` must equal `\mu^\rho_{i,l}`. Its unrestricted moment multiplier is `\gamma_{i,l}`.

### Capacity moments (B.1e)

For every arc in `\mathcal A` and level `l` in `L`, the expectation of `V_{i,j,l}` under `\mathbb P` must equal `\mu^V_{i,j,l}`. Its unrestricted moment multiplier is `\tau_{i,j,l}`.

### Occurrence moments (B.1f)

For every site `i` in `I` and level `l` in `L`, the expectation of `q_{i,l}` under `\mathbb P` must equal `\mu^q_{i,l}`. Its unrestricted moment multiplier is `\lambda_{i,l}`.

### Probability normalization (B.1g)

The total mass assigned by `\mathbb P` to `\mathcal R` must be one. The unrestricted normalization multiplier `\theta` belongs to the moment-duality derivation and is not an additional decision in formulation (10).

## Decision variables and their roles

The outer minimization chooses the following variables:

- `o_i`, for each site `i` in `I`, is binary and indicates an open warehouse when it is one.
- `z_{t,i}`, for every item `t` in `\mathcal T` and site `i` in `I`, is a nonnegative continuous prepositioned quantity. There is only this inventory family.
- `\alpha_{t,i,l}` and `\phi_{t,i,l}`, for every item, site, and level, are unrestricted continuous demand and procurement moment multipliers.
- `\gamma_{i,l}` and `\lambda_{i,l}`, for every site and level, are unrestricted continuous usable-fraction and occurrence moment multipliers.
- `\tau_{i,j,l}`, for every arc and level, is an unrestricted continuous capacity moment multiplier.
- `\delta` is an unrestricted continuous scalar representing the complete recourse epigraph. It has no separate nonnegativity restriction.

For fixed outer arguments, the inner maximization chooses continuous recourse-dual variables `\beta_{t,i}` and `\Gamma_{t,i}` for each item and site, and `\psi_{i,j}` and `\varphi_{i,j}` for each arc. Their constraints are listed below. The multiplier `\phi_{t,i,l}` is distinct from `\varphi_{i,j}`.

The inner binary variables are `q_{i,l}`, `a_{t,i,l}`, `\Theta_{i,l}`, `\kappa_{t,i,l}`, and `\varrho_{i,j,l}`, with the component ranges stated in their domain constraints. The selector `\varrho_{i,j,l}` is distinct from the usable fraction `\rho_{i,l}`.

For every item, site, and level, the inner continuous auxiliaries are `k_{t,i,l}`, `a'_{t,i,l}`, `h_{t,i,l}`, `g_{t,i,l}`, `F_{t,i,l}`, `\kappa'_{t,i,l}`, and `\pi_{t,i,l}`. For every site and level, `\Theta'_{i,l}` is continuous. For every arc and level, `\eta_{i,j,l}`, `\varrho'_{i,j,l}`, `\Phi_{i,j,l}`, `\varpi_{i,j,l}`, `b_{i,j,l}`, and `\Lambda_{i,j,l}` are continuous.

The variable `k_{t,i,l}` lies between `\underline\beta_{t,i}` and `\overline\beta_{t,i}`. The primed variables and `b_{i,j,l}` lie between zero and one and receive no additional integrality declaration. The auxiliaries `F_{t,i,l}`, `\pi_{t,i,l}`, `\eta_{i,j,l}`, `\Phi_{i,j,l}`, `\varpi_{i,j,l}`, and `\Lambda_{i,j,l}` are nonpositive. The variables `h_{t,i,l}` and `g_{t,i,l}` have no separate sign restrictions. All auxiliaries satisfy their complete replacement rows below; their product interpretations do not add nonlinear equalities.

## Bound coefficients and admitted input domain

For each item `t` and site `i`, `\underline\beta_{t,i}` is the negative of `c_t^h`, and `\overline\beta_{t,i}` is `c_t^u`. The fixed coefficient `\underline\Gamma_{t,i}` is the smaller of zero and the amount obtained by subtracting `c_t^u` from `c_t^p`. These decorated symbols are coefficients, not additional decision variables.

The finite arc-bound construction applies only to a screened input subset. For every arc, subtract `\hat V_{i,j}` from each `\underline V_{i,j,l}`, retain the smaller of that difference and zero for each level `l` in `L`, total these retained amounts, and add `\hat V_{i,j}`. The result must be nonnegative. This screen guarantees that both endpoint-based effective-capacity coefficients remain nonnegative for every allowed occurrence pattern and supported capacity realization. It screens data and does not restrict occurrence decisions.

For each admitted arc, begin with zero as a candidate coefficient. For every item `t` in `\mathcal T` whose `v_t` is strictly positive, subtract `c_t^h` and `c_t^u` from `c^t_{i,j}`, then divide the result by `v_t`; include that result as another candidate. Assign the smallest candidate to both `\underline\psi_{i,j}` and `\underline\varphi_{i,j}`. Both coefficients are finite and nonpositive. Items with zero `v_t` are never divided by or perturbed; their original arc-dual constraints remain. If no item has positive `v_t`, both coefficients are zero. When there are no arcs, this construction and the screen have no instances.

These are bounds for representatives preserving the inner optimal value on the admitted subset. Raising `\Gamma_{t,i}` to the smaller of zero and procurement cost after subtracting `\beta_{t,i}` preserves feasibility and cannot decrease the maximization objective because its procurement-availability coefficient is nonnegative. Similarly, raising either arc dual to its derived lower coefficient preserves arc feasibility; the screen ensures that doing so cannot decrease its objective contribution. The original nonpositive dual region still has unbounded negative directions. These arguments do not claim finite lower bounds for all its feasible points.

The arc coefficients are the specified derived construction, not an assignment inferred from the incomplete printed bound discussion. If the screen or finite-data requirements fail, this construction is unsupported. Capacities, occurrence patterns, and zero consumption coefficients must not be altered to make it apply, and no arbitrary large bound is supplied.

## Outer objective (10a)

Minimize the following total over the outer variables:

- For every site `i` in `I`, charge `f_i` multiplied by `o_i`.
- For every site `i` in `I` and item `t` in `\mathcal T`, charge `c_t^a` multiplied by `z_{t,i}`.
- For every site, item, and level, add `\mu^d_{t,i,l}` multiplied by `\alpha_{t,i,l}` and `\mu^M_{t,i,l}` multiplied by `\phi_{t,i,l}`.
- For every site and level, add `\mu^\rho_{i,l}` multiplied by `\gamma_{i,l}` and `\mu^q_{i,l}` multiplied by `\lambda_{i,l}`.
- For every arc in `\mathcal A` and level in `L`, add `\mu^V_{i,j,l}` multiplied by `\tau_{i,j,l}`.
- Add `\delta` once.

The first two contributions are preparation costs. The moment terms together with the complete epigraph account for worst-case expected recourse under the specified ambiguity set.

## Outer constraints

### 1b_storage

For each site `i` in `I`, multiply every `z_{t,i}` by its unit storage requirement `s_t` and total over all items `t` in `\mathcal T`. This total may not exceed `S_i` multiplied by `o_i`. The rule links available warehouse storage to opening. It does not create an inventory bound for items with zero storage requirement.

### 1c_opening_domain

For each site `i` in `I`, `o_i` must be zero or one, representing a closed or open warehouse, respectively.

### 1c_inventory_domain

For every item `t` in `\mathcal T` and site `i` in `I`, `z_{t,i}` is continuous and nonnegative. No separate global prepositioning-supply limit, arbitrary inventory upper bound, or additional opening link is imposed.

### 10c_full_epigraph

The scalar `\delta` must be at least `H`, evaluated using the chosen inventory and all five moment-multiplier families. Here `H` is the complete maximum defined below. Consequently, `\delta` must dominate the inner objective at every feasible inner solution; selecting a single favorable inner solution does not satisfy this requirement.

## Complete inner maximum

### 9a_H_definition

Fix `z_{t,i}`, `\alpha_{t,i,l}`, `\phi_{t,i,l}`, `\gamma_{i,l}`, `\lambda_{i,l}`, and `\tau_{i,j,l}` throughout their declared ranges. Define `H` as the maximum, over all declared inner variables satisfying every inner domain, dual-feasibility, and replacement row below, of the following total:

1. For every site `i` in `I`, item `t` in `\mathcal T`, and level `l` in `L`, add `\underline d_{t,i,l}` multiplied by the amount remaining after subtracting `\alpha_{t,i,l}` from `k_{t,i,l}`. Also add `\Delta d_{t,i,l}` multiplied by the amount remaining after subtracting the product of `\alpha_{t,i,l}` and `a_{t,i,l}` from `h_{t,i,l}`.
2. For every site and item, total `k_{t,i,l}` over all levels, subtract `\beta_{t,i}`, multiply the result by `z_{t,i}`, and add it.
3. For every site and level, total the products of `z_{t,i}` and `k_{t,i,l}` over all items, add `\gamma_{i,l}`, multiply by `\underline\rho_{i,l}`, and subtract the result. Separately, total the products of `z_{t,i}` and `g_{t,i,l}` over all items, add the product of `\Theta_{i,l}` and `\gamma_{i,l}`, multiply by `\Delta\rho_{i,l}`, and subtract that result as well.
4. For every site, item, and level, add `\underline M_{t,i,l}` multiplied by the amount remaining after subtracting `\phi_{t,i,l}` from `F_{t,i,l}`. Also add `\Delta M_{t,i,l}` multiplied by the amount remaining after subtracting the product of `\phi_{t,i,l}` and `\kappa_{t,i,l}` from `\pi_{t,i,l}`.
5. For every arc and level, add `\eta_{i,j,l}` and `\varpi_{i,j,l}`, subtract `\tau_{i,j,l}`, multiply by `\underline V_{i,j,l}`, and add the result. Separately, add `\Phi_{i,j,l}` and `\Lambda_{i,j,l}`, subtract the product of `\varrho_{i,j,l}` and `\tau_{i,j,l}`, multiply by `\Delta V_{i,j,l}`, and add the result.
6. For every arc, subtract the total of `\eta_{i,j,l}` over levels from `\psi_{i,j}`, multiply by `\hat V_{i,j}`, and add the result. Also subtract the total of `\varpi_{i,j,l}` over levels from `\varphi_{i,j}`, multiply by `\hat V_{i,j}`, and add that result. These are separate arc totals, outside the arc-and-level totals in the preceding contribution.
7. For every site and level, subtract the product of `q_{i,l}` and `\lambda_{i,l}`.

This objective accounts for demand, available prepositioned inventory, procurement availability, both endpoint capacity effects, and the moment adjustments. Both `q_{i,l}` and `k_{t,i,l}` are inner decisions despite their omission from the printed maximization subscript.

## Inner dual-feasibility constraints

### 7a_arc_dual_feasibility

For every arc in `\mathcal A` and item `t` in `\mathcal T`, subtract the origin balance dual `\beta_{t,i}` from the destination balance dual `\beta_{t,j}`, then add `v_t` times `\psi_{i,j}` and `v_t` times `\varphi_{i,j}`. The resulting total may not exceed `c^t_{i,j}`. This is dual feasibility for shipment along the arc, accounting for both endpoint capacity constraints.

### 7b_procurement_dual_feasibility

For every site `i` in `I` and item `t` in `\mathcal T`, the total of `\beta_{t,i}` and `\Gamma_{t,i}` may not exceed `c_t^p`. This enforces dual feasibility for post-disaster procurement.

### 7c_beta_lower

For every site `i` in `I` and item `t` in `\mathcal T`, `\beta_{t,i}` must be at least the negative of `c_t^h`. This is the balance-dual bound associated with unused inventory.

### 7c_beta_upper

For every site `i` in `I` and item `t` in `\mathcal T`, `\beta_{t,i}` may not exceed `c_t^u`. This is the balance-dual bound associated with unmet demand.

### 7d_Gamma_sign

For every item `t` in `\mathcal T` and site `i` in `I`, `\Gamma_{t,i}` is nonpositive, as required by the procurement-limit inequality.

### 7d_psi_sign

For every arc in `\mathcal A`, `\psi_{i,j}` is nonpositive, as required by the origin-based capacity inequality.

### 7d_varphi_sign

For every arc in `\mathcal A`, `\varphi_{i,j}` is nonpositive, as required by the destination-based capacity inequality.

## Inner occurrence and endpoint domains

### 9b_q_domain

For every site `i` in `I` and level `l` in `L`, `q_{i,l}` is binary. One indicates occurrence and zero indicates absence. Different levels at a site are not required to be mutually exclusive, and no count across sites is fixed.

### 9b_a_domain

For every item `t` in `\mathcal T`, site `i` in `I`, and level `l` in `L`, `a_{t,i,l}` is binary. Zero chooses `\underline d_{t,i,l}` and one chooses `\overline d_{t,i,l}`. Equivalently in words, obtain `d_{t,i,l}` by adding to its lower endpoint its width `\Delta d_{t,i,l}` multiplied by this selector.

### 9b_Theta_domain

For every site `i` in `I` and level `l` in `L`, `\Theta_{i,l}` is binary. Obtain `\rho_{i,l}` by adding to `\underline\rho_{i,l}` the width `\Delta\rho_{i,l}` multiplied by `\Theta_{i,l}`. Zero selects the lower endpoint and one the upper endpoint.

### 9b_kappa_domain

For every item `t` in `\mathcal T`, site `i` in `I`, and level `l` in `L`, `\kappa_{t,i,l}` is binary. Obtain `M_{t,i,l}` by adding to `\underline M_{t,i,l}` the width `\Delta M_{t,i,l}` multiplied by `\kappa_{t,i,l}`. Zero selects the lower endpoint and one the upper endpoint.

### 9b_varrho_domain

For every arc in `\mathcal A` and level `l` in `L`, `\varrho_{i,j,l}` is binary. Obtain `V_{i,j,l}` by adding to `\underline V_{i,j,l}` the width `\Delta V_{i,j,l}` multiplied by `\varrho_{i,j,l}`. Zero selects the lower endpoint and one the upper endpoint.

Endpoint selection applies to the inner maximization with outer arguments fixed. It does not replace the interval support of admissible probability measures. If endpoints coincide, either selector value gives the same realization; both values remain allowed.

## Complete product-replacement constraints

### C.3a — occurrence and balance dual

Every row in this subsection applies to each item `t` in `\mathcal T`, site `i` in `I`, and level `l` in `L`. Together they make `k_{t,i,l}` represent the product of `q_{i,l}` and `\beta_{t,i}`.

- **C3a_1:** `k_{t,i,l}` must be at least `q_{i,l}` multiplied by `\underline\beta_{t,i}`.
- **C3a_2:** `k_{t,i,l}` must be at least `\beta_{t,i}` plus `\overline\beta_{t,i}` multiplied by the amount obtained by subtracting one from `q_{i,l}`.
- **C3a_3:** `k_{t,i,l}` may not exceed `q_{i,l}` multiplied by `\overline\beta_{t,i}`.
- **C3a_4:** `k_{t,i,l}` may not exceed `\beta_{t,i}` plus `\underline\beta_{t,i}` multiplied by the amount obtained by subtracting one from `q_{i,l}`.

### C.3b — joint demand and occurrence selector

Every row applies to each item `t` in `\mathcal T`, site `i` in `I`, and level `l` in `L`. Together they make the continuous `a'_{t,i,l}` represent the joint activation of `a_{t,i,l}` and `q_{i,l}`.

- **C3b_1:** `a'_{t,i,l}` must be nonnegative.
- **C3b_2:** `a'_{t,i,l}` may not exceed `q_{i,l}`.
- **C3b_3:** `a'_{t,i,l}` may not exceed `a_{t,i,l}`.
- **C3b_4:** `a'_{t,i,l}` must be at least the total of `a_{t,i,l}` and `q_{i,l}` after subtracting one.

### C.3c — selected demand and balance dual

Every row applies to each item `t` in `\mathcal T`, site `i` in `I`, and level `l` in `L`. Together they make `h_{t,i,l}` represent the product of `a'_{t,i,l}` and `\beta_{t,i}`.

- **C3c_1:** `h_{t,i,l}` must be at least `a'_{t,i,l}` multiplied by `\underline\beta_{t,i}`.
- **C3c_2:** `h_{t,i,l}` must be at least `\beta_{t,i}` plus `\overline\beta_{t,i}` multiplied by the amount obtained by subtracting one from `a'_{t,i,l}`.
- **C3c_3:** `h_{t,i,l}` may not exceed `a'_{t,i,l}` multiplied by `\overline\beta_{t,i}`.
- **C3c_4:** `h_{t,i,l}` may not exceed `\beta_{t,i}` plus `\underline\beta_{t,i}` multiplied by the amount obtained by subtracting one from `a'_{t,i,l}`.

### C.3d — joint usable-fraction and occurrence selector

Every row applies to each site `i` in `I` and level `l` in `L`. Together they make the continuous `\Theta'_{i,l}` represent the joint activation of `\Theta_{i,l}` and `q_{i,l}`.

- **C3d_1:** `\Theta'_{i,l}` must be nonnegative.
- **C3d_2:** `\Theta'_{i,l}` may not exceed `q_{i,l}`.
- **C3d_3:** `\Theta'_{i,l}` may not exceed `\Theta_{i,l}`.
- **C3d_4:** `\Theta'_{i,l}` must be at least the total of `\Theta_{i,l}` and `q_{i,l}` after subtracting one.

### C.3e — selected usable fraction and balance dual

Every row applies to each item `t` in `\mathcal T`, site `i` in `I`, and level `l` in `L`. Together they make `g_{t,i,l}` represent the product of `\Theta'_{i,l}` and `\beta_{t,i}`.

- **C3e_1:** `g_{t,i,l}` must be at least `\Theta'_{i,l}` multiplied by `\underline\beta_{t,i}`.
- **C3e_2:** `g_{t,i,l}` must be at least `\beta_{t,i}` plus `\overline\beta_{t,i}` multiplied by the amount obtained by subtracting one from `\Theta'_{i,l}`.
- **C3e_3:** `g_{t,i,l}` may not exceed `\Theta'_{i,l}` multiplied by `\overline\beta_{t,i}`.
- **C3e_4:** `g_{t,i,l}` may not exceed `\beta_{t,i}` plus `\underline\beta_{t,i}` multiplied by the amount obtained by subtracting one from `\Theta'_{i,l}`.

### C.3f — occurrence and procurement dual

Every row applies to each item `t` in `\mathcal T`, site `i` in `I`, and level `l` in `L`. Together they make `F_{t,i,l}` represent the product of `q_{i,l}` and `\Gamma_{t,i}`, using the supported representative bound.

- **C3f_1:** `F_{t,i,l}` must be at least `q_{i,l}` multiplied by `\underline\Gamma_{t,i}`.
- **C3f_2:** `F_{t,i,l}` must be at least `\Gamma_{t,i}`.
- **C3f_3:** `F_{t,i,l}` must be nonpositive.
- **C3f_4:** `F_{t,i,l}` may not exceed `\Gamma_{t,i}` plus `\underline\Gamma_{t,i}` multiplied by the amount obtained by subtracting one from `q_{i,l}`.

### C.3g — joint procurement and occurrence selector

Every row applies to each item `t` in `\mathcal T`, site `i` in `I`, and level `l` in `L`. Together they make the continuous `\kappa'_{t,i,l}` represent the joint activation of `\kappa_{t,i,l}` and `q_{i,l}`.

- **C3g_1:** `\kappa'_{t,i,l}` must be nonnegative.
- **C3g_2:** `\kappa'_{t,i,l}` may not exceed `q_{i,l}`.
- **C3g_3:** `\kappa'_{t,i,l}` may not exceed `\kappa_{t,i,l}`.
- **C3g_4:** `\kappa'_{t,i,l}` must be at least the total of `\kappa_{t,i,l}` and `q_{i,l}` after subtracting one.

### C.3h — selected procurement dual

Every row applies to each item `t` in `\mathcal T`, site `i` in `I`, and level `l` in `L`. Together they make `\pi_{t,i,l}` represent the product of `\kappa'_{t,i,l}` and `\Gamma_{t,i}`.

- **C3h_1:** `\pi_{t,i,l}` must be at least `\kappa'_{t,i,l}` multiplied by `\underline\Gamma_{t,i}`.
- **C3h_2:** `\pi_{t,i,l}` must be at least `\Gamma_{t,i}`.
- **C3h_3:** `\pi_{t,i,l}` must be nonpositive.
- **C3h_4:** `\pi_{t,i,l}` may not exceed `\Gamma_{t,i}` plus `\underline\Gamma_{t,i}` multiplied by the amount obtained by subtracting one from `\kappa'_{t,i,l}`.

### C.3i — origin occurrence and capacity dual

Every row applies to each arc in `\mathcal A` and level `l` in `L`, with no item index. Together they make `\eta_{i,j,l}` represent the product of origin occurrence `q_{i,l}` and `\psi_{i,j}`.

- **C3i_1:** `\eta_{i,j,l}` must be at least `q_{i,l}` multiplied by `\underline\psi_{i,j}`.
- **C3i_2:** `\eta_{i,j,l}` must be at least `\psi_{i,j}`.
- **C3i_3:** `\eta_{i,j,l}` must be nonpositive.
- **C3i_4:** `\eta_{i,j,l}` may not exceed `\psi_{i,j}` plus `\underline\psi_{i,j}` multiplied by the amount obtained by subtracting one from `q_{i,l}`.

### C.3j — joint capacity and origin-occurrence selector

Every row applies to each arc in `\mathcal A` and level `l` in `L`. Together they make the continuous `\varrho'_{i,j,l}` represent the joint activation of `\varrho_{i,j,l}` and origin occurrence `q_{i,l}`.

- **C3j_1:** `\varrho'_{i,j,l}` must be nonnegative.
- **C3j_2:** `\varrho'_{i,j,l}` may not exceed `q_{i,l}`.
- **C3j_3:** `\varrho'_{i,j,l}` may not exceed `\varrho_{i,j,l}`.
- **C3j_4:** `\varrho'_{i,j,l}` must be at least the total of `\varrho_{i,j,l}` and `q_{i,l}` after subtracting one.

### C.3k — selected origin-capacity dual

Every row applies to each arc in `\mathcal A` and level `l` in `L`. Together they make `\Phi_{i,j,l}` represent the product of `\varrho'_{i,j,l}` and `\psi_{i,j}`.

- **C3k_1:** `\Phi_{i,j,l}` must be at least `\varrho'_{i,j,l}` multiplied by `\underline\psi_{i,j}`.
- **C3k_2:** `\Phi_{i,j,l}` must be at least `\psi_{i,j}`.
- **C3k_3:** `\Phi_{i,j,l}` must be nonpositive.
- **C3k_4:** `\Phi_{i,j,l}` may not exceed `\psi_{i,j}` plus `\underline\psi_{i,j}` multiplied by the amount obtained by subtracting one from `\varrho'_{i,j,l}`.

### C.3l — destination occurrence and capacity dual

Every row applies to each arc in `\mathcal A` and level `l` in `L`. Together they make `\varpi_{i,j,l}` represent the product of destination occurrence `q_{j,l}` and `\varphi_{i,j}`.

- **C3l_1:** `\varpi_{i,j,l}` must be at least `q_{j,l}` multiplied by `\underline\varphi_{i,j}`.
- **C3l_2:** `\varpi_{i,j,l}` must be at least `\varphi_{i,j}`.
- **C3l_3:** `\varpi_{i,j,l}` must be nonpositive.
- **C3l_4:** `\varpi_{i,j,l}` may not exceed `\varphi_{i,j}` plus `\underline\varphi_{i,j}` multiplied by the amount obtained by subtracting one from `q_{j,l}`.

### C.3m — joint capacity and destination-occurrence selector

Every row applies to each arc in `\mathcal A` and level `l` in `L`. Together they make the continuous `b_{i,j,l}` represent the joint activation of `\varrho_{i,j,l}` and destination occurrence `q_{j,l}`.

- **C3m_1:** `b_{i,j,l}` must be nonnegative.
- **C3m_2:** `b_{i,j,l}` may not exceed `q_{j,l}`.
- **C3m_3:** `b_{i,j,l}` may not exceed `\varrho_{i,j,l}`.
- **C3m_4:** `b_{i,j,l}` must be at least the total of `\varrho_{i,j,l}` and `q_{j,l}` after subtracting one.

### C.3n — selected destination-capacity dual

Every row applies to each arc in `\mathcal A` and level `l` in `L`. Together they make `\Lambda_{i,j,l}` represent the product of `b_{i,j,l}` and `\varphi_{i,j}`.

- **C3n_1:** `\Lambda_{i,j,l}` must be at least `b_{i,j,l}` multiplied by `\underline\varphi_{i,j}`.
- **C3n_2:** `\Lambda_{i,j,l}` must be at least `\varphi_{i,j}`.
- **C3n_3:** `\Lambda_{i,j,l}` must be nonpositive.
- **C3n_4:** `\Lambda_{i,j,l}` may not exceed `\varphi_{i,j}` plus `\underline\varphi_{i,j}` multiplied by the amount obtained by subtracting one from `b_{i,j,l}`.

## Defining recourse problem

The value `Q` describes response after fixing the first-stage decisions and a realization `\xi`. Its local variables are nonnegative continuous procurement `y_{t,i}`, unused inventory `e_{t,i}`, and unmet demand `u_{t,i}`, for each item in `\mathcal T` and site in `I`, and shipments `x^t_{i,j}` for every item and arc. The broader variable definitions allow node indexing in `\mathcal N`; the displayed recourse rows use `I`. These primal variables and constraints define the origin of the inner dual model and are not appended as another block to formulation (9).

### Recourse objective (2a)

Minimize total response cost. For each site in `I` and item in `\mathcal T`, include `c_t^p` multiplied by `y_{t,i}`, `c_t^u` multiplied by `u_{t,i}`, and `c_t^h` multiplied by `e_{t,i}`. For each item and arc in `\mathcal A`, also include `c^t_{i,j}` multiplied by `x^t_{i,j}`. The minimum is `Q`.

### Flow and inventory balance (2b)

For every item `t` in `\mathcal T` and site `i` in `I`, total incoming shipments `x^t_{j,i}` over incoming arcs, subtract outgoing shipments `x^t_{i,j}` over outgoing arcs, add `y_{t,i}`, subtract `e_{t,i}`, and add `u_{t,i}`. This result must equal the following required balance: for every level `l` in `L`, subtract `\rho_{i,l}` multiplied by `z_{t,i}` from `d_{t,i,l}`, weight that difference by `q_{i,l}`, and total over levels; then subtract `z_{t,i}` multiplied by the amount remaining after subtracting the total occurrence indicators at that site from one. This accounts for demand and available prepositioned inventory. If all the site's occurrence indicators are zero, all its prepositioned inventory remains usable.

### Procurement availability (2c)

For every item `t` in `\mathcal T` and site `i` in `I`, `y_{t,i}` may not exceed the total, over all levels `l` in `L`, of `q_{i,l}` multiplied by `M_{t,i,l}`. This limits post-disaster procurement to the realized availability.

### Origin-based road capacity (2d)

For every arc in `\mathcal A`, total `v_t` multiplied by `x^t_{i,j}` over all items `t` in `\mathcal T`. This capacity use may not exceed the total of `q_{i,l}` multiplied by `V_{i,j,l}` over levels `l` in `L`, plus `\hat V_{i,j}` multiplied by the amount remaining after subtracting the total of those origin occurrence indicators from one.

### Destination-based road capacity (2e)

For every arc in `\mathcal A`, the same total item capacity use must also respect the destination-based limit. Form that limit by totaling `q_{j,l'}` multiplied by `V_{i,j,l'}` over levels `l'` in `L`, then adding `\hat V_{i,j}` multiplied by the amount remaining after subtracting the total of those destination occurrence indicators from one. Both endpoint constraints apply simultaneously; neither replaces the other.

### Recourse nonnegativity (2f)

For every item in `\mathcal T` and site in `I`, `y_{t,i}`, `e_{t,i}`, and `u_{t,i}` are nonnegative. For every item and arc in `\mathcal A`, `x^t_{i,j}` is nonnegative. All are continuous. Their explicit component definitions determine these domains despite the malformed combined printed quantifier.

## Adopted notation and formulation boundaries

The inventory notation is `z_{t,i}` throughout; the malformed printed inventory subscript does not introduce another variable family. The selected component bindings also retain the level index of procurement limits and use the explicit arc and site domains of the dual variables.

All four C.3i rows use `\eta_{i,j,l}`, as specified by the arc-product definition. The conflicting printed `\eta_{t,i,l}` in the last two rows is not treated as a separate item-indexed variable. This is the adopted arc-product interpretation, not a claim of equivalence to a literal model containing both conflicting families. The commas after `\beta_{t,i}` in C.3c and C.3e are treated as punctuation under their stated product definitions. The separate affected-capacity, nominal-capacity, and occurrence contributions in `H` use the specified contextual grouping despite the unmatched printed bracket.

The complete inner maximum is retained. Intermediate formulations, sampled alternatives, and algorithmic master problems are not additional simultaneous model blocks. Any decomposition must enforce the full epigraph, rather than a predetermined or truncated collection of inner outcomes.

## Scope of the supplied results

For a proposed opening and inventory plan, validation checks variable domains, original storage limits and the complete worst-case epigraph, then recomputes the outer cost from the original coefficients. Each of the ten reference costs lies within one millionth of its rounding-corrected global lower bound. Optimality is reported at that absolute tolerance.
