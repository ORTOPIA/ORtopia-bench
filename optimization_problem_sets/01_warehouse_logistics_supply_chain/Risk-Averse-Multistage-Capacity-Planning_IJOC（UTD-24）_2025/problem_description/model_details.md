# Risk-averse multistage capacity planning under uncertain demand

The required solution is a multistage policy. Report acquisitions and service allocations for each observed demand history, one cost threshold shared by the children of each nonterminal node, and an excess cost for each nonroot node. Use these decisions and the unconditional node probabilities to report the risk-adjusted total cost. Expansion may differ between histories observed in the same period.

## Scenario and decision timing

A service provider expands capacity at facilities and allocates service to customer sites over a finite horizon. In each period, the provider first observes demand at every site, then decides how many resource units to acquire at each facility and how much of each site's demand each facility will serve. New units can serve demand immediately and remain available in subsequent periods. The provider pays maintenance on all units held and service costs on the quantities allocated.

The first demand is deterministic. Later demands have a known, finite, discrete joint distribution that permits dependence across periods and sites. The provider chooses a policy that can respond to the entire demand history observed so far. The multistage extensive form (8) evaluates this policy using both expected period costs and the risk of high period costs.

## Sets and indices

- `[k]` denotes the integers from one through `k`. The positive integers `T`, `M` and `N` count periods, facilities and customer sites, respectively. Period indices `t` and `\tau` range over `[T]`, facility index `i` over `[M]`, and site index `j` over `[N]`. Allocation columns are ordered first by facility, then by site, both in increasing order. All allocation vectors, service-cost vectors and matrix columns use this order.
- `\mathcal T` is the finite tree of demand histories. Its nodes are numbered from one through `K`, the total node count. `\mathcal T_t` contains exactly the nodes in period `t`. Node one is the sole root. Every other node `n` has a unique parent `a(n)`, and following parents leads to the root. Assign the root period one and each child the period immediately after its parent's. The resulting period of node `n` is `t_n`.
- `\mathcal C(n)` contains all nodes whose parent is `n`. Branch counts may vary by history. `\mathcal L` consists of exactly the nodes in the final period, which are precisely the nodes with no children. `\mathcal P(n)` is the ordered path from the root through `n`, including both endpoints. The root path contains just the root. Each other path appends its node to its parent's path. A path to a leaf is a complete scenario.
- `\Xi` is the set of complete histories, `\mathcal F` is the full event collection, and `P` is the joint probability law. Grouping complete histories by their common demand prefix through period `t` generates the information `\mathcal F_t`. Information accumulates over time. At the root only the empty event and the whole outcome space are distinguishable, and in the final period the information is `\mathcal F`. Each component of period demand is observable in its period. `\mathcal Z_t` consists of real costs measurable with this period's information, with one value per observed history. `\mathcal Z` is the space of period-ordered tuples of such costs.

## Parameters and derived quantities

**Demand and probability.** `\bm d_t` is the period demand vector, with finite nonnegative site components `d_{tj}`. `\bm d_n` is its realization at node `n`. Children of the same parent have distinct demand vectors. Equal current demands following different pasts can therefore belong to different nodes. The masses supplied by `P` at the leaves lie between zero and one inclusive and sum to one. The unconditional history probability `p_n` is the supplied mass at a leaf. Working backward, set each nonleaf's mass to the sum of its children's masses. Thus `p_n` counts all complete histories extending the node, the root has mass one, and the masses in each period sum to one. At a positive-mass parent `n`, divide each child's mass `p_m` by `p_n` to obtain its conditional probability. A zero-mass parent has only zero-mass children. The extensive form uses unconditional masses there and retains every supplied node and its constraints.

**Facility and service data.** `\bm f_t` gives the maintenance rate `f_{ti}` per unit held at facility `i` in period `t`, including a unit acquired that period. `h_{ti}` is the quantity of demand one such unit can serve in that period and is a finite, strictly positive real number. `\bm c_t` gives the service rate `c_{tij}` per unit of site `j`'s demand served at facility `i`. Maintenance and service rates are finite real coefficients common to all histories of their period. Their signs are unrestricted.

**Physical matrices.** In each period, `\bm A_t` has one row per site, and `\bm B_t` has one row per facility. Both have one column per facility–site pair. In `\bm A_t`, each column has a one in the row for its site and zeros elsewhere, so each row totals service to that site. In `\bm B_t`, each column has the reciprocal of `h_{ti}` in the row for its facility and zeros elsewhere, so each row converts that facility's total service into required resource units.

**Risk parameters.** Each period from the second through the last has a fixed conditional CVaR weight `\lambda_t` between zero and one inclusive and a fixed confidence level `\alpha_t` strictly between zero and one. The confidence restriction also applies when the weight is zero. The first period requires neither input.

## Decision Variables

- `\bm x_n` contains one nonnegative integer acquisition count per facility at every node `n` of `\mathcal T`. It realizes the period decision `\bm x_t`, whose component `x_{ti}` counts newly acquired units at facility `i`.
- `\bm y_n` is a column vector with one nonnegative continuous service quantity per facility–site pair at every node of `\mathcal T`. It realizes `\bm y_t`, whose component `y_{tij}` specifies how much of site `j`'s demand facility `i` serves in the current period. Both `\bm x_n` and `\bm y_n` use the demand history through `n`, including `\bm d_n`. All scenarios with that prefix share these decisions. Decisions at distinct histories in the same period may differ.
- `\eta_n` is a free real threshold at each nonleaf. For a period `t` after the first, the provider chooses its threshold `\eta_t` using the prior demand history `\bm d_{[t-1]}`, before seeing period `t` demand. Every child of the same parent uses that parent's single threshold.
- `u_n` is a nonnegative continuous excess variable at each nonroot node. It realizes `u_t` after the current demand is observed. Each child has its own excess. The acquisition, allocation and excess variables have no explicit upper bounds. In a one-period horizon the root is also a leaf, so both threshold and excess index ranges are empty.

## Objective (8a)

The provider minimizes the risk-adjusted cost of the policy, with optimal value denoted by `z_R^{MS}`. To compute the full period cost `g_t` on a history, take the acquisitions `\bm x_{1:t}` through the current period. For each facility, total its acquisitions and charge its current maintenance rate on every unit in that total. Add the service charge for each current allocation at its facility–site rate. On the tree, the cumulative holdings at the root are `\bm x_1`. At each other node they are the parent's cumulative holdings plus `\bm x_n`, facility by facility. In particular, whenever a penultimate period exists, `g_{T-1}` uses that period's holdings, rates and allocation `\bm y_{T-1}`.

The objective adds the following contributions, weighting **each contribution by the unconditional probability `p_n` of the node where it appears**.

- At every node of `\mathcal T`, charge `\tilde{\bm f}_n` on cumulative holdings by facility and `\tilde{\bm c}_n` on `\bm y_n` by facility–site pair. At the root, copy the period maintenance and service vectors in full. At every nonroot, scale each entry of the corresponding period vector by one minus the current period's `\lambda_t`.
- At each nonleaf, weight `\eta_n` by `\tilde\lambda_n`, which is the **next** period's risk weight. The threshold coefficient is zero at leaves, where there is no threshold decision.
- At each nonroot, weight `u_n` by `\tilde\alpha_n`. Construct this coefficient by dividing the **current** period's risk weight by one minus its confidence level. The excess coefficient is zero at the root, where there is no excess decision.

The multiperiod risk function `\mathbb F` adds the full root cost. For every later period, first apply the one-step risk measure `\rho_t^{\bm d_{[t-1]}}` to that period's cost separately at each positive-mass prior history. It weights the conditional mean by one minus `\lambda_t` and the conditional CVaR by `\lambda_t`, using the conditional child probabilities for both. Then average those history-specific risk values using the unconditional masses of the prior histories and add the result for that period. A weight of one selects conditional CVaR for the period. If every risk weight is zero, the objective minimizes expected total cost with the same decision domains and constraints.

For a fixed policy at a positive-mass prior history, conditional CVaR is the infimum over real thresholds of the threshold plus the conditional mean of the positive excess divided by one minus `\alpha_t`. Positive excess is the amount by which a child's full cost exceeds the threshold, or zero when the cost is at or below it. For the finite child distribution, one minimizing threshold is the conditional quantile `q`, the smallest cost level at which cumulative conditional probability reaches or exceeds `\alpha_t`. To evaluate CVaR at `q`, include the probability-weighted costs strictly above `q`, then include enough probability mass at `q`, valued at `q`, to bring the total included mass to one minus `\alpha_t`. Divide by that total mass. This also gives `q` when no cost strictly exceeds it. The optimization leaves the parent threshold free.

## Constraints

### (8b) Demand balance

For every node `n` in `\mathcal T` and site `j` in `[N]`, the site row of `\bm A_{t_n}` totals the entries of `\bm y_n` serving that site across all facilities in `[M]`. The total must equal the site's component of `\bm d_n`. This meets each site's realized demand exactly, including a demand of zero.

### (8c) Cumulative facility capacity

For every node `n` in `\mathcal T` and facility `i` in `[M]`, the facility row of `\bm B_{t_n}` totals the facility's allocations in `\bm y_n` across all sites in `[N]` and divides by its current unit capacity `h_{t_n i}`. These required resource units must be no greater than the total acquisitions of facility `i` in `\bm x_m` over all nodes `m` on `\mathcal P(n)`. Including `n` makes current acquisitions available for current service. At the root, only root acquisitions provide capacity.

### (8d) Excess over the prior threshold

At every nonroot node `n`, `u_n` together with its parent's threshold `\eta_{a(n)}` must total at least the child's full period cost. Compute that cost by applying `\bm f_{t_n}` to the facility holdings accumulated from `\bm x_m` over `\mathcal P(n)` and `\bm c_{t_n}` to the current allocations `\bm y_n`, then adding the two charges. Both use the full period rates. Together with nonnegativity, this requires `u_n` to cover at least the positive excess. It may exceed that amount without an objective charge when its probability-weighted coefficient is zero. The row also applies at zero-mass nonroot nodes.
