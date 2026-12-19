# The Stochastic Inventory Routing Problem with Direct Deliveries

**English** · [简体中文](README.md#chinese)

**P0492** · Warehousing, Logistics and Supply Chains

Customer Inventory Replenishment and Direct-Delivery Trip Planning Problem

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The supplier chooses the number and size of deliveries. Each trip serves one customer and returns to the depot, subject to truck capacity, customer storage and daily working time.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/4](assets/mathematical_model/page-01.svg)

![Mathematical model 2/4](assets/mathematical_model/page-02.svg)

![Mathematical model 3/4](assets/mathematical_model/page-03.svg)

![Mathematical model 4/4](assets/mathematical_model/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

## 1. Scenario and selected model

A supplier manages inventories of one product at multiple customers and replenishes them using a homogeneous fleet. The supplier observes customer inventories and decides which direct-delivery trips to operate and how much product to deliver. Each route visits one customer and returns to the supplier. A vehicle may operate several routes during a day. Unmet demand is lost rather than backlogged.

The selected method is Algorithm 1 with the reduced conditional-probability estimator, complete infinite-horizon customer optimization, the knapsack continuation-value construction, and feasible-system policy selection. Its purpose is to balance delivery rewards, transportation costs, inventory holding costs, and shortage penalties through an approximate dynamic policy. The nonparametric approximation is the selected model itself; it is not claimed to be an exact solution of the original joint-system dynamic program.

The executable specification uses a deliberately restricted input family. Every customer’s demand is at least that customer’s storage capacity. Initial inventories are either zero or full capacity, independently as state possibilities, and the complete Cartesian product of those possibilities is retained. Because post-delivery stock cannot exceed capacity, every feasible delivery and every demand realization leave zero inventory the following day. This proves closure of the discrete state domain without discretizing delivery quantities, omitting demand outcomes, or truncating the discounted horizon.

For this application, customer delivery windows span the entire day, there are no additional itinerary restrictions, route durations are fixed and positive, and each vehicle’s work allowance is shorter than a day. These are application and input-generation choices, not universal restrictions on the general inventory-routing problem. Inputs outside this family require a separately justified representation and must not be silently converted to this family.

## 2. Sets, indices, and states

- Customers are indexed by `n`, from one through `N`. Vehicles are indexed by `m`, from one through `M`.
- `\mathbb Z_{\geq0}` denotes the nonnegative integers. Daily time `t`, policy-update iteration `i`, and simulation-observation index `\tau` use nonnegative integer indices. The customer optimization horizon includes all days indefinitely.
- `\mathcal X` is the complete supplied discrete system inventory domain. For each customer, the coordinate is either zero or `C_n`. All combinations are included and ordered lexicographically, with zero first. This is an initial-state and transition-state domain, not a delivery grid.
- `x`, `y`, `s`, and `z` denote system inventory states when used in system expressions. Their customer coordinates are `x_n`, `y_n`, `s_n`, and `z_n`. In local optimization notation, `x` and `y` instead denote one customer’s inventory coordinate; their interpretation is determined by that local context.
- `X_t` is the system inventory state on day `t`; `X_{nt}` is customer `n`’s inventory. `X_0` is the supplied simulation starting state and must be a row of `\mathcal X`.
- `\mathcal K_n` contains every integer from zero through `B_n`. It includes every available-trip count needed by the knapsack, every feasible actual system visit count, and every count supported by the estimator. It is an exact restriction to states needed by this construction, not a universal upper bound on the abstract customer MDP.
- `k_n` denotes available trips in a customer state or knapsack allocation. `l_n` denotes a next-period available-trip count. The shortened indices `k` and `l` range over the corresponding `\mathcal K_n`. `K_{nt}` is the customer process’s available-trip state.
- `\mathcal A(x)` is the complete feasible system-itinerary set at system state `x`. `\mathcal A(x_n,k_n)` is the complete local action set at a customer inventory and available-trip state. Neither set is replaced by the knapsack resource restriction.
- `\Pi` is the set of feasible stationary deterministic system policies on all of `\mathcal X`. A policy `\pi` selects a feasible itinerary using the current state only; `\pi_n(x)` is its customer-specific component.
- `a` and `A_t` denote a system itinerary and the day’s system action. `a_n` and `A_{nt}` denote customer-specific itineraries and customer-process actions. `d_n(a)` and `d_n(a_n)` name total customer delivery. `k_n(a_n)` counts actual visits, unlike the available-trip count `k_n`.
- `U_{nt}` is customer demand on day `t`; `U_n` and `u_n` denote a generic demand coordinate and its possible value. The shortened `u` indexes a customer’s marginal demand support. `S_{nt}` is lost demand.

## 3. Parameters and fixed input functions

### Physical and stochastic inputs

- `N` and `M` are positive integer customer and vehicle counts for this input family.
- `C_V` is finite positive vehicle capacity per trip. `C_n` is customer `n`’s finite positive storage capacity. Neither is required to be integral in the general admitted family.
- `t_n` is the fixed supplier–customer–supplier route duration, including all work assigned to that route. It is positive and no greater than `T`.
- `T` is the positive daily work allowance per vehicle and is strictly shorter than one day. A route reaches its customer halfway through its duration. Every customer window extends from the beginning to the end of the day.
- `\alpha` is the common discount factor. It is nonnegative and strictly less than one.
- `c_n` is the finite transportation cost per actual customer visit. The mathematical input contract does not impose a universal sign restriction. It is not charged per trip merely made available.
- `F` is the finite joint daily demand distribution. It has at least two distinct support vectors, strictly positive masses totaling one, and every coordinate of every support vector is at least the corresponding `C_n`. Demand vectors on different days are independent; customer demands on the same day need not be independent.
- `F_n` is the exact customer marginal derived from `F`. `f_n(u_n)` is its probability mass at the indicated demand value and is zero outside its support. Marginals are obtained by aggregating joint masses with the same customer coordinate, never by independently generating marginal data.
- `B_n` is the greatest integer no larger than total fleet work allowance divided by `t_n`. The total fleet allowance is obtained by multiplying `M` and `T`. This bound follows from positive durations and the knapsack resource restriction. It is not a fleet-size cap on visits.

### Reward functions

`r_n` is the delivery-reward function, `h_n` is the holding-cost function, and `p_n(s_n)` is the shortage-penalty function. They are fixed inputs, not optimized functions. The admitted representation is continuous piecewise affine: each function has a finite nonempty list of strictly increasing knots starting at zero, finite values at those knots, and a finite terminal slope. Between knots, use linear interpolation; beyond the final knot, continue along the specified affine ray. No convexity, monotonicity, or sign restriction is imposed.

The symbol `p_n(k_n\mid y_n)` instead names a conditional visit probability. It is distinct from `p_n(s_n)` despite the shared letter.

### Estimation and algorithm inputs

- `N_{n0}(k\mid y)` is the initial-estimate weight for each inventory and visit-count pair. For each customer and inventory row, all counts share one finite positive weight. This is an initialization choice that preserves normalization under the selected update.
- `\hat p_{n0}(k\mid y)` supplies strictly positive initial probabilities for all counts in `\mathcal K_n`, totaling one within every inventory row. Probability outside this count support is zero.
- `N_{n\tau}(y)` counts occurrences of inventory `y` before simulation observation `\tau`. `\hat p_{n\tau}(k\mid y)` is the corresponding evolving conditional-probability estimate.
- `\hat\pi_0` is a supplied feasible initial policy covering every system state. Subsequent policies `\hat\pi_i` are optimization outputs, not fixed input actions.
- Algorithm controls specify a positive number of policy updates, a positive simulation length for each update, a seed, reset conventions, and a positive validation tolerance no larger than one ten-millionth. These finite controls do not shorten the customer optimization horizon.

## 4. Decision variables and derived outputs

### System itinerary decisions

For every system state `x`, customer `n`, vehicle `m`, and policy-update solve:

- `j_{xnm}` is a nonnegative integer actual visit count. Its derived upper bound is the greatest integer no larger than `T` divided by `t_n`.
- `d_{xnm}` is a nonnegative continuous aggregate delivery assigned to those visits. It cannot exceed the customer’s unused storage at `x`.
- `d_{xn}` is a nonnegative continuous total customer delivery, linked to all vehicle deliveries and limited by unused storage.

These variables define the optimized policy action at every state. Repeated trips by the same vehicle are allowed.

### Customer optimization decisions

For each customer `n`, local inventory `x` at zero or `C_n`, and available-trip count `k` in `\mathcal K_n`:

- `j_{nxk}` is an integer actual visit count from zero through `k`.
- `d_{nxk}` is a nonnegative continuous delivery limited by available vehicle carrying capacity and unused customer storage.
- `v_n(x,k)` is a free continuous Bellman value variable, with no imposed finite sign or magnitude bound.

`R_n(x,k)` is the optimized one-stage local reward. `V_n^*(x_n,k_n)` is the resulting complete discounted customer value, calculated rather than independently supplied.

### Knapsack decisions

For every system state `x` and customer `n`, `k_{xn}` is a nonnegative integer available-trip allocation, bounded by the derived `B_n`. For every admissible count `k`, `b_{xnk}` is binary and selects that count’s customer-value entry. `\hat V(x)` is the optimal knapsack continuation value.

### Function-evaluation auxiliaries

`\rho`, `\eta`, `\zeta`, and `\sigma` are continuous auxiliary values for delivery reward, holding cost, shortage amount, and shortage penalty. Demand-indexed versions include `\zeta_u` and `\sigma_u`. Function-value bounds are the exact extrema over the applicable bounded argument interval; shortage amounts are nonnegative and no larger than maximum marginal demand.

## 5. Objective and sequence of optimizations

The final policy objective is evaluated separately for every `x` in `\mathcal X`. Choose an itinerary from `\mathcal A(x)` to maximize immediate system reward `g(x,a)` plus the discounted expectation of `\hat V` at the next inventory state under `Q[B\mid x,a]`. The expectation ranges over every next state in `\mathcal X`, and its discount is `\alpha`.

In the admitted family, the next inventory vector is always zero. Consequently the continuation contribution is `\hat V(0)` multiplied by `\alpha`, regardless of the current action. That contribution is still computed and included. Its action independence follows from the inputs; it is not permission to omit the customer optimization or knapsack stages.

The sequential objectives are also essential: maximize each `R_n(x,k)` over the complete local action domain; minimize the sum of all `v_n(x,k)` in the Bellman LP; maximize total selected customer value in each knapsack; and finally maximize the system lookahead at every state. Customer values cannot be chosen freely inside the final policy objective.

## 6. Constraint families

### System per-vehicle work

For every system state `x` and vehicle `m`, multiply each customer’s `j_{xnm}` by that customer’s `t_n`, add these work requirements over all customers, and require the total not to exceed `T`. This enforces each vehicle’s actual daily scheduling capacity, separately from the aggregate knapsack resource.

### System per-trip load representability

For every `x`, `n`, and `m`, require `d_{xnm}` to be nonnegative and no greater than `C_V` multiplied by `j_{xnm}`. This is necessary and sufficient to split the aggregate delivery across the selected direct trips without exceeding any trip’s capacity. Zero selected trips require zero delivery; zero-load trips are permitted.

### System total delivery and storage

For every `x` and `n`, require `d_{xn}` to equal the total of `d_{xnm}` over all vehicles. Require that total to be nonnegative and no greater than customer capacity `C_n` after subtracting current inventory `x_n`. This uses the convention that no product is consumed between inventory measurement and delivery.

### System integer visit domain

For every `x`, `n`, and `m`, require `j_{xnm}` to be a nonnegative integer. There is no one-trip-per-vehicle rule and no universal restriction limiting a customer’s visits to `M`.

### Complete local action domain

For every customer `n`, local inventory `x`, and count `k` in `\mathcal K_n`, require `j_{nxk}` to be an integer from zero through `k`. Require `d_{nxk}` to be nonnegative, no greater than `C_V` multiplied by `j_{nxk}`, and small enough that adding it to `x` does not exceed `C_n`. This represents every local trip and load split relevant to reward and transition. Do not impose system vehicle scheduling or work restrictions on this local action set.

### System reward

For every feasible system state-action pair, define `g(x,a)` by adding customer contributions over all customers. Each contribution is delivery reward `r_n` evaluated at `d_{xn}`, less `c_n` charged for every actual visit across all vehicles, less `h_n` evaluated at current inventory `x_n` plus `d_{xn}`, less expected shortage penalty.

For the shortage expectation, examine every value `u` in the marginal demand support. Shortage is the larger of zero and demand after subtracting current inventory and delivery. Evaluate `p_n` at that shortage, weight it by `f_n(u)`, and add over the entire support. Holding cost therefore uses post-delivery stock in the system reward.

### Local reward maximization

For every `n`, local inventory `x`, and available count `k`, obtain `R_n(x,k)` by maximizing the customer one-stage reward over `j_{nxk}` and `d_{nxk}` in the complete local action domain. The reward is `r_n` at the delivery, less `c_n` for each actual local visit, less `h_n` at current inventory `x`, less the full marginal expectation of `p_n` at lost demand.

This customer reward is `g_n(x_n,a_n)` in the customer MDP. Its holding-cost argument is current inventory, not post-delivery inventory. Local reward maximization is an exact computational step because the estimated next-state law is action independent for the admitted inputs; it does not replace the discounted customer problem.

### Customer discounted optimum

For every required customer state, `V_n^*(x_n,k_n)` is the supremum of expected total discounted `g_n(X_{nt},A_{nt})` over all future days, conditional on that initial inventory and available-trip count. Each day’s discount is obtained by raising `\alpha` to that day’s time index.

On every day, `A_{nt}` must belong to `\mathcal A(X_{nt},K_{nt})` and must use only available customer history. The next inventory and next available-trip count follow the updated estimated customer transition law. The objective includes the entire infinite horizon and all feasible nonanticipatory customer action sequences.

### Customer Bellman LP

For each `n`, local inventory `x`, and `k` in `\mathcal K_n`, require `v_n(x,k)` to be at least `R_n(x,k)` plus the discounted expected next value. The next-value expectation ranges over every `l` from zero through `B_n`, weights `v_n(0,l)` by the fixed updated conditional visit probability `\hat p_n(l\mid0)`, and applies discount `\alpha`.

Minimize the sum of all `v_n(x,k)` across all required customer states, using positive unit weights. The componentwise minimal solution is the discounted optimum. Coefficients remain fixed during this LP. As an independent check, the value at a state is its `R_n(x,k)` plus a continuation term obtained by averaging `R_n(0,l)` under the updated zero-inventory visit probabilities, multiplying by `\alpha`, and dividing by one minus `\alpha`.

### Selected reduced estimator update

For every customer `n`, inventory row `y`, count `k`, and observation `\tau`, inspect current inventory `X_{n\tau}` and the actual visit count selected by the fixed simulation policy.

If current inventory is `y`, combine initial weight `N_{n0}(k\mid y)` with the previous observation count `N_{n\tau}(y)`. Multiply that combined weight by the old estimate `\hat p_{n\tau}(k\mid y)`. Add one to the resulting numerator only when the policy’s actual visits equal `k`; otherwise add zero. Divide by the combined weight increased by one to obtain the new estimate. If current inventory is not `y`, leave that estimate unchanged. Increment the observed inventory count only after processing the observation.

Shared initial weights within each inventory row and initially normalized probabilities preserve nonnegative normalized rows exactly. Row checks are validation tests, not instructions to renormalize or repair the estimator.

### Selected reduced transition

For every feasible local current state and delivery, and every next inventory `y` and count `l`, construct `\hat q_n(y,l\mid x,d)` from the reduced estimator.

For positive `y`, evaluate `f_n` at current inventory plus delivery minus next inventory, and multiply that mass by `\hat p_n(l\mid y)`. For zero next inventory, add all marginal masses whose demand is at least current inventory plus delivery, including equality, and multiply that inclusive tail probability by `\hat p_n(l\mid0)`.

In this input family, every positive-inventory transition has zero mass and the inclusive tail has total mass one. Thus the next-count distribution is exactly the updated zero-inventory conditional visit row for every feasible local action. This conclusion does not require integer deliveries, tail truncation, renormalization, or equality with the stationary conditional ratio defining the target `q_n`.

### Knapsack selector constraints

For every system state `x` and customer `n`, require exactly one `b_{xnk}` to be selected among counts from zero through `B_n`. Each selector is binary. Require `k_{xn}` to equal the count attached to the selected entry, equivalently the total of all count indices weighted by their selectors. This exactly represents every relevant integer available-trip allocation.

### Knapsack resource and value

For every system state `x`, multiply each allocation `k_{xn}` by its route duration `t_n`, add over customers, and require the total not to exceed the fleet allowance obtained from `M` and `T`.

Define `\hat V(x)` by maximizing the sum of selected customer values. For each customer and count, `b_{xnk}` selects `V_n^*(x_n,k)` from the previously optimized table. The derived bound `B_n` omits no resource-feasible allocation. This knapsack constructs a value; it does not establish physical itinerary feasibility and its allocations need not constitute a feasible system policy.

### Policy selection

At each update iteration `i` and every state `x`, choose `\hat\pi_{i+1}(x)` from the maximizers of the system lookahead over the full set `\mathcal A(x)`. The lookahead combines `g(x,a)` and `\alpha` times `\hat V(0)` for this family. Its decisions are the optimized `j_{xnm}`, `d_{xnm}`, and `d_{xn}`, not a fixed catalog of sampled actions.

Reconstruct a physical itinerary by ordering each vehicle’s routes by customer index, loading each successive trip with the smaller of remaining assigned delivery and `C_V`, and assigning zero load to any remaining selected trips. Execute routes sequentially from the start of the day. The work restriction makes them finish by `T`, and therefore within all delivery windows. Conversely, every feasible itinerary produces counts and aggregate loads satisfying the listed constraints.

### Inventory dynamics and lost demand

For every customer and day, available stock is `X_{nt}` plus delivery `d_n(A_t)`. The amount used is the smaller of available stock and `U_{nt}`. Next inventory `X_{n,t+1}` is the larger of zero and stock remaining after demand. Lost demand `S_{nt}` is the larger of zero and demand remaining after available stock is exhausted. No shortage carries forward.

Apply these rules to every joint support vector of `F` to obtain `Q[B\mid x,a]`, the probability that the next inventory lies in a measurable state subset `B`. Under the admitted inputs, all mass goes to the zero vector for every feasible action. Same-day demand dependence is retained even though the resulting inventory transition is deterministic.

### Nonanticipativity

At every simulation time, `A_t` is the current fixed policy `\pi` evaluated at `X_t`; the policy remains fixed throughout that simulation segment. It cannot use future demand. General feasible system decisions may use only the observed system history, while the selected stationary policies use only the current state.

For the customer discounted problem, `A_{nt}` may use only customer-process history available at its decision time. The Bellman construction optimizes the full admissible history-dependent class through discounted dynamic programming; it does not impose an extra parametric policy restriction.

### Function graph constraints

In every applicable reward evaluation, `\rho` must be the exact value of `r_n` at delivery. In system optimization, `\eta` must be the exact value of `h_n` at current inventory plus delivery. For each marginal support value `u`, `\zeta_u` is demand after subtracting current inventory and delivery, and `\sigma_u` is the exact value of `p_n` at that shortage argument. The input demand and storage restrictions already make `\zeta_u` nonnegative. In local optimization, holding cost `h_n(x)` is evaluated as a constant instead.

Use exact piecewise-linear graph constraints on each attained bounded argument interval, retaining both endpoints and every original interior knot. Affine functions use exact affine relations; singleton intervals use fixed values. Nonconvex functions must retain their actual graphs, not convex envelopes or approximations.

## 7. Conditional-probability targets and consistency qualifications

For a fixed policy `\pi`, `\nu^\pi(x)` denotes its stationary state probability. In this admitted family the stationary distribution is uniquely concentrated at the zero vector.

The target `q_n(y_n,k_n\mid x_n,d_n)` conditions on present customer inventory and delivered quantity. Its denominator adds stationary masses of all system states `s` with customer inventory `x_n` and policy delivery `d_n`. Its numerator uses the same states and stationary weights, and for each such state adds `Q[z\mid s,\pi(s)]` over next system states `z` whose customer inventory is `y_n` and whose next policy itinerary visits that customer `k_n` times. Divide numerator by denominator only when the denominator is positive. When it is zero, the defined target is zero; no substitute probability distribution is specified.

The target `p_n(k_n\mid y_n)` divides stationary mass of states with customer inventory `y_n` and policy visit count `k_n` by stationary mass of all states with that customer inventory. Its printed zero-denominator convention uses the separate notation `p_i(k_i\mid y_i)` and sets that quantity to zero. This exceptional notation is retained without imposing those zero target rows as updated transition rows.

The reduced estimates approximate these conditional targets but are not required to equal the stationary ratios. They replace `q_n` in the updated customer MDP. No direct five-dimensional empirical estimator is imposed simultaneously. Under a fixed simulation policy, estimates for inventory states observed infinitely often have almost-sure convergence; no numerical convergence threshold is inherent in the model.

`\mathcal U(x,a,B)` names the demand event used to define the system kernel. Its component-style notation and a vector-state subset `B` are not, by themselves, a consistent scalar membership test. Here the kernel is determined unambiguously by the specified vector of customer inventory dynamics and the exact joint demand pushforward; no additional scalar membership constraint is imposed.

There is also a reward-definition inconsistency that must remain explicit. The system reward uses holding cost at post-delivery inventory, whereas the customer reward uses holding cost at current inventory. Therefore the asserted identity between the system reward and the sum of customer rewards is not generally valid. Do not impose that identity or alter either holding-cost argument.

## 8. Algorithm execution, replay, and validation

1. Start with feasible `\hat\pi_0` and the initial iteration index.
2. At each iteration, reset the simulation inventory to `X_0`, reset observation counts to zero, and reset estimates to the supplied initial tables. Hold `\hat\pi_i` fixed during simulation.
3. At each observation, update the conditional estimates from the current inventory and the current policy’s actual visits. Then draw one complete joint demand vector and advance inventories using the lost-demand dynamics.
4. Form the reduced customer transitions. Solve every complete local reward problem, then the discounted Bellman LP for all required states.
5. Solve every system-state knapsack using the resulting customer values.
6. Optimize the feasible system lookahead at every state to define `\hat\pi_{i+1}`. Increment the iteration index and repeat for the prescribed number of updates.

For reproducible sampling, use the specified unsigned 32-bit linear congruential generator. Initialize its state with the supplied seed, which is nonnegative and smaller than the number of distinct unsigned 32-bit values. For each demand draw, multiply the previous state by 1664525, add 1013904223, and retain the remainder modulo the number of unsigned 32-bit values. Add one half to the new state and divide by that same modulus to obtain the inverse-CDF input. Select the first joint support row whose cumulative probability strictly exceeds that input. Preserve support order and continue one random stream across all iterations without resetting it.

Among exact policy-objective ties, the canonical replay rule lexicographically minimizes visit counts first and deliveries second, in customer-major and vehicle-minor order, without reducing the primary objective. Save each computed policy, estimator table, solver version, and numerical settings. Solver tolerances must not be confused with exact mathematical identities.

Validate complete state and count support, joint-to-marginal consistency, closure under every feasible delivery, estimator normalization, itinerary reconstruction, exact function evaluation, Bellman values, and integer knapsack optimality. Zero trips and zero deliveries provide feasible system and local actions at every state; zero allocations provide feasible knapsacks. Bounded input functions, finite support, bounded relevant visits, and discount strictly below one imply finite discounted values and provide constant feasible upper values for the Bellman LP. Such witnesses establish feasibility, not fidelity or optimality.

Optional reward caches store evaluations only at returned actions and must never replace optimization over continuous deliveries. Reject unsupported inputs rather than deleting states, visit counts, knots, demand outcomes, or algorithm stages. The construction does not assert that any solver execution or numerical validation has already been completed.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `solver`, `dimensions`, `inventory_states`, `controls`, `joint_demand`, `demand_marginals`, `system_transition`, `system_idle_witness_by_state`, `reward_profiles`, `pooled_vectors`, `schedulable_vectors`, `lex_min_count_matrix_by_schedulable_vector`, `system_absolute_discounted_bound`, `iterations`, `final_policy`, `rational_encoding`, `certificate_guide`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The verifier replays the nonparametric updates, enforces route and capacity constraints, and checks the discounted system reward on the generated direct-delivery family.

Runtime requirements include Python 3.10+ (standard library)

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

Install NumPy for the large instances. Two vehicles serve all 16 customers. The policy covers every prescribed opening inventory configuration. The registered joint demand resets stock to zero after a transition. All three estimation and improvement passes use the original simulation controls.

<!-- benchmark:paper-citation:start -->
## Paper reference

Anton J. Kleywegt, Vijay S. Nori, Martin W. P. Savelsbergh (2002). The Stochastic Inventory Routing Problem with Direct Deliveries. *Transportation Science*. [DOI](https://doi.org/10.1287/trsc.36.1.94.574) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
