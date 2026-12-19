<a name="english"></a>

# The Stochastic Inventory Routing Problem with Direct Deliveries

[English](#english) · [简体中文](#chinese)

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

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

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

---

<a name="chinese"></a>

# The Stochastic Inventory Routing Problem with Direct Deliveries

[English](#english) · [简体中文](#chinese)

**P0492** · 仓储、物流、供应链

客户库存补货与直接配送行程规划问题

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

供应商为每位客户决定补货趟数与数量。每趟只服务一位客户并回仓，车辆容量、客户库容和每日工时限制可行计划。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 5 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 5 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 5 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 5 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 5 页](assets/mathematical_model_zh/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景与模型范围

## 1. 场景与选定模型

供应商负责管理多个客户的一种产品库存，并使用同质车队进行补货。供应商能够观测客户库存，决定执行哪些直接配送行程以及各次配送的数量。每条线路仅服务一个客户，随后返回供应商。每辆车每天可以执行多条线路。无法满足的需求直接流失，不形成欠交。

选定方法为 Algorithm 1，完整包含简化条件概率估计、无限期折扣单客户优化、背包延续价值构造以及满足系统行程可行性的策略选择。该方法通过近似动态策略权衡配送收益、运输成本、库存持有成本和缺货惩罚。非参数近似本身就是所选模型，不能将其称为原始联合系统动态规划的精确解。

可执行规格采用明确限定的输入族：每个客户的需求始终不低于其库存容量；初始库存可以为零或满容量，并保留这些可能性的完整笛卡尔积。配送后库存不能超过容量，因此对所有可行配送决策及所有需求结果，次日库存均为零。这一性质证明离散状态域具有封闭性，而不需要离散化配送数量、删除需求结果或截断折扣优化时域。

本应用采用全天配送时间窗，不设置其他行程限制，线路时长固定且为正，每辆车的每日工作额度短于一天。这些属于应用及输入生成选择，并非一般库存路径问题的普遍限制。超出该输入族的数据需要另行证明其表示方式，不能被悄然转换成本输入族。

## 2. 集合、索引与状态

- 客户索引为 `n`，从一到 `N`；车辆索引为 `m`，从一到 `M`。
- `\mathbb Z_{\geq0}` 表示非负整数。日期 `t`、策略更新轮次 `i` 和仿真观测索引 `\tau` 均采用非负整数索引。单客户优化包含无限延伸的全部日期。
- `\mathcal X` 是完整给定的离散系统库存域。每个客户的坐标只能为零或 `C_n`，保留全部组合，并按字典序排列，零排在前面。这是初始状态及转移状态域，不是配送数量网格。
- `x`、`y`、`s` 和 `z` 在系统表达中表示系统库存状态，其客户坐标分别为 `x_n`、`y_n`、`s_n` 和 `z_n`。在局部优化记号中，`x` 和 `y` 则表示单个客户的库存坐标，由相应上下文区分。
- `X_t` 表示日期 `t` 的系统库存状态，`X_{nt}` 表示客户 `n` 的库存。`X_0` 为给定的仿真初始状态，必须是 `\mathcal X` 中的一行。
- `\mathcal K_n` 包含从零到 `B_n` 的所有整数，覆盖背包所需的全部可用行程数、系统可行实际访问次数以及估计器支持的全部次数。这只是本构造所需状态的精确范围，并非抽象单客户 MDP 的通用上界。
- `k_n` 表示客户状态或背包分配中的可用行程数，`l_n` 表示下一期可用行程数。简写索引 `k` 和 `l` 遍历相应的 `\mathcal K_n`。`K_{nt}` 表示客户过程的可用行程状态。
- `\mathcal A(x)` 表示系统状态 `x` 下完整的可行系统行程集合。`\mathcal A(x_n,k_n)` 表示给定客户库存和可用行程数时完整的局部行动集合。背包资源限制不能替代其中任何一个集合。
- `\Pi` 表示定义在完整 `\mathcal X` 上的可行平稳确定性系统策略集合。策略 `\pi` 仅根据当前状态选择可行行程，`\pi_n(x)` 为其对应客户的行程部分。
- `a` 和 `A_t` 分别表示系统行程和当天的系统行动。`a_n` 和 `A_{nt}` 分别表示客户行程和客户过程行动。`d_n(a)` 与 `d_n(a_n)` 表示客户总配送量。`k_n(a_n)` 统计实际访问次数，区别于可用行程数 `k_n`。
- `U_{nt}` 表示客户在日期 `t` 的需求；`U_n` 和 `u_n` 分别表示一般需求坐标及其可能取值。简写 `u` 遍历客户边际需求的支持集。`S_{nt}` 表示流失需求。

## 3. 参数与固定输入函数

### 物理参数及随机输入

- `N` 和 `M` 分别为客户数量与车辆数量，在本输入族中均为正整数。
- `C_V` 是每趟车的有限正容量。`C_n` 是客户 `n` 的有限正库存容量。一般可接受输入族不要求这些容量必须为整数。
- `t_n` 是供应商至客户再返回供应商的固定线路时长，包含分配给该线路的全部工作。其值为正且不超过 `T`。
- `T` 是每辆车每日的正工作额度，严格短于一天。车辆在线路时长的一半处到达客户。所有客户的配送时间窗均从当天开始延伸至当天结束。
- `\alpha` 是统一折扣因子，非负且严格小于一。
- `c_n` 是每次实际访问客户所产生的有限运输成本。数学输入约定没有对其施加通用的符号限制。仅仅分配一个可用行程不会产生该成本。
- `F` 是有限联合日需求分布，至少包含两个不同的支持向量，各概率严格为正且总和为一。每个支持向量的每个坐标都不低于相应的 `C_n`。不同日期的需求向量相互独立，同一天不同客户的需求不必独立。
- `F_n` 是由 `F` 精确导出的客户边际分布。`f_n(u_n)` 表示相应需求值的概率质量，在支持集外为零。边际分布必须通过汇总客户坐标相同的联合概率获得，不能独立生成。
- `B_n` 是不超过车队总工作额度除以 `t_n` 的最大整数。车队总工作额度由 `M` 与 `T` 相乘得到。该上界由正线路时长及背包资源限制推导而来，并不是以车辆数限制客户访问次数。

### 收益与成本函数

`r_n` 是配送收益函数，`h_n` 是库存持有成本函数，`p_n(s_n)` 是缺货惩罚函数。它们均为固定输入，不是待优化的函数。允许的表示为连续分段仿射函数：每个函数具有有限且非空的节点序列，节点从零开始并严格递增，各节点函数值有限，末段斜率有限。节点之间线性插值，最后一个节点之后沿给定仿射射线延伸。不要求函数具有凸性、单调性或特定符号。

`p_n(k_n\mid y_n)` 则表示条件访问概率。虽然使用相同字母，但它与缺货惩罚函数 `p_n(s_n)` 是不同对象。

### 估计与算法输入

- `N_{n0}(k\mid y)` 是各库存及访问次数组合的初始估计权重。对同一客户的同一库存行，所有访问次数采用同一个有限正权重。这是使所选更新保持归一性的初始化选择。
- `\hat p_{n0}(k\mid y)` 为 `\mathcal K_n` 中每个次数提供严格为正的初始概率，各库存行的概率总和为一。该次数支持范围以外的概率为零。
- `N_{n\tau}(y)` 统计仿真观测 `\tau` 之前库存 `y` 出现的次数。`\hat p_{n\tau}(k\mid y)` 是相应的动态条件概率估计。
- `\hat\pi_0` 是覆盖全部系统状态的给定可行初始策略。后续 `\hat\pi_i` 是优化输出，而不是固定输入行动。
- 算法控制参数包括正整数策略更新次数、每轮为正的仿真长度、随机种子、重置方式，以及不超过千万分之一的正验证容差。这些有限控制参数不缩短单客户优化时域。

## 4. 决策变量与派生输出

### 系统行程决策

在每轮策略更新中，对每个系统状态 `x`、客户 `n` 和车辆 `m`：

- `j_{xnm}` 是非负整数实际访问次数，其派生上界为不超过 `T` 除以 `t_n` 的最大整数。
- `d_{xnm}` 是分配给这些访问的非负连续总配送量，不得超过该状态下客户剩余的存储空间。
- `d_{xn}` 是非负连续客户总配送量，与各车辆配送量关联，并受剩余存储空间限制。

这些变量定义每个状态下优化得到的策略行动。同一车辆可以重复执行多次行程。

### 单客户优化决策

对每个客户 `n`、取零或 `C_n` 的局部库存 `x`，以及 `\mathcal K_n` 中的可用次数 `k`：

- `j_{nxk}` 为从零到 `k` 的整数实际访问次数。
- `d_{nxk}` 为非负连续配送量，受已选行程运力和剩余存储空间限制。
- `v_n(x,k)` 为自由连续 Bellman 价值变量，不另行施加有限的符号或数值上下界。

`R_n(x,k)` 是优化得到的局部单阶段收益。`V_n^*(x_n,k_n)` 是由此计算出的完整折扣单客户价值，不能作为独立输入随意指定。

### 背包决策

对每个系统状态 `x` 和客户 `n`，`k_{xn}` 为非负整数可用行程分配量，其上界为推导出的 `B_n`。对每个允许的次数 `k`，二元变量 `b_{xnk}` 选择相应次数的客户价值表项。`\hat V(x)` 为背包最优延续价值。

### 函数求值辅助变量

`\rho`、`\eta`、`\zeta` 和 `\sigma` 是连续辅助变量，依次表示配送收益、持有成本、缺货数量和缺货惩罚。带需求索引的形式包括 `\zeta_u` 和 `\sigma_u`。函数值上下界取相应有界自变量区间内的精确极值；缺货量非负且不超过边际需求的最大值。

## 5. 目标与优化顺序

最终策略目标针对 `\mathcal X` 中的每个 `x` 分别求解：从 `\mathcal A(x)` 中选择行程，使即时系统收益 `g(x,a)` 加上下一库存状态的折扣期望延续价值最大。延续价值由 `\hat V` 给出，转移概率由 `Q[B\mid x,a]` 给出，期望覆盖 `\mathcal X` 中的全部下一状态，折扣因子为 `\alpha`。

在允许输入族中，下一库存向量始终为零，因此延续项为 `\hat V(0)` 乘以 `\alpha`，不依赖当前行动。该项仍然必须计算并纳入目标。其行动无关性来自输入数据，不能据此省略单客户优化或背包阶段。

各阶段的目标同样不可缺少：在完整局部行动域上最大化每个 `R_n(x,k)`；在 Bellman 线性规划中最小化所有 `v_n(x,k)` 之和；在每个背包中最大化选中客户价值之和；最后在每个状态最大化系统前瞻目标。不能在最终策略目标中自由选择客户价值。

## 6. 约束族

### System per-vehicle work

对每个系统状态 `x` 和车辆 `m`，将各客户的 `j_{xnm}` 分别乘以对应的 `t_n`，再对全部客户累计，要求总工作时间不超过 `T`。该规则约束每辆车实际的日调度能力，独立于背包中的汇总资源约束。

### System per-trip load representability

对每个 `x`、`n` 和 `m`，要求 `d_{xnm}` 非负且不超过 `C_V` 乘以 `j_{xnm}`。这是将总配送量拆分到已选直接配送行程、同时不超过任何单趟车辆容量的充要条件。未选行程时配送量必须为零，允许已选行程为空载。

### System total delivery and storage

对每个 `x` 和 `n`，要求 `d_{xn}` 等于全部车辆的 `d_{xnm}` 之和。该总量必须非负，并且不能超过客户容量 `C_n` 扣除当前库存 `x_n` 后的剩余空间。这里采用库存测量与交货之间没有产品消耗的约定。

### System integer visit domain

对每个 `x`、`n` 和 `m`，要求 `j_{xnm}` 为非负整数。不设置每辆车只能执行一趟的规则，也不设置客户访问次数不得超过 `M` 的通用限制。

### Complete local action domain

对每个客户 `n`、局部库存 `x` 以及 `\mathcal K_n` 中的次数 `k`，要求 `j_{nxk}` 为从零到 `k` 的整数。要求 `d_{nxk}` 非负，不超过 `C_V` 乘以 `j_{nxk}`，且与 `x` 相加后不超过 `C_n`。该表示覆盖所有影响局部收益及转移的行程与装载拆分。不能将系统车辆调度或工作时间限制引入这个局部行动集合。

### System reward

对每个可行系统状态与行动组合，通过汇总全部客户贡献定义 `g(x,a)`。每个客户贡献包括：在 `d_{xn}` 处计算的配送收益 `r_n`，扣除全部车辆每次实际访问的 `c_n`，扣除在当前库存 `x_n` 加配送量 `d_{xn}` 处计算的 `h_n`，再扣除期望缺货惩罚。

计算缺货期望时，遍历边际需求支持集中的每个 `u`。缺货量取零与需求扣除当前库存及配送量后余额中的较大者。在该缺货量处计算 `p_n`，按 `f_n(u)` 加权，并累计全部支持值。因此，系统收益中的持有成本使用配送后库存。

### Local reward maximization

对每个 `n`、局部库存 `x` 和可用次数 `k`，在完整局部行动域内选择 `j_{nxk}` 和 `d_{nxk}`，最大化客户单阶段收益，得到 `R_n(x,k)`。收益包括配送量对应的 `r_n`，扣除每次实际局部访问的 `c_n`，扣除当前库存 `x` 对应的 `h_n`，再扣除对流失需求计算的完整边际期望惩罚。

该客户收益在客户 MDP 中记为 `g_n(x_n,a_n)`。其持有成本自变量是当前库存，而不是配送后库存。由于允许输入下的估计下一状态分布与行动无关，局部收益最大化是精确的计算步骤，但不能替代折扣单客户问题。

### Customer discounted optimum

对每个所需客户状态，`V_n^*(x_n,k_n)` 表示以该库存和可用行程数为初始条件，在所有未来日期上累计折扣收益 `g_n(X_{nt},A_{nt})` 的期望上确界。每一天的折扣由 `\alpha` 的相应日期指数次幂给出。

每天的 `A_{nt}` 都必须属于 `\mathcal A(X_{nt},K_{nt})`，且只能使用已知客户历史。下一库存与下一可用行程数服从更新后的估计客户转移分布。目标覆盖完整无限时域及全部可行、非预见性的客户行动序列。

### Customer Bellman LP

对每个 `n`、局部库存 `x` 和 `\mathcal K_n` 中的 `k`，要求 `v_n(x,k)` 不小于 `R_n(x,k)` 加上折扣下一期价值期望。该期望遍历从零到 `B_n` 的全部 `l`，用固定的最新条件访问概率 `\hat p_n(l\mid0)` 对 `v_n(0,l)` 加权，并应用折扣 `\alpha`。

对全部所需客户状态，以正的单位权重最小化所有 `v_n(x,k)` 之和。逐分量最小解即为折扣最优价值。在该线性规划求解期间，各系数保持固定。独立校验时，某状态的价值应为其 `R_n(x,k)` 加上如下延续项：先按更新后的零库存访问概率计算 `R_n(0,l)` 的平均值，再乘以 `\alpha`，最后除以一减去 `\alpha`。

### Selected reduced estimator update

对每个客户 `n`、库存行 `y`、次数 `k` 和观测 `\tau`，检查当前库存 `X_{n\tau}` 及固定仿真策略选择的实际访问次数。

如果当前库存为 `y`，先将初始权重 `N_{n0}(k\mid y)` 与此前观测次数 `N_{n\tau}(y)` 相加，再将该合并权重乘以旧估计 `\hat p_{n\tau}(k\mid y)`。只有在策略实际访问次数为 `k` 时，才向这一分子增加一；否则增加零。以合并权重再增加一后的数值为分母，得到新估计。如果当前库存不是 `y`，则保持该估计不变。处理完观测后，才增加被观测库存的计数。

同一库存行采用共同初始权重且初始概率已经归一化，可精确保持每行概率非负且总和为一。概率行检查仅用于验证，不能通过重新归一化来修改估计器。

### Selected reduced transition

对每个可行局部当前状态及配送量，以及每个下一库存 `y` 和次数 `l`，由简化估计器构造 `\hat q_n(y,l\mid x,d)`。

当 `y` 为正时，在当前库存加配送量再减下一库存的位置计算 `f_n`，并将该概率质量乘以 `\hat p_n(l\mid y)`。当下一库存为零时，累计所有需求不低于当前库存加配送量的边际概率质量，必须包含恰好相等的情形，再将该含端点的尾部概率乘以 `\hat p_n(l\mid0)`。

在本输入族中，所有正库存转移的概率质量均为零，含端点尾部概率为一。因此，每个可行局部行动对应的下一次数分布，都恰好是更新后的零库存条件访问概率行。这不要求配送量为整数，不截断尾部，不重新归一化，也不要求其等于定义目标 `q_n` 的平稳条件比率。

### Knapsack selector constraints

对每个系统状态 `x` 和客户 `n`，要求在从零到 `B_n` 的全部次数中，恰好选中一个 `b_{xnk}`，且所有选择变量均为二元变量。要求 `k_{xn}` 等于被选表项对应的次数，也就是按选择变量加权累计所有次数索引。该规则精确表示全部相关整数可用行程分配。

### Knapsack resource and value

对每个系统状态 `x`，将各客户分配量 `k_{xn}` 乘以相应线路时长 `t_n` 后累计，要求结果不超过由 `M` 和 `T` 得到的车队总工作额度。

通过最大化选中客户价值之和定义 `\hat V(x)`。对每个客户及次数，`b_{xnk}` 从已经优化得到的价值表中选择 `V_n^*(x_n,k)`。派生上界 `B_n` 不会遗漏任何满足资源约束的分配。该背包只用于构造价值，不能证明实际行程可行，其分配结果也不必构成可行系统策略。

### Policy selection

在每轮更新 `i` 和每个状态 `x`，从完整集合 `\mathcal A(x)` 上的系统前瞻目标最优解中选择 `\hat\pi_{i+1}(x)`。对于本输入族，前瞻目标由 `g(x,a)` 与 `\alpha` 乘以 `\hat V(0)` 组成。决策由优化得到的 `j_{xnm}`、`d_{xnm}` 和 `d_{xn}` 表示，而不是固定的抽样行动目录。

重建实际行程时，对每辆车按客户索引排列线路。对每次连续行程，装载剩余已分配配送量与 `C_V` 中较小的数量，剩余已选行程可为空载。从当天开始顺序执行这些线路。工作时间约束保证所有线路在 `T` 之前结束，从而满足全部配送时间窗。反过来，每个可行实际行程都可产生满足所列约束的次数和总装载量。

### Inventory dynamics and lost demand

对每个客户及日期，可用库存为 `X_{nt}` 加上配送量 `d_n(A_t)`。实际消耗量是可用库存与 `U_{nt}` 中的较小者。下一库存 `X_{n,t+1}` 是零与扣除需求后剩余库存中的较大者。流失需求 `S_{nt}` 是零与用尽可用库存后剩余需求中的较大者。缺货不结转。

对 `F` 的每个联合支持向量应用这些规则，得到 `Q[B\mid x,a]`，即下一库存落入可测状态子集 `B` 的概率。在允许输入下，每个可行行动的全部概率质量都转移到零向量。尽管库存转移结果确定，同一天客户需求之间的相关性仍被完整保留。

### Nonanticipativity

在每个仿真时点，`A_t` 是当前固定策略 `\pi` 在 `X_t` 处的取值；该策略在整个仿真片段内保持不变，不能使用未来需求。一般可行系统决策只能使用已经观测到的系统历史，所选平稳策略则只使用当前状态。

在单客户折扣问题中，`A_{nt}` 只能使用决策时已经获得的客户过程历史。Bellman 构造通过折扣动态规划优化完整的允许历史依赖策略类，没有额外限制为某种参数化策略族。

### Function graph constraints

在每个适用的收益求值中，`\rho` 必须是配送量对应的 `r_n` 精确值。在系统优化中，`\eta` 必须是当前库存加配送量对应的 `h_n` 精确值。对每个边际支持值 `u`，`\zeta_u` 表示需求扣除当前库存及配送量后的余额，`\sigma_u` 是在该缺货自变量处计算的 `p_n` 精确值。需求支持与存储约束已经保证 `\zeta_u` 非负。局部优化中的持有成本 `h_n(x)` 则作为常数计算。

在每个实际可达的有界自变量区间上，使用精确分段线性图约束，保留区间两端点及所有原始内部节点。仿射函数使用精确仿射关系，单点区间使用固定值。对于非凸函数，必须保留真实函数图，不能用凸包或近似替代。

## 7. 条件概率目标与一致性说明

对固定策略 `\pi`，`\nu^\pi(x)` 表示其平稳状态概率。在本输入族中，平稳分布唯一且全部集中于零向量。

目标 `q_n(y_n,k_n\mid x_n,d_n)` 以当前客户库存及配送量为条件。其分母累计所有系统状态 `s` 的平稳概率，其中客户库存必须为 `x_n`，策略配送量必须为 `d_n`。分子使用同一组状态及其平稳权重；对每个这样的状态，再累计满足以下条件的下一系统状态 `z` 的 `Q[z\mid s,\pi(s)]`：客户库存为 `y_n`，且下一策略行程对该客户的访问次数为 `k_n`。仅在分母为正时用分子除以分母。分母为零时，所定义目标取零，没有另行给出替代概率分布。

目标 `p_n(k_n\mid y_n)` 的分子是客户库存为 `y_n` 且策略访问次数为 `k_n` 的状态平稳概率总量，分母是该客户库存为 `y_n` 的所有状态平稳概率总量。其零分母约定采用另一索引记号 `p_i(k_i\mid y_i)`，并将该量设为零。保留这一例外记号，但不把这些零目标行强制作为更新后的转移行。

简化估计用于近似这些条件目标，不要求等于平稳概率比率。更新后的客户 MDP 用它们替代 `q_n`，不同时施加直接五维经验估计器。在固定仿真策略下，对出现无限多次的库存状态，估计具有几乎必然收敛性质；模型本身未规定数值收敛阈值。

`\mathcal U(x,a,B)` 表示定义系统核时所用的需求事件。其分量式记号与向量状态子集 `B` 本身不能构成一致的标量成员关系判断。此处通过已明确给出的客户库存动态向量，以及联合需求分布的精确推前分布，唯一确定系统核，不额外引入标量成员关系约束。

收益定义还存在必须明确保留的不一致：系统收益使用配送后库存持有成本，而客户收益使用当前库存持有成本。因此，将系统收益认定为各客户收益之和通常不成立。不得施加这一恒等关系，也不得修改任何一方的持有成本自变量。

## 8. 算法执行、重放与验证

1. 从可行 `\hat\pi_0` 和初始轮次索引开始。
2. 每轮将仿真库存重置为 `X_0`，观测计数重置为零，估计重置为给定初始表。在仿真期间固定 `\hat\pi_i`。
3. 每次观测先根据当前库存与当前策略的实际访问次数更新条件估计，再抽取一个完整联合需求向量，并按流失需求动态更新库存。
4. 构造简化客户转移，求解所有完整局部收益问题，再针对全部所需状态求解折扣 Bellman 线性规划。
5. 使用得到的客户价值，求解每个系统状态的背包。
6. 在每个状态优化可行系统前瞻目标，得到 `\hat\pi_{i+1}`。增加轮次索引，直至完成规定更新次数。

可复现抽样采用规定的无符号三十二位线性同余生成器。以给定种子初始化内部状态；种子非负，且小于无符号三十二位数的不同取值总数。每次抽取需求时，将上一内部状态乘以 1664525，再加 1013904223，并对无符号三十二位数的取值总数取模。将新状态加二分之一后除以同一模数，得到逆累积分布抽样输入。选择累计概率首次严格超过该输入的联合支持行。保持支持行顺序，所有轮次连续使用同一随机流，不重置生成器。

在精确策略目标并列最优时，规范重放规则先按字典序最小化访问次数，再最小化配送量；排列采用客户优先、车辆其次，且不得牺牲主要目标。保存每轮策略表、估计表、求解器版本及数值设置。求解器容差不能与精确数学关系混为一谈。

验证应覆盖状态及次数支持的完整性、联合分布与边际分布的一致性、对全部可行配送的封闭性、估计归一性、行程重建、精确函数求值、Bellman 价值以及整数背包最优性。所有状态下的零行程和零配送都是可行系统及局部行动，零分配则是可行背包解。有界输入函数、有限需求支持、有界相关访问次数以及严格小于一的折扣因子，共同保证折扣价值有限，并可构造 Bellman 线性规划的常数可行上界价值。这些见证只能证明可行性，不能证明模型忠实性或最优性。

可选收益缓存仅存储返回行动的求值结果，不能替代连续配送域上的优化。对不支持的输入应明确拒绝，而不是删除状态、访问次数、函数节点、需求结果或算法阶段。本构造不声称已经完成任何求解器运行或数值验证。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `solver`, `dimensions`, `inventory_states`, `controls`, `joint_demand`, `demand_marginals`, `system_transition`, `system_idle_witness_by_state`, `reward_profiles`, `pooled_vectors`, `schedulable_vectors`, `lex_min_count_matrix_by_schedulable_vector`, `system_absolute_discounted_bound`, `iterations`, `final_policy`, `rational_encoding`, `certificate_guide`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

核验非参数更新、直接配送行程、容量和折现系统收益，最优性证书适用于给定的实例族。

运行依赖包括 Python 3.10+ (standard library)

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

大实例需要 NumPy。16 位库存状态按顾客顺序编码，两个配送车辆共享所有顾客。每组初始库存都要提交配送方案。原需求分布使次日库存归零，三轮仿真与估计分别从注册状态启动。

<!-- benchmark:paper-citation:start -->
## 论文来源

Anton J. Kleywegt, Vijay S. Nori, Martin W. P. Savelsbergh (2002). The Stochastic Inventory Routing Problem with Direct Deliveries. *Transportation Science*. [DOI](https://doi.org/10.1287/trsc.36.1.94.574) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
