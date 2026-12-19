# Adaptive learning-and-routing policy optimization

For these ten networks, determine the limiting expected reward per unit time as the observation horizon grows. The flow linear program supplies a bound. Attainment requires a policy that uses only observations available at the time and satisfies the queue and workload conditions. The published calculation certifies the limiting rate for the paper’s Algorithm 1 and for a separately specified learning policy. Finite event traces describe sample paths; no finite-horizon maximum is inferred from them.

## Scenario and selected formulation

A service system receives customers of several types and assigns them to servers. Applications include contact centers, computer networks, and manufacturing systems, where the quality of a customer–server match can vary. A match produces a payoff only when service finishes. Its mean is initially unknown, so routing decisions affect both earned rewards and the observations available for learning.

The core decision is the continuous-time routing policy `\pi`. It determines which customer receives service from which server and when. The selected construction is Adaptive UCB Queue Routing, using the complete set of basic feasible actions and the theoretical episode lengths. It combines learning with first-come-first-served randomized routing while retaining the queueing, stability, and workload requirements. The static linear program constructs actions and a benchmark; its objective does not replace the policy objective.

The network and stochastic parameters remain fixed within an instance. Although the setting motivates skill compatibility, the retained mathematical network contains every customer–server pair. The conflicting sparse-network interpretation is not substituted.

## Sets and indices

- `\mathcal I` is the customer-type set, with consecutive integer labels from one through `I`. `\mathcal J` is the server set, with consecutive integer labels from one through `J`. Customer and server vertices remain separately tagged even when their numerical labels coincide.
- `\mathcal L` is the set of routing lines. A line `(ij)` joins customer type `i` to server `j`. `L` is the number of lines. Line vectors may be ordered first by `i` and then by `j`.
- `\mathcal S_i` contains the servers compatible with type `i`; `\mathcal C_j` contains the customer types compatible with server `j`. Under the retained complete-pair definition, these are the entire server set and customer-type set, respectively. `A` denotes a nonempty customer subset, and `\mathcal S_A` is the union of its compatible-server sets.
- `\mathcal X` is the common payoff alphabet. In the selected Bernoulli construction it contains zero and one, including an outcome that has zero probability at a parameter endpoint.
- `\mathscr L` selects line columns from `\mathcal L`; `\mathscr J` selects server-slack columns from `\mathcal J`. `B` is their tagged disjoint union. These selected sets are distinct from the full network sets.
- `\mathcal G(\mathscr L,\mathscr J)` is the associated rooted forest. For a vertex `v`, `\Cap(v)` contains that vertex and all its descendants. `\mathrm C(\Cap(v))` and `\mathrm S(\Cap(v))` contain its customer and server vertices, respectively.
- `\mathcal A` is the complete finite set of basic feasible solutions of the auxiliary linear program. An action is indexed by `a`; `\tilde a` is another action index. `\mathcal L^a` contains exactly the lines with strictly positive `x^a_{ij}`. No numerical support threshold is used.
- `k` ranges over all positive integer episodes; state index zero denotes initialization. `m` indexes episodes in cumulative-duration calculations. Physical time `t` is continuous and nonnegative. The indices `k` and `\ell` also serve as local customer, server, or sample indices where explicitly stated. Neither the episode domain nor physical time is replaced by a finite discretization.

## Parameters and derived quantities

`I`, `J`, and `L` are positive integer cardinalities subject to the network assumption below. For each customer type, `\lambda_i` is its fixed, finite, strictly positive arrival rate, and `\lambda` collects these rates. For each server, `\mu_j` is its fixed, finite, strictly positive service rate, and `\mu` collects those rates.

For each routing line, `\theta_{ij}` is the fixed unknown mean payoff, and `\theta` collects all line means in line order. The general auxiliary problems allow finite nonnegative means and nonnegative slack. The selected adaptive construction uses Bernoulli means between zero and one inclusive and a common fixed, finite, strictly positive slack `\varepsilon`. The law `P_{\theta_{ij}}` assigns probability `\theta_{ij}` to outcome one and the remaining probability to outcome zero. The true means are environmental parameters, not observations available to online action selection.

The fixed episode inputs are the finite real numbers `\alpha`, `\beta`, and `H_0`, subject to the bounds below. For every action, `x^a` is its derived routing-rate vector. The quantity `x_{\min}` is the smallest strictly positive coordinate across every action and its support. For every server and action, `\widetilde\lambda_j^a` totals `x^a_{ij}` over customer types in `\mathcal C_j`; `\rho_j^a` is the corresponding utilization. The derived durations are the warmup `\tau_k`, episode length `H_k`, and cumulative physical time `T_k`.

For each action, `r^a` is obtained by multiplying each supported rate `x^a_{ij}` by its true mean `\theta_{ij}` and adding over `\mathcal L^a`. Its gap `d^a` is the largest reward among all actions minus `r^a`. Both are nonnegative oracle quantities. The vector `x^\theta` is an optimal basic feasible solution of the auxiliary problem at the same slack. These quantities do not supply the adaptive policy with the unknown means.

The matrices `A'` and `A''` record customer and server incidence of line columns. The matrix `\mathbf B` contains the columns selected by a basis. Their entries and construction are specified below; they are derived from the network and selected columns rather than independently chosen inputs.

## Decisions and stochastic policy state

- `\pi` is a policy-valued decision over the entire continuous-time stochastic system. It is not a scalar or a specified finite-dimensional vector. `A_k` is the action selected from `\mathcal A` in episode `k`; integer action identifiers are only labels for that catalog.
- `x` collects the continuous auxiliary routing decisions `x_{ij}` for lines in `\mathcal L`. Each is nonnegative and, by customer balance, cannot exceed `\lambda_i`. The continuous slack vector `\sigma` collects `\sigma_j` for servers in `\mathcal J`; each is nonnegative and cannot exceed the server's slack-adjusted capacity when the auxiliary problem is feasible.
- `v_i` is the unrestricted real customer variable of the auxiliary dual, and `w_j` is its nonnegative real server variable with no finite upper bound. They are auxiliary decisions, not routing-policy decisions.
- `D_{ij}(t)` counts actual type-`i` service completions at server `j` through time `t`. `\mathbb P^\theta_\pi` and `\mathbb E^\theta_\pi` denote the induced probability law and expectation. Expected completions arise from that law and cannot be chosen independently.
- `N^k_{ij}` counts actual line completions during episode `k`. `Y_{ij}` denotes a completion payoff, and `Y^\ell_{ij}` denotes a payoff in an episode's sample enumeration. `T_{ij}(k)` is the cumulative departure count, `S_{ij}(k)` the cumulative observed payoff, `\widehat\theta_{ij}(k)` the positive-count empirical mean, `U_{ij}(k)` the line confidence index, and `U^a(k)` the action confidence index. These are random observations or derived policy state. Counts and cumulative Bernoulli payoffs are nonnegative integers. The scalar `T_k` is physical time and is distinct from `T_{ij}(k)`.

## Objectives

The policy objective is to maximize the stated expected reward rate. For each line in `\mathcal L`, weight the expected actual completion count `D_{ij}(t)` under `\mathbb E^\theta_\pi` by `\theta_{ij}`; add these contributions and divide the total by the positive evaluation time `t`. The undivided total is the accumulated expected payoff. The reward-rate expression is undefined at time zero. Although described as long-term, it contains no limiting operator, limit inferior, or discount factor, and no scalar ordering of its entire time-indexed family is specified.

The auxiliary problem `\operatorname{LP}(\theta,\varepsilon)` maximizes the total of `\theta_{ij}` times `x_{ij}` over all lines in `\mathcal L`, subject to its customer balances, server capacities, and nonnegativity conditions. Its basic feasible solutions define the complete action space independently of knowledge of the means.

The auxiliary dual `\operatorname D(\theta,\varepsilon)` minimizes two totals added together: `\lambda_i` times `v_i` over all customer types, and the capacity remaining after subtracting `\varepsilon` from `\mu_j`, weighted by `w_j`, over all servers. Its inequalities and domains are retained for the dual definition and the nondegeneracy assumption.

## Constraint families and construction rules

### Network cardinality assumption

For the entire instance, `I` and `J` must be positive integers. The set `\mathcal L` contains every pair formed from a customer in `\mathcal I` and a server in `\mathcal J`. Its cardinality `L` is therefore the product of the two cardinalities and must strictly exceed their sum reduced by one. Missing compatibility lines are not permitted under this retained definition.

### Nonempty input stability condition (4), annotated correction

For every nonempty subset `A` of `\mathcal I`, add `\lambda_i` over its customer types and add `\mu_j` over the servers in `\mathcal S_A`. The arrival total must be strictly smaller than the service total. This imposes spare aggregate capacity for every nonempty customer cut. Only the empty subset is excluded: including it would demand that zero be strictly smaller than zero. This exclusion is an annotated quantifier correction, not an originally printed qualification; no nonempty cut is relaxed.

### Policy stability requirement (7)

For each `i` in `\mathcal I`, form expected arrivals through time `t` by multiplying `t` by `\lambda_i`. Subtract the total of `\mathbb E^\theta_\pi` applied to `D_{ij}(t)` over `j` in `\mathcal S_i`. The limit of this difference as time tends to infinity must be below positive infinity. Preserve the actual limit requirement, rather than replacing it with a finite-horizon or limit-superior condition. It expresses stability of the unfinished customer population. The general requirement applies to any nonnegative payoff vector; the selected construction uses Bernoulli means.

### Expected workload requirement (8)

For each `j` in `\mathcal J` and every nonnegative time `t`, total expected completions `D_{ij}(t)` over `i` in `\mathcal C_j` cannot exceed elapsed time multiplied by the capacity remaining after subtracting `\varepsilon` from `\mu_j`. Equivalently, that capacity-time allowance minus the expected completion total must be nonnegative. The corresponding expected workload fraction is at most the slack-adjusted capacity divided by `\mu_j`. The every-time scope is retained, and positive slack provides capacity headroom.

### Arrival-process law

For every `i` in `\mathcal I`, arrivals follow a Poisson process with rate `\lambda_i`, which is strictly positive. Arrival processes are independent across customer types. These stochastic arrivals determine the customers available to route.

### Service-time law

For every `j` in `\mathcal J` and each customer served there, service duration has an exponential distribution with strictly positive rate `\mu_j`. Its distribution depends on the server and not on customer type. Service times are independent between servers and across customers. No additional independence between arrival and service families is imposed beyond the stated assumptions.

### Initially empty system

At physical time zero, no customers are waiting or receiving service. Consequently, `D_{ij}(0)` is zero for every line in `\mathcal L`. This condition also makes the first episode's waiting-customer reallocation vacuous.

### Compatibility and physical service dynamics

At every physical time, `\pi` may start a customer's service only at a compatible idle server. Customers wait until service allocation. Each actual completion adds one departure to the corresponding `D_{ij}(t)`. These dynamics connect routing choices, queues, server availability, and the expected departures used in the objective and policy requirements.

### Bernoulli payoff law

For every line in `\mathcal L` and each service completion, sample `Y_{ij}` from the Bernoulli law with mean `\theta_{ij}`. The mean lies between zero and one inclusive, and observations belong to `\mathcal X`. Samples on each line are independent and identically distributed, and payoffs are sampled independently of the rest of the system. Payoffs become available upon completion, including completions of service begun in an earlier episode.

### KL definition (5)

For any ordered pair of lines `(ij)` and `(k\ell)` in `\mathcal L`, `I(\theta_{ij},\theta_{k\ell})` denotes directed Kullback–Leibler divergence. For each outcome `x` in `\mathcal X`, take `P_{\theta_{ij}}(x)` as the weight and multiply it by the natural logarithm of that probability divided by `P_{\theta_{k\ell}}(x)`. Add those outcome contributions. This use of `I` is distinct from the customer cardinality. No universal numerical convention for undefined endpoint terms is supplied.

### Ordered-mean KL assumption (6)

For every ordered line pair whose first mean `\theta_{ij}` is strictly smaller than the second mean `\theta_{k\ell}`, the directed divergence `I(\theta_{ij},\theta_{k\ell})` must be strictly positive and finite. Retain this assumption together with the closed Bernoulli parameter domain. A second mean equal to one and a strictly smaller first mean produce infinite divergence and violate the assumption. This does not categorically exclude every endpoint; it also does not authorize replacing the closed domain with an open interval.

### Auxiliary customer balances (10b)

For every customer type `i` in `\mathcal I`, the total routing rate `x_{ij}` over compatible servers `j` in `\mathcal S_i` must equal `\lambda_i`. Every unit of incoming customer flow is allocated to a server. These balances also normalize the action-dependent routing probabilities.

### Auxiliary server capacities (10c)

For every server `j` in `\mathcal J`, the total `x_{ij}` over compatible customer types `i` in `\mathcal C_j` cannot exceed `\mu_j` after subtracting the common slack `\varepsilon`. This is the capacity restriction used to construct every action.

### Auxiliary routing nonnegativity (10d)

For every line in `\mathcal L`, `x_{ij}` must be nonnegative. Together with customer balance, this implies the upper bound `\lambda_i`; it is not an independently invented restriction.

### Standard-form action construction (111b)

The standard form has one customer row for each member of `\mathcal I` and one server row for each member of `\mathcal J`. In a customer row, the line coefficients from `A'` applied to `x` total the corresponding entry of `\lambda`. In a server row, the coefficients from `A''` applied to `x`, together with that server's slack `\sigma_j`, total `\mu_j` after subtracting `\varepsilon`. Both `x` and `\sigma` have nonnegative coordinates. This is an exact rewriting of auxiliary feasibility.

The matrix `A'` has `I` rows and `L` columns. Its entry `A'_{i,k\ell}` is one precisely when the line's customer label `k` is `i` and its server label `\ell` belongs to `\mathcal S_i`; otherwise it is zero. The matrix `A''` has `J` rows and `L` columns. Its entry `A''_{j,k\ell}` is one precisely when the line's server label `\ell` is `j` and its customer label `k` belongs to `\mathcal C_j`; otherwise it is zero. Slack columns contain zeros in customer rows and the server identity matrix in server rows. The notation `I` for that identity matrix is distinct from the customer cardinality.

### Server slack nonnegativity

For every `j` in `\mathcal J`, `\sigma_j` must be nonnegative. Thus the standard-form equations cannot conceal a violation of slack-adjusted server capacity.

### Operative server slack definition

For each server `j`, `\sigma_j` is obtained by starting with `\mu_j`, subtracting `\varepsilon`, and then subtracting the total `x_{ij}` over `i` in `\mathcal C_j`. This is unused slack-adjusted capacity. The conflicting expression that omits the subtraction of `\varepsilon` is not used.

### Auxiliary dual line inequalities (16b)

For every line in `\mathcal L`, the combined value of `v_i` and `w_j` must be at least `\theta_{ij}`. Equivalently, subtracting that line's mean from the combined dual values leaves a nonnegative amount. These inequalities define auxiliary dual feasibility; they are not additional decisions or requirements on the routing policy itself.

### Auxiliary dual domains (16c)-(16d)

For each customer type, `v_i` may be any real number. For each server, `w_j` must be nonnegative and has no finite upper bound. Preserve this free-customer-variable representation when interpreting dual nondegeneracy; artificial bounds or arbitrary splitting into nonnegative variables must not redefine the assumption.

### Basis and rooted-forest equivalence

For every selected column set, `B` is a basis precisely when `\mathcal G(\mathscr L,\mathscr J)` is a spanning forest. It contains every customer and server vertex, has no cycles, and each tree has exactly one server root selected by `\mathscr J`. Isolated server-root components are allowed. Parents and children alternate between customer types and servers.

A basis contains as many columns as the combined numbers of customers and servers. Its square matrix `\mathbf B` has full rank. The block `C_{\mathscr L}` consists of the selected line columns, with `A'_{\mathscr L}` above `A''_{\mathscr L}`. The block `D_{\mathscr J}` consists of the selected slack columns, with the zero block `0_{\mathscr J}` above the selected identity columns `I_{\mathscr J}`. Placing these line and slack blocks side by side constructs `\mathbf B`.

Construct `\mathcal A` from every nonsingular candidate basis: solve its standard-form equations, set all nonbasic coordinates to zero, and retain every solution whose basic coordinates are nonnegative. The catalog must be nonempty and complete. Sampling bases, omitting feasible actions, clipping rates, or deleting actions with unused servers would change this construction.

### Basic routing coordinates (11)

For every rooted forest basis and line `(ij)`, determine `x_{ij}` from the orientation. If customer `i` is a child of server `j`, add `\lambda_k` over customer vertices in `\mathrm C(\Cap(i))`, then subtract the total slack-adjusted capacities of server vertices in `\mathrm S(\Cap(i))`. Each such server contributes its `\mu_\ell` after subtracting `\varepsilon`.

If customer `i` is the parent of server `j`, instead use the subtree rooted at `j`: total the slack-adjusted capacities over `\mathrm S(\Cap(j))` and subtract the arrival rates over `\mathrm C(\Cap(j))`. If the line is not selected by `\mathscr L`, its coordinate is zero. These coordinates construct the same basic solution as the standard-form equations and must undergo the same feasibility test; they do not define another routing discipline.

### Primal and dual nondegeneracy assumption

Every basic feasible solution of `\operatorname{LP}(\theta,\varepsilon)` and `\operatorname D(\theta,\varepsilon)` is assumed nondegenerate. For a feasible primal basis, every basic coordinate must therefore be strictly positive. A degenerate feasible basis must be reported as an assumption failure, not silently discarded. The dual condition is interpreted in the displayed free-`v_i` representation. The specification also asserts uniqueness of the optimal basic feasible solution under its nondegeneracy assumption; a detected tie must not be removed by changing that assumption.

### Printed permitted-slack bound (12)

Use the specified basis `B`, which must be feasible and nondegenerate at zero slack. For each server `j` in `\mathcal J`, total `\mu_\ell` over server vertices in `\mathrm S(\Cap(j))`. Subtract the total `\lambda_k` indexed by that same server set, and divide the difference by the number of server vertices in that subtree. The selected `\varepsilon` must be strictly positive and strictly smaller than the minimum of these quantities across all servers. The underlying lemma also permits zero slack, but the adaptive construction selects positive slack. Do not add a minimum over other bases.

The arrival-rate sum deliberately retains its printed server-subtree index set. Since arrival rates are customer-indexed, this leaves a semantic discrepancy. Every server-rooted subtree includes its root, so its denominator is positive, and the accessed labels collectively include every server label. If `J` exceeds `I`, some arrival-rate accesses are undefined. If `J` does not exceed `I`, literal numerical access is possible but does not identify customer and server vertices or resolve the discrepancy. Do not replace the server set with a customer set or invent additional arrival rates. Feasibility and nondegeneracy of the selected basis at positive slack require independent checking; the printed bound alone is not a verified preservation result.

### Printed positive-load domain (34)

For every action `a` in `\mathcal A` and server `j` in `\mathcal J`, obtain `\rho_j^a` by dividing `\widetilde\lambda_j^a` by `\mu_j`. The result must be strictly between zero and one. Auxiliary feasibility alone permits an unused server with zero load, even in a nondegenerate action. Such an action remains in the complete catalog and exposes a failure of the printed episode construction's applicability. It cannot be deleted, perturbed to positive load, or handled by an invented logarithmic limiting convention.

### Theoretical episode coefficient bound (35)

The finite coefficient `\alpha` must be at least one and at least the following quotient for every server `j` in `\mathcal J` and every action `a` in `\mathcal A`.

To form the numerator, add `\widetilde\lambda_j^a` and `\mu_j`, multiply their sum by three and by the natural logarithm of `\rho_j^a`, and then subtract twice a square root. Inside that square root, add two terms: the square of the difference obtained by subtracting `\widetilde\lambda_j^a` from `\mu_j`; and nine times `\widetilde\lambda_j^a`, times `\mu_j`, times the square of the natural logarithm of `\rho_j^a`. The denominator is twice that same squared service-minus-arrival difference, multiplied by the natural logarithm of `\rho_j^a`. Divide the entire numerator by the entire denominator.

Taking the largest of these quotients and one gives the required lower bound. Every pair in the complete action–server catalog participates. The calculation requires the printed positive-load domain; no zero-load extension is supplied.

### Episode exponent domain

The fixed real exponent `\beta` must be strictly greater than one. It controls the growth of warmup durations throughout the infinite episode sequence.

### Fixed episode-duration lower bound (36)

The fixed real duration `H_0` must be at least one and at least four divided by `x_{\min}`. Compute `x_{\min}` from all strictly positive line rates of all actions, excluding only zero coordinates. With a finite nonempty catalog and positive customer arrival rates, every action has nonempty support, so this minimum is positive.

### Predetermined episode lengths (36)

For each positive integer `k`, form the natural logarithm of twice `J` times `k`, raise that logarithm to the power `\beta`, and multiply by `\alpha` to obtain `\tau_k`. Add `H_0` to obtain `H_k`. These are predetermined positive real durations. Each episode contains a warmup followed by a period of length `H_0`, and routing operates throughout both periods. Theoretical durations are not replaced by numerical variants, integer rounding, or unit-time stepping.

### Cumulative episode time (75)

For every positive integer `k`, `T_k` is the total of `H_m` over all episodes from the first through episode `k`, including the current episode. It is cumulative physical time, not a line departure counter. Since every episode lasts at least `H_0`, episode boundaries cannot accumulate in finite time.

### Algorithm 1 initialization

Begin with the first episode. For every line in `\mathcal L`, initialize `T_{ij}(0)`, `S_{ij}(0)`, and `\widehat\theta_{ij}(0)` to zero, and initialize `U_{ij}(0)` to positive infinity. For every action in `\mathcal A`, initialize `U^a(0)` to positive infinity. These are prescribed initial policy-state values, not tunable inputs or independently optimized variables.

### Episode action selection

At the beginning of every positive integer episode `k`, choose `A_k` among the actions in `\mathcal A` attaining the largest previous-episode index `U^a(k-1)`. Break ties arbitrarily. Selection uses the confidence indices rather than the unknown rewards `r^a`.

### Action-change reallocation

At a boundary after the first episode, if `A_k` differs from `A_{k-1}`, reassign every waiting type-`i` customer to a compatible server's virtual queue. For `j` in `\mathcal S_i`, the assignment probability is the selected routing rate `x^{A_k}_{ij}` divided by `\lambda_i`. These probabilities are nonnegative and total one by auxiliary customer balance. Reorder each virtual queue by customers' original arrival times.

Customers already in service retain their service. If the action does not change, no boundary reallocation is prescribed. No value is assigned to `A_0`; the initially empty queues make first-episode waiting-customer reallocation unnecessary.

### FCFS random routing within episodes

Throughout each episode of length `H_k`, apply Algorithm 2, FCFS randomized routing, using `A_k`. For a fixed action `a`, each arriving type-`i` customer joins server `j`'s virtual queue with probability `x^a_{ij}` divided by `\lambda_i`, over compatible servers. Start service immediately if that server is idle.

At each completion at server `j`, obtain the departing customer's Bernoulli payoff `Y_{ij}`. If the virtual queue is nonempty, begin service of its head customer. Virtual queues follow first-come-first-served order. These event-driven rules operate during warmup and the fixed-duration period under continuous-time dynamics.

### Global actual-departure counter update (30)

At the end of every episode `k` and for every line in `\mathcal L`, obtain `T_{ij}(k)` by adding `N^k_{ij}` to `T_{ij}(k-1)`. Count every actual completion during the entire episode, including service begun in an earlier episode and completions on lines outside the current action's support. If there are none on a line, its increment is zero. Counts follow the actual service line and do not move when waiting customers are reassigned.

### Cumulative payoff and positive-count empirical mean (31)

For every episode and line, obtain `S_{ij}(k)` by adding all observed `Y^\ell_{ij}` for the episode's `N^k_{ij}` completions to `S_{ij}(k-1)`. An episode with no such completions contributes an empty total. When `T_{ij}(k)` is positive, `\widehat\theta_{ij}(k)` is the cumulative payoff divided by that cumulative count.

When the count is zero, do not evaluate or assign a new empirical mean. Retain the prescribed initialization and use the zero-count confidence rule directly. The cumulative payoff statistic reproduces the sample average at positive counts without inventing observations or a zero-denominator convention.

### Global line confidence update (32)

For every episode `k` and every line, if `T_{ij}(k)` is positive, set `U_{ij}(k)` to `\widehat\theta_{ij}(k)` plus the square root of the natural logarithm of `k` divided by `T_{ij}(k)`. If the count is zero, the confidence index is positive infinity. Recompute every line's index at every episode end, including lines receiving no new observations, because the episode number in the confidence term changes.

### All-action confidence indices, source (219) form

At the end of every episode `k`, recompute `U^a(k)` for every `a` in `\mathcal A`. For each line in `\mathcal L^a`, multiply its fixed action rate `x^a_{ij}` by the current line index `U_{ij}(k)`, then add the contributions. Use only strictly positive-support lines, so zero rates are never multiplied by infinite indices.

The selected construction uses global actual-departure counts, current indices for every line, and updated indices for every action. It differs from selected-support-only and selected-action-only pseudocode; those variants are not asserted to be equivalent. Together with the explicit zero-count handling, these rules determine the selected adaptive policy state.

## Linked benchmark and scope limitations

For any nonnegative time `t`, `R^\theta_\pi(t)` is the linked expected regret. For each line in `\mathcal L`, take elapsed time multiplied by the oracle routing rate `x^\theta_{ij}`, subtract the expected actual completions `D_{ij}(t)` under `\mathbb E^\theta_\pi`, and weight that difference by `\theta_{ij}`. Add over all lines. Use the same fixed `\varepsilon` and complete auxiliary problem as in the action construction. This benchmark is neither a replacement objective nor an additional feasibility condition; no finite-time nonnegativity constraint is imposed on regret.

The retained model is an infinite-episode, continuous-time stochastic policy problem. No finite exact history-tree representation or complete finite Gurobi encoding of its policy decisions, expectations, and infinite-time requirements is supplied. The auxiliary linear programs do not remove that limitation. The slack indexing, Bernoulli boundary restrictions, positive-load applicability, and annotated interpretation choices remain explicit; they do not establish a validated numerical instance or a successful full-policy solve.

The compact submission identifies the published adaptive FCFS policy with vanishing exploration and supplies its limiting flow on each route. The checker certifies this policy on eligible complete, nondegenerate queue networks of order two to four. A different stabilizing policy requires a separate attainment proof.
