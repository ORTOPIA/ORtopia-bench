# Infinite-horizon discounted POMDP with convex utility

## Scenario and information available to the controller

A controller repeatedly acts on a system with an observable component `X_n` and a hidden component `Y_n`. At stage `n`, the controller has seen the current and all earlier observations and knows its own earlier actions. It chooses `A_n` before the next state pair is drawn. Action feasibility depends on the current observation. The cost depends on the hidden component as well as on the observation and action, so the controller does not observe the running discounted cost. The controller knows the model data, including the fixed initial observation `x` and the prior law `Q_0` of `Y_0`.

The selected problem uses the full infinite horizon and fixes `U` to the square function. Its exact Bellman characterization uses the joint conditional law of the hidden state and the accumulated cost. Finite-horizon values below are iterates used to characterize the infinite-horizon value. The formulation has no prescribed finite stopping tolerance.

## Sets and indices

- `E_X` and `E_Y` are the nonempty observable and hidden state spaces, respectively. `A` is the ambient action space. Each is a Borel subset of a Polish space. Joint states list the observable component first and the hidden component second.
- `D` is the Borel graph of feasible observation and action pairs. For each `x` in `E_X`, `D(x)` consists of all actions paired with `x` in `D`. The graph contains the graph of a measurable map from `E_X` to `A`. Every `D(x)` is therefore nonempty and is assumed compact. The required upper semicontinuity means that whenever observations `x_n` converge to `x` and each `a_n` is feasible at its corresponding `x_n`, the action sequence has an accumulation point in `D(x)`.
- `\mathbb N_0` indexes stages starting at zero. `\mathbb N` indexes positive integers. A finite horizon of length `n` covers stage zero through the stage immediately preceding `n`. The index `k` denotes a stage whose cost is being accumulated.
- `H_0` is `E_X`. Obtain `H_n` for each positive `n` by appending an action from `A` and a new observation from `E_X` to the preceding history space. Equip these spaces with the Borel product structure. A history `h_n` begins at observation `x_0`, alternates actions and observations, and ends at observation `x_n`, with `n` actions and one more observation than actions. The domain includes histories of zero predictive probability.
- `\mathcal B(\cdot)` denotes the Borel sigma-algebra of its argument, and `B` denotes an event in the space specified for the relevant law or kernel. `\mathbb P(\cdot)` denotes the Borel probability measures on its argument. `\mathbb R_+` denotes the nonnegative reals.
- `\mathbb P_b(E_Y\times\mathbb R_+)` is the class of joint probability laws `\mu` with coordinates in hidden-state then accumulated-cost order, denoted `y` and `s`. For each law there is a finite positive `K` such that the entire cost mass lies between zero and `K`, inclusive. The bound can depend on the law.
- `E` is the embedded state space with coordinates `x`, `\mu` and `z`, in that order. They range over `E_X`, `\mathbb P_b(E_Y\times\mathbb R_+)`, and the real scales strictly greater than zero and at most one. Use the weak-convergence topology for the joint-law coordinate.
- `\Pi` is the class of admissible history policies. `F` is the class of admissible embedded rules. `\Pi^M` is the class of embedded Markov policies. `\mathcal C(E)` is the trial value-function class. The corresponding rules and domains are specified below.

## Parameters and constructed inputs

- `x` is fixed in `E_X` for each evaluation and is the value of `X_0`. `Q_0` is the known Borel probability law of `Y_0` on `E_Y`. Zero prior masses are allowed.
- `c` is the measurable, continuous one-stage cost, defined for every feasible pair from `D` and every current hidden state `y` in `E_Y`. Its arguments are the current observation `x`, hidden state `y` and action `a`. The finite uniform lower bound `\underline c` is strictly positive and strictly below the finite uniform upper bound `\overline c`. Every stage cost lies between these bounds, with equality at either endpoint allowed. The bounds may be loose.
- `\beta` is a fixed real discount factor strictly between zero and one. `U` maps nonnegative reals to real values and returns the square of its argument `u`, including at zero. It is continuous, strictly increasing and convex on that domain. `\delta_r` is the Dirac probability measure giving all mass to the point `r`.
- `\lambda` on `E_X` and `\nu` on `E_Y` are sigma-finite reference measures. The joint transition density `q` is nonnegative, measurable, continuous and bounded on its domain. For every feasible current observation and action and every current hidden state `y`, it is indexed by the next observation `x'` in `E_X` and the next hidden state `y'` in `E_Y`. Its integral over the full next-state space against the product of `\lambda` and `\nu` is exactly one. Zero densities are allowed. A product reference measure imposes no independence on the state coordinates.
- `Q` is the joint transition kernel. For every feasible current triple and every Borel event `B` of next-state pairs, integrate `q` over `B` against the product of `\lambda` and `\nu`. For each feasible current triple and each `x'`, construct `q^X` by integrating `q` over all `y'` against `\nu`. This is the conditional next-observation density with respect to `\lambda`.

## Decision variables

- `\sigma` is the function-valued decision in the original problem. It selects one deterministic measurable history rule `g_n` at every stage in `\mathbb N_0`. A rule selects an action from the feasible section of the final observation at every history in its domain. `\pi` denotes a policy in policy-specific notation, either a history policy in `\Pi` or an embedded rule sequence in `\Pi^M`, according to context.
- `f` denotes an embedded rule in `F`, and `f_n` denotes the stage `n` component of an embedded Markov policy. At each state in `E`, `a` denotes the local action considered in the Bellman infimum. The action range is `D(x)` at that state.
- `f^*` denotes an attaining stationary embedded selector. `g_n^*` denotes its induced history rule at stage `n`. These symbols describe an optimal representative and its implementation on histories. The decision domains are the stated action sections and measurable-rule classes.

## Objective

For each fixed `x` in `E_X`, `J_\infty(x)` is the infimum over policies `\sigma` in `\Pi` of the expected square of the full discounted path cost `C`. On each path, use `c` at `X_k`, `Y_k` and `A_k` for every stage `k` in `\mathbb N_0`. Multiply each stage cost by `\beta` raised to the power `k` and add all the discounted costs. Apply `U` to this entire total. Take the path expectation `\mathbb E^\sigma_{xy}` for each starting hidden state `y` in `E_Y`, then average over `y` with `Q_0`. Equivalently, take `\mathbb E^\sigma_x` of the squared total under the prior-mixture law. The same policy applies across the hidden initial states. Taking the square before averaging makes the criterion sensitive to cost variability.

## Constraints and defining relationships

### History policy assembly

The policy `\sigma` belongs to `\Pi` and contains one rule `g_n` for every `n` in `\mathbb N_0`, ordered by stage.

### Measurability of history rules

For every `n` in `\mathbb N_0`, `g_n` is a measurable map from `H_n` to `A` using the Borel history structure. The rule can use the full observable history. Neither the hidden state nor the accumulated cost is a history coordinate.

### History action feasibility

For every `n` in `\mathbb N_0` and every `h_n` in `H_n`, the action returned by `g_n` must belong to `D(x_n)` for the final observation `x_n`. This requirement also applies on histories of zero predictive probability.

### Realized action recursion

At stage zero, obtain `A_0` by applying `g_0` to `X_0`. For every `n` in `\mathbb N`, obtain `A_n` by applying `g_n` to the realized history of observations and intervening actions through `X_n`. This action is used to generate the next state pair.

### Prior mixture of path laws

For every `x` in `E_X`, `y` in `E_Y` and `\pi` in `\Pi`, `\mathbb P_{xy}^\pi` starts at the specified pair and uses the actions prescribed by `\pi` and the joint kernel `Q` at every transition. The process coordinates `X_n` and `Y_n` are the coordinate projections. Construct `\mathbb P_x^\pi` by averaging the conditional path laws over all `y` under `Q_0`. The expectations `\mathbb E_{xy}^\pi` and `\mathbb E_x^\pi` use their respective laws.

### Discounted accumulated cost

Start `S_0` at zero. For every `n` in `\mathbb N`, `S_n` is the total through the stage immediately before `n`, using the cost `c` at each realized triple and the discount `\beta` raised to that stage index. At stage `n`, the increment to `S_{n+1}` is the stage cost at `X_n`, `Y_n` and `A_n`, scaled by `\beta` raised to the power `n`. The latent path cost `C` is the limit of the partial totals. On every path it lies between the two stage-cost bounds each divided by one minus `\beta`. Consequently every policy objective, and its infimum, lies between the squares of those two endpoints.

### Marginals of the joint law

For every `\mu` in `\mathbb P_b(E_Y\times\mathbb R_+)`, obtain `\mu^Y` by projecting onto the hidden-state coordinate and `\mu^S` by projecting onto the accumulated-cost coordinate. Use the same joint law for both projections. The marginals do not determine the dependence in the joint law.

### Joint Bayesian update (3.2)

For `x` and `x'` in `E_X`, `a` in `D(x)`, `\mu` in `\mathbb P_b(E_Y\times\mathbb R_+)`, and nonnegative `z`, construct the next joint law `\Psi` as follows. For each origin pair `y` and `s`, multiply its stage cost `c` by `z` and add the result to `s`. Put a Dirac mass on that updated cost `s'`. Weight the candidate next hidden state `y'` by the joint density `q` at `x'` and `y'` given the current triple, with reference measure `\nu` for `y'`. For each `B` in `\mathcal B(E_Y\times\mathbb R_+)`, retain the contributions whose next hidden state and updated cost lie in `B`, and integrate them over the origin pairs under `\mu`.

Normalize this event weight by the average of `q^X` at `x'` over the current hidden marginal `\mu^Y`, using the same `x` and `a`. The ratio defines a law in `\mathbb P_b(E_Y\times\mathbb R_+)` where this denominator is strictly positive and finite. Zero denominators have no assigned posterior. The general sigma-finite setting can also give an infinite density at an individual observation, and the ratio supplies no pointwise posterior there. Both sets have predictive measure zero. In the finite counting case with an atomic input law, sum all contributions to identical next-state and cost atoms before normalization.

### Filter initialization (3.3)

For every `h_0` in `H_0` and every `B` in `\mathcal B(E_Y\times\mathbb R_+)`, `\mu_0` gives `B` its mass under the product of `Q_0` on the hidden coordinate and `\delta_0` on the cost coordinate. This assigns the same initial law to every initial observation.

### Filter recursion (3.3)

For every `n` in `\mathbb N_0`, each `h_n` in `H_n`, each `a` in `D(x_n)` and each `x'` in `E_X`, use `\Psi` to construct `\mu_{n+1}` for the extended history. Supply `x_n`, `a`, `x'`, the current law `\mu_n` at `h_n`, and the scale given by raising `\beta` to the power `n`. The recursion applies to every Borel event `B` in the joint-law space wherever the current law and the update are defined. The first update uses the initialized law and scale one, so the updated cost at each origin hidden state is its first stage cost.

### Conditional-law interpretation

For every `\pi` in `\Pi`, `x` in `E_X`, `n` in `\mathbb N_0` and `B` in `\mathcal B(E_Y\times\mathbb R_+)`, `\mu_n` gives the conditional probability of the joint pair `Y_n` and `S_n` lying in `B` given the realized observable history through `X_n`. The identification holds almost surely under `\mathbb P_x^\pi`.

### Predictive observation kernel

For every `x` in `E_X`, `a` in `D(x)`, law `\mu` in `\mathbb P(E_Y)` and event `B` in `\mathcal B(E_X)`, construct `Q^X` by averaging `q^X` over the hidden states under `\mu` at each candidate `x'`, then integrating that average over `B` against `\lambda`. For an embedded joint law, supply its marginal `\mu^Y` as the probability argument.

### Embedded transition kernel

For each state in `E`, each `a` in `D(x)` and each `B` in `\mathcal B(E)`, `\widetilde Q` assigns `B` the probability that the next embedded state lies in it. Draw `x'` under `Q^X` using `x`, `\mu^Y` and `a`. The other next-state coordinates are the updated law from `\Psi` and the current scale `z` multiplied by `\beta`. Integrate the membership of this next state in `B` over the predictive full-measure domain.

### Embedded terminal cost

For every state in `E`, `V_0` is the average of `U` applied to the accumulated-cost coordinate `s` under the joint law `\mu`. Thus `V_0` averages the square of the cost already accrued. The embedded one-stage cost is zero.

### Embedded rule admissibility

A rule `f` belongs to `F` when it is a measurable map from `E` to `A` and its action lies in `D(x)` at every embedded state with observation `x`.

### Embedded policy assembly

An embedded Markov policy `\pi` belongs to `\Pi^M` when it is an infinite sequence with a rule `f_n` in `F` for every `n` in `\mathbb N_0`. Repeating a single `f` gives a stationary embedded policy.

### Induced history decision rules

At every initial observation `x_0` in `E_X`, evaluate `f_0` at that observation, the initialized law `\mu_0` and scale one to get `g_0`. For every `n` in `\mathbb N` and `h_n` in `H_n` with a defined filter, get `g_n` by evaluating `f_n` at `x_n`, the filtered `\mu_n` and `\beta` raised to the power `n`. On all other histories use a measurable selector whose graph lies in `D`, evaluated at the final observation. This extends the action rules to their entire domains without assigning a posterior there.

### Trial value domain

The class `\mathcal C(E)` consists of real-valued functions `v` on `E` that are lower semicontinuous with the weak-convergence topology on the joint-law coordinate and are at least `V_0` at every state.

### Fixed-rule Bellman operator

For each `v` in `\mathcal C(E)`, `f` in `F` and state in `E`, `T_f` evaluates `v` one step ahead. Use the action returned by `f` at the current state. Average the value of `v` at the next observation `x'`, updated law from `\Psi` and scale `z` multiplied by `\beta` under `Q^X` with the current marginal `\mu^Y` and chosen action. The predictive average uses the full-measure update domain.

### Minimum Bellman operator (3.7)

For each `v` in `\mathcal C(E)` and state in `E`, `T` computes the infimum over `a` in `D(x)` of the predictive one-step average of `v`. For each candidate `a`, use `Q^X` with `\mu^Y` and that action, the corresponding update from `\Psi`, and the scale `z` multiplied by `\beta`. A rule `f` in `F` is a minimizer of `v` when the results of `T_f` and `T` on `v` agree throughout `E`. The function `V_0` belongs to `\mathcal C(E)`. At every state and for every `f` in `F`, applying `T_f` to `V_0` gives a value at least as large as applying `T` to `V_0`, which in turn gives a value at least as large as `V_0` there.

### Finite policy value (3.5)

For every `n` in `\mathbb N`, `\sigma` in `\Pi` and state in `E`, `V_{n\sigma}` evaluates the first `n` stages under that policy. For each pair `y` and `s`, use the path law starting from `x` and `y`. Multiply `S_n` by `z`, add `s`, apply `U`, and take the path expectation `\mathbb E^\sigma_{xy}`. Average those expectations under the joint law `\mu` of `y` and `s`.

### Finite optimal value (3.6)

For every `n` in `\mathbb N` and each state in `E`, `V_n` is the infimum of `V_{n\sigma}` over all `\sigma` in `\Pi` at that state.

### Optimal finite value iteration

For every `n` in `\mathbb N`, `V_n` belongs to `\mathcal C(E)`. Starting at `V_0`, apply `T` to the preceding value function once for each iteration through `n`. The result over all of `E` is `V_n`.

### Finite embedded policy evaluation

For every `n` in `\mathbb N` and each `\pi` in `\Pi^M`, obtain `V_{n\pi}` on `E` by composing the fixed-rule operators for its first `n` rules. Start with `V_0`, apply the operator for the last of those rules first, and work backward to `T_{f_0}`.

### Infinite policy value (6.2)

For every `\sigma` in `\Pi` and state in `E`, `V_{\infty\sigma}` evaluates the whole path. For each pair `y` and `s`, start the path at `x` and `y`, multiply `C` by `z`, add `s`, apply `U` and take `\mathbb E^\sigma_{xy}`. Average over the joint law `\mu`, with hidden state first and cost second. The infinite value `V_{\infty\pi}` of a stationary embedded policy `\pi` repeating `f` is denoted `V_f`.

### Infinite embedded optimal value (6.2)

At every state in `E`, `V_\infty` is the infimum over `\sigma` in `\Pi` of `V_{\infty\sigma}` evaluated at that state.

### Lower comparison function

For each `\mu` in `\mathbb P_b(E_Y\times\mathbb R_+)` and each scale `z` between zero and one inclusive, construct `\underline b` using `\underline c`. Divide `\underline c` by one minus `\beta` and multiply by `z` to get the scaled discounted cost of paying the lower bound at every future stage. Add that amount to each `s`, apply `U`, and average over `\mu^S`.

### Upper comparison function

For each `\mu` in `\mathbb P_b(E_Y\times\mathbb R_+)` and each scale `z` between zero and one inclusive, construct `\overline b` using `\overline c`. Divide `\overline c` by one minus `\beta` and multiply by `z` to get the scaled discounted cost of paying the upper bound at every future stage. Add that amount to each `s`, apply `U`, and average over `\mu^S`.

### Convex Bellman fixed point

Require `v` to lie in `\mathcal C(E)` and to equal the result of applying `T` to itself at every state in `E`. Together with the pointwise comparison bounds below, this characterizes `V_\infty` as the unique such function.

### Fixed-point comparison bounds

At every state in `E`, `v` is at least `\underline b` and at most `\overline b`, both evaluated at the state's joint law `\mu` and scale `z`. Both endpoints are allowed.

### Pointwise limiting iterates

At every state in `E`, repeatedly apply `T` starting from `V_0`, `\underline b` or `\overline b`. As the number `n` of applications tends to infinity, the first two sequences increase monotonically to `V_\infty`, and the third decreases monotonically to it.

### Initial value recovery

For each `x` in `E_X`, obtain `J_\infty(x)` by evaluating `V_\infty` at observation `x`, the product of `Q_0` and `\delta_0` in hidden-state then cost order, and scale one. The cost coordinate starts at zero, so this evaluation yields exactly the prior-mixture objective.

### Optimal embedded selector

There exists a rule `f^*` in `F` for which applying the corresponding fixed-rule operator `T_{f^*}` to `V_\infty` yields the same value as applying `T` at every state in `E`. Repeating `f^*` attains the embedded optimum and is stationary on `E`.

### Optimal history policy recovery

For every `n` in `\mathbb N_0` and every `h_n` in `H_n` with a defined filter, evaluate `f^*` at `x_n`, the law `\mu_n` at that history and `\beta` raised to the power `n` to obtain `g_n^*`. At stage zero this uses `\mu_0` and scale one. Elsewhere outside the filter domain, use a measurable feasible selector of `D` at the final observation. The resulting history policy is admissible everywhere and attains `J_\infty`.

### Convex truncation inequality

For all nonnegative `s_1` and `s_2`, utility `U` of their total is at most utility `U` of `s_1` plus the product of `s_2` and the right derivative `U'_+` evaluated at their total. This derivative is nonnegative and nondecreasing. For the square utility it returns twice its nonnegative argument `u`.

### Convex truncation allowance

For every `n` in `\mathbb N` and state in `E`, construct `\delta_n(\mu,z)` using the uniform upper cost bound `\overline c`. First divide `\overline c` by one minus `\beta` and multiply by `z`. For each `s`, add this amount to `s` and evaluate `U'_+` at the resulting total. Average those derivative values under `\mu^S`. Multiply the average by the same scaled upper cost amount further discounted by `\beta` raised to the power `n`. This factor bounds the starting scale `z` times the discounted cost beyond the first `n` stages. The bounded cost support and strict discount make the allowance finite and ensure it tends to zero at every fixed embedded state.

### Finite-iterate error bound

For each `n` in `\mathbb N` and every state in `E`, `V_\infty` is at least `V_n` and at most `V_n` increased by `\delta_n(\mu,z)`, with all values taken at the corresponding state or its law and scale. The allowance controls the truncation error in the exact infinite-horizon value.

## Data scope

Finite rational inputs form an exact subclass of the same model. The state and action spaces may be finite discrete sets of arbitrary nonempty cardinalities, with a nonempty action list for each observation. Counting reference measures give every singleton unit mass. For each feasible observation and action and each current hidden state, specify a nonnegative rational transition row covering all next observations and hidden states and totaling one. The entries are the corresponding singleton probabilities under `Q`. Summing over next hidden states gives `q^X`. Specify a nonnegative rational prior over all hidden states totaling one, a positive rational cost for every feasible current triple, rational cost bounds with the stated ordering and coverage, and a rational discount strictly between zero and one. Retain zero transition entries and prior masses. Hidden-state cost dependence is reflected by differing costs for some common feasible observation and action at distinct hidden states. The finite input tables still define an infinite-horizon policy problem and a measure-valued Bellman fixed point. Finite exact Gurobi representability of the full formulation is unestablished.
