# Affine Dynamic-Bid-Price LP: Normalized P1 and Paired D1

## Scenario and modeling scope

A revenue-management operator allocates limited resources among customer classes over a finite sales horizon. For example, resources may represent seats on flight legs, while a customer class represents an itinerary and fare category. Accepting a request earns class-specific revenue and uses the resources required by that class. Even when sufficient resources remain, the operator may reject a request to preserve capacity for more valuable future demand.

The model uses an affine approximation to the dynamic programming value function to obtain time-dependent marginal resource values, or dynamic bid prices. The selected formulation consists of the complete normalized P1 and its paired D1. These are two separate continuous linear programs, not a single model containing both sets of variables and constraints. P1 is the primary revenue-maximization program; D1 is its paired minimization program.

The primal-dual relationship is exact for these linear programs. It does not make the affine approximation an exact representation of the underlying dynamic program. No temporal monotonicity restrictions, additional sign restrictions on bid prices, alternative deterministic program, quasistatic approximation, or policy-optimization subproblem is included.

## Sets, indices, and fixed data

### Indices and dimensions

- `m` is the positive integer number of resources. The resource index `i` runs from one through `m`.
- `n` is the positive integer number of product or customer classes. The class index `j` runs from one through `n`.
- `\tau` is the positive integer number of sales periods and identifies the last period in which sales can occur. The period index `t` runs from one through `\tau`.
- D1 also references the fixed terminal coefficients in the period immediately following the last sales period.

### Capacity, consumption, revenue, and arrival parameters

- `\vec c` is the initial capacity vector. Its component `c_i` is a strictly positive integer giving the amount of resource `i` available at the beginning of period one.
- `A` is the resource-consumption matrix, with `m` rows and `n` columns. Its integer entry `a_{i,j}` specifies the amount of resource `i` required by a class `j` customer. The column `A^j` contains all resource requirements for class `j`.
- `f_j` is the strictly positive, time-independent revenue from accepting a class `j` request. There is one such parameter for each class. No time-dependent revenue variant is used.
- `p_{t,j}` is the fixed probability of a class `j` arrival in period `t`, for every sales period and class. Each probability is between zero and one, inclusive. Within each period, the total of the class probabilities cannot exceed one. Individual probabilities may be zero, and probabilities may be stationary or time-varying.
- The no-arrival probability in each period is the residual obtained by subtracting the total class-arrival probability from one. It is derived from `p_{t,j}`, not independently specified or optimized.

The algebraic specification requires integer entries in `A` but does not impose a universal nonnegative or binary entry domain. No such additional restriction is introduced here. If signed entries are supplied, the linear-program coefficients remain defined, but a next state need not remain inside the specified resource-state box. A physical finite-state inventory interpretation for such data therefore requires separate justification; it is not guaranteed by this algebraic specification.

### Resource states

`\mathscr R` is the complete finite resource-state box. Each state `\vec r` is a vector with `m` integer components. For every resource `i`, its component `r_i` can be any integer from zero through `c_i`, inclusive. Every combination of these component values is included.

`\mathscr R_t` is the period-specific state set. In period one it contains only `\vec c`. In every later sales period it is the entire set `\mathscr R`. These sets are not filtered by reachability from the initial state, positive arrival probabilities, optimality, or any candidate policy.

### Contingent acceptance actions

`\vec u` is an acceptance-action vector with one binary component `u_j` for each class. A component of one means that a class `j` customer would be accepted if that class arrived; a component of zero means rejection.

`\mathscr U_{\vec r}` contains every admissible binary action at state `\vec r`. For every class `j` and every resource `i`, `r_i` must be at least the amount obtained by multiplying `a_{i,j}` by `u_j`. Consequently, if any resource requirement of a class exceeds the corresponding available resource, that class must be rejected. If all its requirements can be met, either acceptance or rejection is permitted. The all-rejection action is always included.

Feasibility is tested separately for each class because at most one customer arrives in a period. Resource requirements are not added across all classes marked for acceptance. No simultaneous aggregate-consumption restriction is imposed on `\vec u`.

Every sales period, every state in `\mathscr R_t`, and every action in that state's `\mathscr U_{\vec r}` define one P1 variable and one D1 inequality. State and action vectors are finite indices and fixed coefficients, not additional optimization variables. All eligible indices are retained, including zero-probability contingencies and distinct indices having identical coefficients. For a reproducible enumeration, order states lexicographically and, within each state, order actions lexicographically.

## One-step outcomes and derived coefficients

Within a period, the class-arrival events and the no-arrival event are mutually exclusive and exhaustive. A class `j` event has probability `p_{t,j}`. If `u_j` indicates acceptance, the reward is `f_j` and the next resource vector is obtained by subtracting column `A^j` from `\vec r`. If `u_j` indicates rejection, the reward is zero and the state is unchanged. A no-arrival event also gives zero reward and leaves the state unchanged.

`\vec R^{t+1}` denotes the random resource vector in the next period, and `R_i^{t+1}` denotes its component for resource `i`.

Two derived coefficient families are required:

- **One-period expected revenue:** For each period `t`, state `\vec r`, and admissible action `\vec u`, multiply `p_{t,j}`, `f_j`, and `u_j` for each class `j`, then add these class contributions over all classes. This coefficient is used in the P1 objective and in the D1 inequality for the same period-state-action index.
- **Expected next-period resource:** For each such index and each resource `i`, begin with `r_i`. For every class `j`, multiply `p_{t,j}`, `a_{i,j}`, and `u_j`; add these contributions over all classes and subtract the result from `r_i`. This is the conditional expected value of `R_i^{t+1}` given the indexed state and action. P1 uses it in the following period's resource balance, and D1 uses it in the current period's inequality.

These coefficients are determined entirely by the fixed inputs and enumerated states and actions. They are not decision variables and must not be independently randomized. No sampled demand trajectory, scenario tree, or extra cross-period independence assumption is needed. The expected next-period resource coefficients are nonnegative under the stated action and probability rules, but an upper bound of `c_i` is not universally justified for signed `A`.

## Affine approximation and decision variables

### Value-function interpretation

`v_t(\vec r)` denotes the expected cost-to-go over the remaining sales periods, beginning at state `\vec r` in period `t`. In this revenue-management setting it represents the remaining revenue value. The terminal value `v_{\tau+1}(\vec r)` is fixed at zero for every state.

The affine approximation, identified as equation (14), represents the period's value by taking the offset `\theta_t` and adding, over all resources `i`, the contribution obtained by multiplying `V_{t,i}` by `r_i`. This is an approximation of the dynamic value function, not a separate equality constraint requiring additional value-function variables.

The resource basis function `\phi_i(\vec r)` returns `r_i` for each resource `i`, and the constant basis function `\phi_0(\vec r)` returns one. These functions are evaluated directly.

### P1 variables

`X_{t,\vec r,\vec u}` is a continuous period-state-action mass for every sales period `t`, every state `\vec r` in `\mathscr R_t`, and every action `\vec u` in `\mathscr U_{\vec r}`. The collection is denoted by `X`. These are the only P1 decision variables.

Each variable has a lower bound of zero and no separately imposed finite upper bound. Periodwise normalization implies that each individual mass cannot exceed one, so an additional upper-bound constraint is unnecessary.

### D1 variables and fixed terminal data

`\theta_t` is a continuous affine offset for each sales period. `V_{t,i}` is a continuous marginal resource-value coefficient for every sales period and every resource. Both variable families are unrestricted real variables: neither has a sign restriction or a temporal monotonicity restriction. They are optimized coefficients, not fixed input prices, and belong only to D1.

The terminal offset `\theta_{\tau+1}` is fixed at zero. Every terminal resource coefficient `V_{\tau+1,i}` is also fixed at zero. They are data, not optimized terminal variables.

Neither `v_t(\vec r)`, the random next state, nor the objective-value name `z_{\mathrm{P1}}` requires an additional decision variable.

## Objectives

### P1 objective — equation (18)

P1 maximizes approximate total expected revenue over the sales horizon. For every period `t`, every state `\vec r` in `\mathscr R_t`, and every action `\vec u` in `\mathscr U_{\vec r}`, multiply `X_{t,\vec r,\vec u}` by its one-period expected revenue coefficient. Add these contributions across all such indices. Within each coefficient, all classes `j` contribute through `p_{t,j}`, `f_j`, and `u_j` as described above.

`z_{\mathrm{P1}}` denotes the optimal P1 objective value. The objective weights the expected immediate reward at each indexed state-action pair by its optimized period mass.

### D1 objective — equation (16)

D1 minimizes the affine value assigned to the initial state. Begin with `\theta_1`; for every resource `i` from one through `m`, multiply `V_{1,i}` by `c_i` and add that contribution. This uses only D1's variables and the initial capacities.

P1 and D1 must be optimized separately. Their objectives are not combined, and their constraints do not define one joint feasible set.

## Constraint families

### P1 initial resource balances

For each resource `i`, take every state in `\mathscr R_1` and every admissible action at that state. Multiply its resource coordinate `r_i` by `X_{1,\vec r,\vec u}` and add all resulting contributions. Require this total to equal `c_i`.

This is the period-one portion of equation (19). It fixes the initial expected resource quantity for every resource. It is retained even though the singleton initial state set and periodwise normalization make it redundant.

### P1 subsequent resource balances

For every resource `i` and every period `t` from period two through `\tau`, calculate the current expected resource quantity by multiplying `r_i` by `X_{t,\vec r,\vec u}` and adding over all current states in `\mathscr R_t` and their admissible actions.

Require that quantity to equal the total expected remaining resource carried forward from the preceding period. To calculate the latter, visit every state in `\mathscr R_{t-1}` and its admissible actions, multiply the preceding period's expected next-resource coefficient for resource `i` by `X_{t-1,\vec r,\vec u}`, and add the contributions. That coefficient uses `p_{t-1,j}`, `a_{i,j}`, and `u_j` across all classes, not the current-period arrival probabilities.

This is the later-period portion of equation (19). It balances expected resource quantities, not complete state distributions. There are no constraints in this family when the horizon consists of only one sales period.

### P1 periodwise normalization

For each sales period `t`, add `X_{t,\vec r,\vec u}` over every state in `\mathscr R_t` and every admissible action in `\mathscr U_{\vec r}`. Require the total to equal one.

This is equation (21), which supplies unit mass separately in every period. It replaces the superseded flow-normalization equations (20); those equations are not additionally imposed.

### P1 nonnegativity

For every sales period `t`, every state `\vec r` in `\mathscr R_t`, and every action `\vec u` in `\mathscr U_{\vec r}`, require `X_{t,\vec r,\vec u}` to be nonnegative. These are continuous-variable lower bounds rather than additional equality or inequality matrix rows.

Together with periodwise normalization, these bounds permit the masses to be interpreted as period-specific state-action probabilities.

### D1 affine Bellman inequalities

For every sales period `t`, every state `\vec r` in `\mathscr R_t`, and every action `\vec u` in `\mathscr U_{\vec r}`, construct the current affine value by taking `\theta_t` and adding the contributions of `V_{t,i}` multiplied by `r_i` over all resources `i`.

Construct the expected next-period affine value by taking `\theta_{t+1}` and adding, over every resource `i`, `V_{t+1,i}` multiplied by the expected next-period resource coefficient for that resource and the same period-state-action index. Subtract this expected next-period affine value from the current affine value. Require the resulting difference to be at least the one-period expected revenue coefficient, which uses `p_{t,j}`, `f_j`, and `u_j` across all classes.

This is equation (17). It requires the current affine value to cover immediate expected revenue and the expected continuation value for every enumerated action. In the last sales period, use the fixed zero terminal offset and resource coefficients, so the continuation contribution is zero.

The conditional-expectation form and the expanded coefficient form describe this same family. They are not two separate sets of restrictions.

## Interpretation and reconstruction boundaries

P1 preserves only periodwise total mass and expected resource balances. It does not impose full state-distribution flow conservation. Consequently, a feasible or optimal `X` need not define an implementable randomized policy: its support may fail to provide an action at every attainable state.

To reconstruct the complete models, enumerate the full specified state and action sets, derive their revenue and expected-resource coefficients, and build P1 using only its masses and four listed constraint families. Build D1 separately using only its unrestricted nonterminal affine coefficients, fixed terminal data, and Bellman inequalities.

Do not remove the initial resource balances, filter unreachable states, discard zero-probability actions, merge identical indexed columns, or replace classwise action feasibility by simultaneous aggregate feasibility. Experimental network structures, synthetic instance tiers, computational budgets, verification witnesses, and numerical tolerances do not add constraints to these optimization models.
