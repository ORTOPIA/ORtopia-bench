# Full-horizon parameterized convex program (PCP)

## Scenario and scope

A decision maker allocates several limited resources over a finite planning horizon. Each period offers an action-dependent reward and consumes resources from shared budgets. Period-specific parameters describe the environment affecting reward and consumption. Applications include resource allocation and network revenue management under changing conditions.

The selected formulation is the complete realized-data, full-horizon program. It jointly chooses every period’s action using the supplied realized parameter sequence. It serves as an offline benchmark for an online setting in which the current parameter is observed before the current action is chosen. Online information restrictions, policy decisions, regret measures, expected-value relaxations, dual problems, and algorithmic updates introduce no constraints into this formulation.

## Sets and indices

- Periods are indexed by `t`, ranging over every integer from one through `T`.
- Budgets are indexed by `i`, ranging over every integer from one through `m`.
- Action coordinate positions range from one through `k`. This coordinate set is empty when `k` is zero.
- Parameter coordinate positions range from one through `l`. This coordinate set is empty when `l` is zero.
- `\mathcal{X}` is the common action set in the real space with `k` coordinates. It is compact and convex and contains the zero vector `\boldsymbol{0}`. Its complete geometry defines admissible actions.
- `\Theta` is the parameter space in the real space with `l` coordinates. It contains every realized parameter vector. Distinct retained parameters must be distinguishable under `\rho`. Compactness, convexity, and finite support are not general requirements for this space.
- `\mathcal{F}(\mathcal{X})`, also denoted `\mathcal{F}`, contains all continuous, concave, real-valued functions on `\mathcal{X}`.
- `\mathcal{G}(\mathcal{X})`, also denoted `\mathcal{G}`, contains all continuous, convex, real-valued functions on `\mathcal{X}`.
- `\mathcal{B}_{\Theta}` is the smallest sigma-algebra containing every subset of `\Theta` that is open under `\rho`. It supplies the measurable sets for the period probability laws.

The additional standing assumptions below restrict the selected reward and consumption functions; they do not redefine the entire classes `\mathcal{F}` and `\mathcal{G}`.

## Fixed parameters and functions

**Dimensions and horizon.** `T` is the number of periods, `m` is the number of budgets, `k` is the action dimension, and `l` is the parameter dimension. The supplied instance convention takes `T` and `m` to be finite positive integers and `k` and `l` to be finite nonnegative integers. No particular numerical dimensions or relationship among these dimensions is prescribed.

**Capacities.** For each budget `i`, `c_i` is its initial capacity and the upper limit on its total horizon consumption. Capacities are finite real data. The model does not impose a sign restriction on supplied capacities or a scaling relationship between capacities and `T`. A negative capacity can therefore describe an infeasible instance.

**Realized parameters.** For every period `t`, `\boldsymbol{\theta}_t` is a fixed vector with `l` coordinates belonging to `\Theta`. It determines that period’s reward and consumption functions and is not a decision variable. The symbols `\boldsymbol{\theta}` and `\boldsymbol{\theta}'` denote generic parameters in `\Theta`; `\boldsymbol{x}` denotes a generic action in `\mathcal{X}`.

**Reward.** `f` is the known scalar reward function of an action and a parameter. For each period `t`, `f_t` is obtained by fixing the parameter of `f` to `\boldsymbol{\theta}_t`. This period function belongs to `\mathcal{F}(\mathcal{X})`.

**Consumption.** For each budget `i`, `g_i` is the known scalar consumption function of an action and a parameter. `\boldsymbol{g}` collects the `m` consumption components in budget order, giving a real vector with `m` coordinates for each action in `\mathcal{X}` and each fixed parameter. For every budget `i` and period `t`, `g_{it}` has the values of `g_i` with the parameter fixed to `\boldsymbol{\theta}_t` and belongs to `\mathcal{G}(\mathcal{X})` on the action domain. `\boldsymbol{g}_t` collects these realized period components in budget order.

The functions `f` and `\boldsymbol{g}` are known in advance and are deterministic once the action and parameter are specified. No additional conditional randomness in reward or consumption is included.

**Uniform bound witness.** `q` is one finite positive constant satisfying Assumption 1(c) uniformly across actions, parameters, and budgets. The input-validation contract supplies its value as a witness. Its numerical value does not enter the objective or either decision constraint family, and it need not be the smallest possible witness.

**Period laws.** For each period `t`, `\mathcal{P}_t` is the probability measure governing `\boldsymbol{\theta}_t` on `\Theta` with sigma-algebra `\mathcal{B}_{\Theta}`. These laws describe the stochastic setting. Exact knowledge or explicit input of the laws is unnecessary for the realized-data optimization problem.

### Derived metric and parameter representatives

For any two parameters `\boldsymbol{\theta}` and `\boldsymbol{\theta}'` in `\Theta`, construct `\rho` as follows. At a common action `\boldsymbol{x}`, evaluate `f` and every `g_i` under each parameter. Take the absolute difference between the two reward values and between the two values of each consumption component. Select the largest of these component differences, then take its supremum over every action in `\mathcal{X}`. This uses the supremum norm of the combined reward and consumption vector.

The metric is determined by the action set and the reward and consumption functions. Its values lie between zero and two, inclusive. Every pair of distinct retained parameters must have strictly positive distance, so the parameter space retains representatives that induce distinguishable functions on the action domain. The metric defines `\mathcal{B}_{\Theta}`; it adds no objective term or decision constraint.

### Inherited notation

The inherited notation for `g_{it}` appears both with an action argument alone and with an additional parameter argument. Its values on `\mathcal{X}` are those of `g_i` at the realized period parameter. The inherited domain notation for `\boldsymbol{g}_t` refers to the entire real space with `k` coordinates, although its component function classes are defined on `\mathcal{X}`. The selected `\boldsymbol{g}` uses `\mathcal{X}` as its action domain. No extension outside that set is supplied or required here.

## Standing input assumptions

These assumptions restrict the supplied sets, functions, and stochastic inputs. They are separate from the two decision constraint families. Every universal function condition applies throughout `\mathcal{X}` and `\Theta`, including unrealized parameters.

### Assumption 1(a): Bounded reward

For every action `\boldsymbol{x}` in `\mathcal{X}` and parameter `\boldsymbol{\theta}` in `\Theta`, the absolute value of the reward given by `f` is at most one. Thus negative rewards are allowed, with all reward values between negative one and one, inclusive.

### Assumption 1(b): Bounded consumption and zero action

For every budget `i` from one through `m`, every action in `\mathcal{X}`, and every parameter in `\Theta`, the value of `g_i` lies between zero and one, inclusive. The zero vector `\boldsymbol{0}` belongs to `\mathcal{X}`, and every `g_i` evaluates to zero at that action for every parameter. The zero action therefore consumes none of the budgets.

### Assumption 1(c): Uniform positive-consumption reward bound

The same positive constant `q` applies to every action, every parameter, and every budget `i`. Whenever the value of `g_i` is strictly positive, the corresponding reward from `f` cannot exceed that consumption multiplied by `q`. This condition limits reward relative to each positively consumed budget individually. When the indicated consumption is zero, this implication imposes no reward restriction. No division-by-zero convention or zero-action reward normalization is introduced.

### Assumption 1(d): Period input laws and independence

For every period `t` from one through `T`, `\boldsymbol{\theta}_t` follows `\mathcal{P}_t`. The retained independence wording refers to the distributions themselves; the accompanying stochastic-input description specifies independent draws of full parameter vectors across periods. Period laws may differ. Components within a period, including the induced reward and consumption components, may be dependent. This stochastic description adds no decision constraint to the realized full-horizon program.

### Assumption 1(e): Concavity and convexity

For every parameter in `\Theta`, `f` is concave as a function of the action over `\mathcal{X}`. For that same parameter and every budget `i`, `g_i` is convex as a function of the action over `\mathcal{X}`. The inherited function classes additionally require continuity on this action domain. Together with the convex action set, these properties give the program its continuous convex optimization structure.

## Decision variables

For each period `t` from one through `T`, choose `\boldsymbol{x}_t`, a continuous action vector with `k` coordinates. All these vectors are optimized jointly. Coordinate bounds and signs are determined entirely by `\mathcal{X}`; there are no separate coordinate bounds, integrality requirements, probability-simplex requirements, or requirements that different periods use the same action.

## Objective

Maximize total realized reward over the complete horizon. For each period `t` from one through `T`, evaluate `f` using the chosen action `\boldsymbol{x}_t` and the fixed parameter `\boldsymbol{\theta}_t`. Add those period rewards and maximize the resulting total. Each period contributes once, without an additional weight or discount factor. The supplied realization determines the objective values.

## Decision constraints

### Cumulative budget capacities

For each budget `i` from one through `m`, evaluate `g_i` at `\boldsymbol{x}_t` and `\boldsymbol{\theta}_t` for every period `t` from one through `T`. Add these consumption values over the entire horizon. Their total must not exceed that budget’s initial capacity `c_i`. This family contains one constraint per budget and couples the period decisions through their use of the same limited resource.

### Admissible period actions

For each period `t` from one through `T`, require `\boldsymbol{x}_t` to belong to the common action set `\mathcal{X}`. Every condition defining that set applies to the period’s entire action vector. This family contains one action-membership requirement per period and preserves the complete supplied domain geometry.

## Exact input representation and mathematical consequences

The general formulation permits abstract compact convex action sets and general continuous functions satisfying the stated conditions. The optional executable input profile represents functions by rational polynomials and domains by exact Boolean combinations of polynomial conditions. Finite decimal data have exact rational meanings in that profile. Such representations describe an admissible input family; they do not narrow the general model or authorize approximating an unsupported domain or function. Validation conditions apply to the entire described domains, rather than only sampled actions or realized parameters.

Optional explicitly supplied finite atomic laws use distinct full parameter vectors in `\Theta` and strictly positive rational probabilities totaling one. When an instance claims generation from such a law, its realized period parameter must be one of that law’s positive-probability atoms. These optional laws do not impose finite support on the general model and may encode dependence within each parameter vector.

The standing assumptions imply that any negative `c_i` makes the problem infeasible. Conversely, when all capacities are nonnegative, choosing `\boldsymbol{0}` in every period is feasible. The reward of this choice is the total of the actual zero-action rewards and need not be zero. Every admissible total reward lies between negative `T` and positive `T`; whenever the problem is feasible, continuity and compactness ensure that a maximum is attained. These are mathematical consequences of the formulation, not reports of a numerical validation or solver run.
