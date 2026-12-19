# Halfin–Whitt diffusion control for multiclass scheduling

## Scenario

A call center has one pool of identical servers, each able to serve every customer class. Customers within a class enter service in arrival order. Service can be interrupted and resumed without penalty or loss of efficiency. When all servers are busy, choosing which class waits affects both the cost of waiting and the risk of abandonment.

In the Halfin–Whitt regime, offered workload and server capacity grow together, with traffic intensity approaching one. The scheduling problem uses a formal diffusion approximation to this finite queue. Its state records each class’s centered population, including customers waiting and in service. Its action records the centered number in service. To obtain either coordinate from a finite queue, subtract the class’s nominal allocation and divide the difference by the square root of the server count. Subtracting the action coordinate from the state coordinate therefore gives the scaled number waiting.

## Sets and indices

- The positive integer `m` is the number of classes. Indices `i` and `j` range over the class set `\{1,\ldots,m\}`. Class vectors use this order.
- `\mathbb R^m` is the full space of real state vectors and the ambient space for allocations. Centered coordinates can be negative. Time `t` ranges continuously over `[0,\infty)`.
- `\mathbb U(x)` is the set of allocations satisfying componentwise feasibility and nonidling balance at state `x`. It is nonempty and compact at each fixed state. Across the full state space, feasible allocations have no uniform bound.
- `\Pi` is the set of measurable stationary Markov policies that choose an action in `\mathbb U(x)` at every state `x`.
- `\mathscr C^2` is the solution class for the value function. Its members are nonnegative, twice continuously differentiable functions on `\mathbb R^m`. Each function is bounded above at every state by a single finite constant times one plus the norm of that state.

## Parameters

### Queue and cost data

- `\lambda_i` is the finite, strictly positive reference arrival rate for class `i`. The class arrival streams are independent Poisson processes. `\mu_i` is the finite, strictly positive class service rate. Service times are exponential with mean equal to the reciprocal of `\mu_i`.
- `\gamma_i` is the finite, nonnegative abandonment rate per waiting customer of class `i`. For a positive rate, patience is exponential with mean equal to the reciprocal of `\gamma_i` and is measured in accumulated waiting time. A zero rate permits the class to wait without abandonment. All classes may have zero abandonment rates. Service times and patience are independent of each other, across customers, and of arrivals.
- `h_i` is the finite, nonnegative cost per waiting class customer per unit time. `p_i` is the finite, strictly positive penalty per class abandonment. To obtain `c_i`, add to `h_i` the expected abandonment cost per waiting customer per unit time, found by multiplying `\gamma_i` by `p_i`. Each `c_i` must be strictly positive. In particular, a class with zero abandonment rate must have positive holding cost. The vector `c` collects these effective waiting-cost coefficients.
- `z` is the vector of workload shares. To obtain `z_i`, divide `\lambda_i` by `\mu_i` to find the offered workload of class `i`, then divide that workload by the total offered workload over all classes. The shares are strictly positive and sum to one. A common positive rescaling of all arrival rates preserves them.
- `\theta` is the common excess-capacity parameter. The diffusion permits any finite real value. A negative value denotes a capacity shortfall. `\alpha` is the finite, strictly positive continuous discount rate.
- `x` is the supplied initial state, with one finite real coordinate `x_i` per class. In definitions that apply at every state, `x` ranges over all of `\mathbb R^m`. The vector `e` has one entry per class, all equal to one. Taking a scalar product with `e` adds the coordinates of a vector.

### Finite-system calibration

When calibrating to a particular queue, `N` is its positive integer server count and `\rho` is its traffic intensity. Compute `\rho` by dividing the total offered workload used to construct `z` by `N`. Compute `\theta` by subtracting `\rho` from one and multiplying the result by the square root of `N`. The nominal allocation to class `i` is its share `z_i` of the server count.

Within a heavy-traffic family, `z`, the service rates and `\theta` stay fixed. Obtain `\rho^N` by subtracting from one the ratio of `\theta` to the square root of `N`. To obtain `\lambda_i^N`, subtract `\theta` times the square root of `N` from `N`, then multiply the result by `z_i` and `\mu_i`. A finite member has positive arrival rates precisely when `\theta` is smaller than the square root of its server count. Centering these arrivals gives a class drift contribution equal to the negative of the product of `\theta`, `z_i` and `\mu_i`. The defining diffusion drift has the intercept specified under **Controlled diffusion dynamics** below.

### Stochastic inputs

- `\sigma_i^2` is the class variance per unit time. It is twice the product of `\mu_i` and `z_i`. The Brownian coefficient `\sigma_i` can be either signed square root of this variance. Both signs induce the same controlled path law. The Brownian multiplier `\Sigma` has these coefficients on its diagonal and zeros elsewhere. The infinitesimal covariance `\Sigma^2` has the class variances on its diagonal and zeros elsewhere. It is positive definite and independent of time, state and action.
- The reference probability space has sample space `\Omega`, sigma field `\mathcal F`, filtration `\{\mathcal F_t\}` and probability measure `\mathbb P`. It is complete, and the filtration satisfies the usual conditions. `W(t)` is an adapted standard Brownian motion with `m` independent coordinates, continuous paths and initial value zero. Increments over disjoint time intervals are independent. Each coordinate increment is Gaussian with mean zero and variance equal to the interval length. A concrete realization uses continuous paths starting at zero, Wiener measure, the completed coordinate sigma field and the usual augmentation of the natural filtration.

## Decision variables

The decision is the policy `\pi`, a function defined on the entire state space. At a generic state `x`, the real vector `u` is its allocation, with `u_i` giving the centered service allocation to class `i`. The policy may be discontinuous. Choosing it determines the state process `X(t)` and hence the allocations used along each path.

## Objective

For each initial state `x`, minimize expected total discounted waiting and abandonment cost. At each time `t`, evaluate the instantaneous expected cost rate `c(x,u)` at the current state `X(t)` and the allocation selected there by `\pi`. For every class `i`, subtract its allocation coordinate from its state coordinate and multiply the resulting scaled waiting population by `c_i`. Add these class costs to obtain the rate. The rate is nonnegative on every feasible state and allocation pair.

Multiply the rate at time `t` by an exponential discount factor that starts at one and decays continuously at rate `\alpha`. Integrate over the entire time domain `[0,\infty)`. The policy cost `\mathscr J(x,\pi)` is the expectation `\mathbb E_x^\pi` of this path integral under the controlled process started at `x`. The cost is defined as an extended nonnegative expectation. For each of these ten designs, a finite bound applies to every admissible scheduling policy. The value `V(x)` is the infimum of the policy costs over `\Pi`. It is finite and is attained by an admissible policy.

## Constraints

### Measurable stationary feedback

The policy `\pi` must be a measurable map from `\mathbb R^m` to `\mathbb R^m`. At every time it uses the same rule and takes the current full state as its input. This requirement and feasibility at every state define `\Pi`.

### Statewise policy evaluation

For every state `x` in `\mathbb R^m` and every class `i`, the allocation coordinate `u_i` is the policy output `\pi_i(x)`. Along a path, evaluating the policy at `X(t)` supplies the same allocation to the drift and the cost rate.

### Componentwise allocation feasibility

At every state `x` and for every class `i`, `u_i` may be at most `x_i`. The difference between `x_i` and `u_i` is the class’s scaled waiting population, so this upper bound ensures that each class has a nonnegative queue.

### Nonidling allocation balance

At every state `x`, use `e` to total the coordinates of `u` and, separately, those of `x`. The total allocation must equal the smaller of zero and the total centered population. If the total population is nonpositive, every `u_i` must equal `x_i`, and nobody waits. If the total is positive, the total centered allocation is zero and the entire excess population waits. This balance uses all available service capacity whenever a queue is present.

Thus total scaled waiting is the larger of zero and the total centered population. Each class’s nonnegative waiting population is at most this total. Subtracting total scaled waiting from `x_i` gives the pointwise lower bound on both `u_i` and `\pi_i(x)`.

### Controlled diffusion dynamics

For every `t` in `[0,\infty)`, the change in `X(t)` from its initial state is the time integral of the drift plus the Brownian increment over the same interval transformed by `\Sigma`. Evaluate the drift `b(x,u)` throughout the integral at the current state and its policy allocation. This process identity holds in the stochastic integral sense.

For each class `i`, start the drift coordinate `b_i(x,u)` with the negative of the product of `\theta` and `\mu_i`. Subtract `\gamma_i` times the class’s scaled waiting population, then subtract `\mu_i` times its centered allocation `u_i`. These terms specify how waiting and service affect the class population. Although the Brownian coordinates are independent, feedback can couple the class populations. For each initial state and admissible policy, the dynamics admit a continuous, adapted strong solution with a unique path law.

### Initial condition

At time zero, every coordinate of `X(0)` must equal the corresponding coordinate of the supplied vector `x`. This fixes the starting population deviations for the path law used in `\mathbb E_x^\pi`.

## Value and optimal allocation

The value function `V` is the unique solution in `\mathscr C^2` of the Hamilton–Jacobi–Bellman equation on the full state space, with no boundary conditions. Its gradient gives an attaining scheduling rule. At each state `x`, let `\delta_i(x)` denote the class coordinate of that gradient. For each class, subtract `\gamma_i` from `\mu_i`, multiply the difference by `\delta_i(x)`, and add `c_i`. Choose `i^*(x)` as the largest class index attaining the smallest resulting number. The optimal policy `\pi^*` assigns all scaled waiting to this class. Its allocation is its state coordinate less total scaled waiting. Every other class receives an allocation equal to its state coordinate.

## Finite queue scheduling

Separately evaluate the physical queue for integer populations. At every population state assign integer numbers in service by class, never exceed class population, and keep all available servers working whenever there are waiting customers. Arrivals are independent Poisson streams; completions and abandonments occur at their individual rates times the respective numbers in service and waiting. Service can be interrupted and resumed, with FIFO within each class. Minimize expected infinite-horizon discounted waiting and abandonment cost in physical units. Bound the contribution of the initial holding time under every stationary Markov policy. Bound the complete cost of a feasible increasing-class priority policy using a nonnegative linear function of each class population whose discounted drift dominates the cost for all actions. The physical value function and bounds accept any nonnegative integer initial population. Report the supplied pre-event population as an explicitly separate benchmark start. Also check the exact inverse of the diffusion centering; report a same-start physical case only when every coordinate is a nonnegative integer. Retain both source models and the distinction between their path laws.

## The ten published instances

The primary reference evaluates the full-state continuous diffusion of (16)–(20) under a feedback allocation over the infinite discounted horizon. The finite queue above has its own initial population and units. The large finite grid approximates the diffusion; a value obtained before an exit or after switching to a continuous terminal bound must be interpreted under that numerical boundary rule.

The reference feedback puts all positive waiting mass in the selected class. The record establishes optimality in five cases and feasibility in five. Small_02 has a closed-form value and a numerical enclosure; the other nine report the policy cost as an interval.
