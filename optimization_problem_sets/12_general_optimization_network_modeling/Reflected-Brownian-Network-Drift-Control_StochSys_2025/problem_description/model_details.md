# Discounted feed-forward RBM input control with linear costs

## Scenario and decision

A network manager controls admissions to a feed-forward queueing network. Regular jobs enter only buffer zero and must be admitted. Every buffer can also receive a thin stream of external arrivals whose admission the manager can regulate. If downstream buffers are present, jobs completing service at buffer zero are routed to one of them according to fixed probabilities. Jobs leave after downstream service. In the one-buffer case, jobs leave after service at buffer zero. Routing and service capacity are fixed data.

The model represents congestion in continuous time by a controlled reflected Brownian motion. The manager chooses one measurable stationary Markov policy `u` for the infinite horizon. At each time the policy observes the full current buffer state and selects a real action for every buffer. The same map applies throughout the horizon, and its decisions are non-anticipating. The manager minimizes expected discounted holding and action costs from the prescribed initial state.

## Sets and indices

- `K` is the nonnegative integer number of downstream buffers. The dimension `d` is the total number of buffers, one more than `K`.
- Buffer indices `k` and `\ell` run from zero through `K`. Downstream indices run from one through `K` and are absent when `K` is zero. Full vectors and matrices use ascending buffer order. The downstream routing vector starts at buffer one.
- Elapsed time `t` ranges continuously from zero onward. In a time accumulation ending at `t`, the time index `s` ranges from zero through `t`.
- `\mathbb R_+^d` is the closed state orthant, consisting of finite real vectors with `d` nonnegative coordinates. The boundary face `S_k` consists of states in this orthant whose buffer `k` coordinate is zero. In the one-buffer case, `S_0` contains only the origin.
- `\Theta` is the Cartesian product of the closed coordinate intervals between `\underline\theta_k` and `\overline\theta_k` over all buffers. Every combination of coordinates from their respective intervals belongs to the box, including the endpoints.
- `\mathcal U` is the set of all measurable maps from `\mathbb R_+^d` into `\Theta`.

## Parameters and derived data

### Initial state, routing, and service data

- `z` is the prescribed initial state in `\mathbb R_+^d`. The same symbol denotes a generic state when used as a function argument, with `z_k` its coordinate at buffer `k`.
- `p` is the routing vector when downstream buffers exist. For each downstream buffer `k`, `p_k` is the probability that a job completing service at buffer zero goes to that buffer. Each probability is strictly positive and their total is one. With one downstream buffer, its probability is one. The one-buffer network has no routing vector.
- `\mu_0` is the baseline service rate at buffer zero. It is strictly positive, as required by the positive buffer-zero variance constructed from this rate and the nonnegative variability inputs.
- For every buffer `k`, `\eta_k` is the nonnegative thin-stream rate parameter, and `\beta_k` is the nonnegative heavy-traffic service correction. Each collection has `d` entries.
- `a^2` is the nonnegative squared coefficient of variation of regular interarrival times. For every buffer `k`, `s_k^2` is the nonnegative squared coefficient of variation of its service times. The supplied values are already squared.

### Action endpoints

At buffer zero, the upper endpoint `\overline\theta_0` is the service correction `\beta_0`. At each downstream buffer `k`, the upper endpoint `\overline\theta_k` is its service correction `\beta_k` reduced by the buffer-zero correction `\beta_0` weighted by the routing probability `p_k`. At every buffer `k`, obtain the lower endpoint `\underline\theta_k` by subtracting `\eta_k` from the upper endpoint. Apply only the buffer-zero construction in the one-buffer case.

These ordered endpoints correspond respectively to full thin-stream admission at the lower endpoint and full shutoff at the upper endpoint. The width is `\eta_k`. When it is zero, the interval contains a single action. The action coordinates and their endpoints may be signed. If all intervals are singletons, the policy is forced at every state.

### Reflection data

The reflection matrix `R` has `d` rows and `d` columns. Put one on every diagonal entry. For each downstream buffer `k`, put the negative of `p_k` in row `k` and column zero. All other off-diagonal entries are zero. When `K` is zero, the sole entry is one. For every buffer `k`, column `k` is the direction of the push on `S_k`.

Construct `Q` by subtracting `R` from the `d`-dimensional identity `I`. Its only potentially nonzero entries are the routing probabilities in the downstream rows of column zero. All entries are nonnegative, and its spectral radius `\rho(Q)` is zero and hence strictly below one. Indeed, row zero is all zero and every potentially nonzero entry is in column zero, so squaring `Q` gives the zero matrix. The one-buffer complement is the one-entry zero matrix.

### Brownian covariance and driver

The per-unit-time covariance matrix `A` has `d` rows and `d` columns. Construct its entries as follows.

- For `A_{00}`, add the buffer-zero service variability `s_0^2` and the regular interarrival variability `a^2`, then multiply the total by `\mu_0`.
- For each downstream `k`, both `A_{0k}` and `A_{k0}` are the negative of the product of `\mu_0`, `p_k`, and `s_0^2`.
- For each downstream `k`, construct `A_{kk}` by adding three contributions and multiplying the total by `\mu_0`. The first contribution is `p_k` times its complement to one. The second is the square of `p_k` times `s_0^2`. The third is `p_k` times `s_k^2`.
- For distinct downstream indices `k` and `\ell`, construct `A_{k\ell}` by reducing `s_0^2` by one and multiplying the result by `\mu_0` and both routing probabilities `p_k` and `p_\ell`.

Only `A_{00}` is present in the one-buffer case. The constructed `A` must be symmetric and positive definite, meaning its quadratic form is strictly positive on every nonzero real vector. In the one-buffer case, this requires a strictly positive sole entry. Positive definiteness is a requirement on the input data.

`W` is the exogenous `d`-dimensional Brownian motion. It starts at the zero vector, has continuous paths and zero drift, and has independent increments on disjoint time intervals. For any earlier time `s` and later time `t`, its increment is centered Gaussian with covariance given by `A` multiplied by the length of the interval. The full covariance governs the dependence across buffers.

### Cost data

- `h` and `c` are finite nonnegative coefficient vectors with one entry per buffer. Their entries `h_k` and `c_k` are the holding and linear action cost coefficients, respectively.
- `c(z,\theta)` is the running cost rate at an admissible state `z` and action `\theta`. For every buffer `k`, multiply the state coordinate by `h_k` and the action coordinate by `c_k`. Add both contributions across all buffers. This continuous rate may be signed. Uniformly over `\Theta`, its absolute value is bounded by a positive constant `\alpha_2` times one plus the Euclidean norm of `z` raised to a positive power `\beta_2`. Linearity and bounded action intervals give such a bound with power one.
- `\kappa` is the fixed boundary penalty vector with zero in every buffer coordinate. `r` is the fixed, strictly positive discount rate.

## Decision variable and induced processes

`u` is the function-valued decision. For every state `z` in `\mathbb R_+^d` and buffer `k`, its real output coordinate `u_k(z)` can take any value from `\underline\theta_k` through `\overline\theta_k`, inclusive. Measurability applies to the map on the entire state space.

Given `u`, `\theta(t)` is the action at time `t`, `Z^u` is the controlled buffer-state process, and `Y^u` is the regulator process. Its coordinate `Y_k^u` accumulates the push in the direction associated with face `S_k`. The action, state, and regulator all have `d` coordinates and obey the rules below.

## Objective

For each admissible `u` and each nonnegative time `t`, `C^u(t)` accumulates the running rate `c(z,\theta)` from time zero through `t`, evaluated along `Z^u` and its policy actions. The boundary term in this cumulative cost weights each `Y_k^u` by `\kappa_k` and totals the contributions across all buffers. It is zero here.

The policy value `V^u(z)` is the expectation `\mathbb E_z` of the discounted increments of `C^u` over the entire continuous horizon. The expectation is taken under the controlled process initialized at `z`. At each time `t`, the discount weight is the natural exponential of the negative product of `r` and `t`. Thus on each trajectory, the holding and action cost rates across all buffers are discounted and accumulated from time zero to infinity, and the resulting total is averaged over trajectories. All costs arise from this running accumulation. For each given initial state `z`, the manager minimizes `V^u(z)` over `u` in `\mathcal U`, obtaining the value `V(z)`.

## Constraints

### Policy domain

The single decision map `u` belongs to `\mathcal U`. It must be measurable on `\mathbb R_+^d` and return a vector in `\Theta` at every state, including boundary states. This places each output coordinate between its inclusive endpoints and makes the full current state the input to the same stationary rule throughout time.

### State-feedback action

For every nonnegative time `t`, `\theta(t)` is the action returned by `u` evaluated at `Z^u(t)`. All buffer coordinates are selected from this full current state, with no anticipation of future Brownian increments.

### Controlled reflected dynamics

At every nonnegative time `t`, and for every buffer `k`, start from `z_k`, add the Brownian displacement at time `t`, subtract the cumulative action in that coordinate from time zero through `t`, and add the reflection adjustment. This defines the coordinate of `Z^u(t)`. The accumulated action uses `\theta(s)` at each integration time `s`, so the controlled drift in each coordinate is the negative of the corresponding action.

The reflection adjustment is obtained by applying `R` to `Y^u(t)`. At buffer zero, it is the accumulated regulator `Y_0^u(t)`. At each downstream buffer `k`, it is the local regulator `Y_k^u(t)` reduced by `Y_0^u(t)` weighted by `p_k`. In the one-buffer case, only the buffer-zero rule applies.

### State initialization

At time zero, each coordinate of `Z^u` equals its prescribed coordinate in `z`. The zero starting values of `W` and `Y^u`, together with the zero length of the initial action accumulation, give this initialization in the dynamics.

### State orthant

At every nonnegative time `t`, `Z^u(t)` belongs to `\mathbb R_+^d`. Every buffer coordinate must remain nonnegative, and zero is allowed in any combination of coordinates.

### Regulator initialization

For every buffer `k`, `Y_k^u` starts at zero at time zero. Its subsequent value records only push accumulated from the start of the horizon.

### Regulator continuity

For every buffer `k`, `Y_k^u` is a real-valued continuous function on the entire nonnegative time axis. The cumulative push has no jumps.

### Regulator monotonicity

For every buffer `k` and every pair of finite nonnegative times with `s` no later than `t`, the regulator at `s` is at most the regulator at `t`. Together with initialization, this makes each regulator nonnegative and ensures that accumulated push cannot be undone.

### Boundary support of regulator increments

For every buffer `k` and every nonnegative time `t`, the increment measure of `Y_k^u` assigns zero mass to times from zero through `t` when the corresponding state coordinate of `Z^u` is strictly positive. Increments are permitted only when `Z^u` lies on `S_k`. If several coordinates are zero at once, the same support rule applies separately to each regulator.

The feed-forward structure gives a pathwise reading of these rules. At buffer zero, the regulator is the running supremum of the shortfall below zero of the input before reflection, taking the shortfall as zero whenever that input is nonnegative. For each downstream buffer, first reduce its input before reflection by the buffer-zero regulator weighted by its routing probability. Its own regulator is the running supremum of the shortfall of this adjusted input, with the same zero convention. These rules and the bounded action box bound expected buffer levels by a constant plus terms proportional to elapsed time and its square root, uniformly over admissible policies for each fixed initial state. The positive discount rate consequently gives a finite expected discounted cost.

## Queueing interpretation of the diffusion data

Under the heavy-traffic scaling, `\lambda` is the regular arrival rate parameter and equals `\mu_0`. Each downstream baseline service rate `\mu_k` is `\mu_0` weighted by `p_k`. For a positive integer scale `n`, `\lambda^n` is `n` times `\lambda`. For each buffer `k`, the thin arrival rate `\eta_k^n` is the square root of `n` times `\eta_k`, and the service rate `\mu_k^n` adds the square root of `n` times `\beta_k` to `n` times `\mu_k`. These scales describe the queueing systems underlying the diffusion data.

At each buffer `k` and time `t`, the thin-stream shutoff fraction `\delta_k(t)` ranges from zero to one, inclusive. The action coordinate `\theta_k(t)` is the lower endpoint `\underline\theta_k` increased by `\eta_k` times that fraction. When `\eta_k` is positive, the fraction is the amount by which the action exceeds the lower endpoint divided by `\eta_k`. When `\eta_k` is zero, every fraction yields the same action. The cumulative shutoff time `\Delta_k(t)` is the time integral of that fraction from zero through `t`. The diffusion-limit push denoted by `Y_k(t)` in the queueing interpretation is the cumulative idleness `I_k(t)` scaled by the baseline rate `\mu_k`.

For a given trajectory, the queueing cost proxy `\xi(t)` differs from `C^u(t)` by a policy-independent offset. At each buffer `k`, take `\eta_k` less the upper endpoint `\overline\theta_k` and weight the result by `c_k`. Total these terms over all buffers and multiply by elapsed time `t` to obtain the amount by which the proxy differs from the cumulative cost of the selected model.

## Conditional Hamilton–Jacobi–Bellman characterization

For a smooth test function `f`, `\mathcal L f(z)` is half the total, over all ordered buffer pairs `k` and `\ell`, of the second derivative of `f` in those coordinates at `z` weighted by the corresponding covariance entry `A_{k\ell}`. The operator `\mathcal D f(z)` gives the derivatives along the reflection directions. Its coordinate `\mathcal D_k f(z)` is the derivative along column `k` of `R`, obtained by taking that column's inner product with the gradient of `f`.

At every state `z` in the closed orthant `\mathbb R_+^d`, evaluate each action `\theta` in `\Theta` by forming its inner product with the gradient `\nabla V(z)` over all buffer coordinates and subtracting the running cost rate `c(z,\theta)`. Subtract the maximum of this action score from `\mathcal L V(z)`. The result equals `V(z)` multiplied by `r`. On each face `S_k`, the reflecting directional derivative `\mathcal D_k V(z)` equals the negative of `\kappa_k`, which is zero. At intersections, the boundary condition for every incident face applies.

Verification is conditional on a `C^2` solution on an open neighborhood of the closed orthant, with polynomial growth of the solution and its gradient. Under these hypotheses, a policy `u^*` can select an action maximizing the score at each state. For every buffer `k`, the stated selector chooses `\overline\theta_k` when the gradient coordinate is at least `c_k` and chooses `\underline\theta_k` when it is less than `c_k`. At equality the whole coordinate interval maximizes the score, and the selector chooses its upper endpoint. This endpoint rule characterizes a maximizing selection under the verification hypotheses. The admissible policy domain throughout is the full box-valued space `\mathcal U`.
