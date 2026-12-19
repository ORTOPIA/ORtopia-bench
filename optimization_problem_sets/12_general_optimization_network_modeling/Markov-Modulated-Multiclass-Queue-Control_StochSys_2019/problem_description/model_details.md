# Ergodic control of the limiting Markov-modulated multiclass diffusion

In the ten supplied environments, averaging the primitive rates against the invariant environment distribution gives one common service rate across classes and one common abandonment rate across classes. The unaveraged rates can differ. Total workload then has a control-independent drift with negative slopes on both sides of zero. Equal shares for all classes attain the optimal long-run cost among all admissible controls. The solution gives the exact integral and a numerical approximation of its value.

## Scenario and selected model

A many-server queue serves several customer classes in a common random environment. The environment changes arrival rates, service rates, and customer patience rates. Customers may abandon the queue when their patience expires. The system is critically loaded after averaging over the stationary environmental distribution; critical loading is not required separately in every environmental state.

The selected optimization problem controls the limiting diffusion and minimizes its expected long-run average congestion cost. A control specifies class shares of the diffusion-scale queue vector. The state represents centered and scaled customer populations, so its coordinates may be negative. The optimization retains the continuous infinite horizon and the complete class of admissible limiting controls.

## Sets, indices, and conventions

- `\mathcal I` is the set of customer classes and diffusion coordinates, consisting of the integers from one through `d`. The indices `i` and `j` range over this set.
- `\mathcal K` is the set of environmental states, consisting of the integers from one through `K`. The indices `k` and `l` range over this set.
- `\mathbb N` is the set of positive integers. The index `n` identifies a prelimit queueing system and is not an optimization dimension of the limiting problem.
- `\mathbb R_+` is the set of nonnegative real numbers, including zero. `\mathbb R_+^d` is the set of nonnegative real vectors with `d` coordinates, and `\mathbb R^d` is the set of all real vectors with `d` coordinates.
- `\mathbb U` is the action simplex: its elements have exactly `d` real, nonnegative coordinates whose sum is one. A generic action is denoted by `u`.
- `\mathfrak U` is the class of all admissible limiting-diffusion control processes, with the strong-solution interpretation and nonanticipativity requirements described below.
- The time indices `t`, `s`, and `r` are nonnegative real numbers. The symbol `T` denotes a positive averaging horizon that tends to infinity in the objective.
- `\mathcal N` is the collection of events having probability zero under the underlying probability measure `\mathbb P`. The completed joint control-and-noise history through time `s` is denoted by `\mathcal F_s` and is specified under Brownian nonanticipativity.

The symbol `e` denotes an all-ones vector, with `d` coordinates for state and action expressions and `K` coordinates for environmental normalization. Inner products and norms are Euclidean. The positive part of a scalar is the larger of that scalar and zero.

## Parameters and their construction

### Primitive data

The dimensions `d` and `K` are positive integers. The environmental acceleration exponent `\alpha` is a positive real number. The scaling exponent `\beta` is derived by taking the larger of one half and one minus half of `\alpha`; it is not chosen independently.

The matrix `Q` is the fixed environmental transition rate matrix, with `K` rows and `K` columns, under the row-generator convention. Its off-diagonal entries are nonnegative, and each diagonal entry is the negative of the sum of the other entries in its row. The directed graph of positive off-diagonal rates is strongly connected. When `K` is one, the single zero entry is allowed. No symmetry or reversibility condition is imposed.

The vector `\pi` is the unique stationary distribution determined by `Q`. Its component `\pi_k` is the stationary probability of environmental state `k`. Each component is strictly positive, and the balance and normalization conditions are stated below. Neither `Q` nor `\pi` is a control.

For every class `i` in `\mathcal I` and environmental state `k` in `\mathcal K`, the fixed limiting coefficients are:

- `\lambda_i(k)`, the strictly positive arrival-rate coefficient.
- `\mu_i(k)`, the strictly positive service rate.
- `\gamma_i(k)`, the strictly positive patience or abandonment rate.
- `\hat\lambda_i(k)`, the real arrival correction coefficient.
- `\hat\mu_i(k)`, the real service correction coefficient.

Each coefficient family has `d` rows and `K` columns. The two correction families may have either sign. All numerical inputs are finite, and the arrival and service data must jointly satisfy the averaged critical-load condition.

The initial state `x` is a fixed deterministic vector in `\mathbb R^d`. It has no nonnegativity, integrality, lattice, or finite-box restriction. The cost multiplier `c` is strictly positive. The cost exponent `m` is a real number at least one and need not be an integer.

### Stationary averages and drift coefficients

For each `i` in `\mathcal I`, form each stationary average by multiplying the relevant coefficient at environmental state `k` by `\pi_k` and adding over every `k` in `\mathcal K`. This rule defines `\lambda_i^\pi` from `\lambda_i(k)`, `\mu_i^\pi` from `\mu_i(k)`, `\gamma_i^\pi` from `\gamma_i(k)`, `\hat\lambda_i^\pi` from `\hat\lambda_i(k)`, and `\hat\mu_i^\pi` from `\hat\mu_i(k)`.

The first three averages are strictly positive. The two averaged corrections may have either sign. The load fraction `\rho_i` is obtained by dividing `\lambda_i^\pi` by `\mu_i^\pi`. Strict positivity of the service average ensures that this division has a nonzero denominator.

The vector `\ell` has `d` coordinates. For each class `i`, its coordinate `\ell_i` is the averaged arrival correction `\hat\lambda_i^\pi` minus the product of `\rho_i` and the averaged service correction `\hat\mu_i^\pi`. No sign restriction is imposed on this drift offset.

The matrix `M` has `d` rows and `d` columns. Its diagonal entry for class `i` is `\mu_i^\pi`, and every off-diagonal entry is zero. The matrix `\Gamma` has the same dimensions, has `\gamma_i^\pi` on the corresponding diagonal, and has zero off-diagonal entries.

### Queue vector and controlled drift

To evaluate the functions at a generic state `x` in `\mathbb R^d` and action `u` in `\mathbb U`, first add all state coordinates and take the positive part of that total. Multiply each coordinate of `u` by this single scalar to form the queue vector. This operation uses the positive part of the aggregate state, not separate positive parts of individual coordinates.

The drift function `b` returns a vector in `\mathbb R^d`. Start with `\ell`. Subtract the result of applying `M` to the difference between the state vector and the queue vector. Then subtract the result of applying `\Gamma` to the queue vector. Thus, for each class, the averaged service rate acts on the state coordinate minus its queue coordinate, while the averaged patience rate acts on its queue coordinate. In the controlled dynamics, these functions are evaluated using the current values of `\hat X` and `\hat U`.

### Environmental deviation and covariance coefficients

The matrix `\Pi` has `K` rows and `K` columns, and every row is the stationary probability vector `\pi`. Its entry in row `k` and column `l` is therefore `\pi_l`.

Construct `\Upsilon` by subtracting `Q` from `\Pi`, taking the inverse of the resulting matrix, and then subtracting `\Pi` from that inverse. Irreducibility and stationary normalization make the matrix being inverted nonsingular. The entry in row `k` and column `l` is denoted by `\Upsilon_{kl}`. These entries have no imposed sign or symmetry restriction.

The environmental coefficient matrix `\Theta` has `d` rows and `d` columns, with entry `\theta_{ij}` for each pair `i` and `j` in `\mathcal I`. Construct an entry as follows. For every `l` in `\mathcal K` and every `k` in `\mathcal K`, take the difference between `\lambda_i(k)` and the product of `\rho_i` with `\mu_i(k)`. Separately take the difference between `\lambda_j(l)` and the product of `\rho_j` with `\mu_j(l)`. Multiply these two differences by `\pi_k` and by `\Upsilon_{kl}`. Add the resulting terms over both environmental indices, then multiply the total by two. The ordering of the class indices, environmental indices, stationary weight, and deviation-matrix entry is part of the definition.

The matrix `\Lambda` is diagonal with `d` rows and `d` columns. Its diagonal entry for class `i` is the positive square root of twice `\lambda_i^\pi`; all off-diagonal entries are zero.

The Brownian covariance coefficient is specified as the transpose of `\sigma_\alpha` multiplied by `\sigma_\alpha`. No particular factor `\sigma_\alpha` is supplied or independently selected. Its value is determined by these three exact cases:

- When `\alpha` is greater than one, use the matrix obtained by multiplying `\Lambda` by itself. Equivalently, the diagonal entries are twice the corresponding `\lambda_i^\pi`, and the other entries are zero.
- When `\alpha` is exactly one, add `\Theta` to that same diagonal matrix.
- When `\alpha` is positive and less than one, use `\Theta` alone.

The supplied value of `\alpha` selects the case without a tolerance band around one.

### Brownian law and definitional consistency

The exogenous process `\hat W` is a Brownian motion with `d` coordinates and the covariance coefficient just described. It starts at zero, has continuous paths, and has independent centered Gaussian increments over disjoint time intervals. For any nonnegative times `s` and `t` with `s` no later than `t`, the covariance of its increment from `s` to `t` is the specified coefficient matrix multiplied by the elapsed time. Its covariance between values at any two times is the coefficient matrix multiplied by the earlier time. Correlations between coordinates are retained. The process is specified by its full law, not by a finite list of sampled paths.

There is a substantive consistency limitation in these definitions. The prescribed array `\Theta` need not be symmetric for a permitted irreducible, nonreversible `Q`. Consequently, when `\alpha` is at most one, the selected coefficient need not be a valid Brownian covariance. A Brownian covariance must be symmetric and positive semidefinite. If the prescribed coefficient fails this requirement, the Brownian law and hence the stochastic optimization problem are not well-defined for that input as written.

This limitation does not authorize symmetrization, projection onto positive semidefinite matrices, an added reversibility assumption, or a different covariance case. Checking the derived coefficient is a consistency check on fixed data, not a new decision constraint or an additional standing assumption. Singular covariance is allowed when it is symmetric and positive semidefinite. Validity for an individual input does not remove the general inconsistency.

A separate conflicting definition describes `\Upsilon_{kl}` by integrating, from zero to infinity, the difference between the environmental transition probability `P_{kl}(t)` and `\pi_k`. Here `P_{kl}(t)` is the entry in row `k` and column `l` of the matrix exponential generated by `Q` over time `t`. Under the stated row convention, this probability tends to `\pi_l`, so that integral does not generally agree with the inverse-based definition. The inverse-based construction above is operative; the conflicting integral is not imposed or silently corrected.

### Prelimit input interpretation: Assumption 2.1

For each `n` in `\mathbb N`, the environmental chain `J^n` has state set `\mathcal K`, starts in distribution `\pi`, and has the generator obtained by multiplying `Q` by `n` raised to the power `\alpha`.

For every `i` in `\mathcal I`, `k` in `\mathcal K`, and `n` in `\mathbb N`, `\lambda_i^n(k)` is a nonnegative primitive arrival rate, while `\mu_i^n(k)` and `\gamma_i^n(k)` are the primitive exponential service and patience rates. Their relation to the limiting input is specified by the following requirements as `n` tends to infinity:

- Dividing `\lambda_i^n(k)` by `n` gives a sequence converging to the strictly positive coefficient `\lambda_i(k)`.
- `\mu_i^n(k)` converges to the strictly positive rate `\mu_i(k)`.
- `\gamma_i^n(k)` converges to the strictly positive rate `\gamma_i(k)`.
- Subtracting `n` times `\lambda_i(k)` from `\lambda_i^n(k)`, and dividing the difference by `n` raised to the power `\beta`, gives a sequence converging to `\hat\lambda_i(k)`.
- Subtracting `\mu_i(k)` from `\mu_i^n(k)`, and multiplying the difference by `n` raised to the power one minus `\beta`, gives a sequence converging to `\hat\mu_i(k)`.

These conditions hold for every class and environmental state. The limiting problem accepts the limiting coefficients directly; it does not require enumeration of an infinite prelimit family. If such a family is separately provided, its limits must agree with these coefficients. The environmental chain and all primitive rate families are fixed data, not additional limiting decisions.

### Initial-state and limit-theorem scope

The initial scaled coordinate `\hat X_i^n(0)` is obtained from the initial class population `X_i^n(0)` by subtracting `\rho_i` times `n` and dividing by `n` raised to the power `\beta`. The prelimit construction assumes deterministic scaled initial vectors `\hat X^n(0)` that do not depend on `n`. The limit theorem states its conclusion under uniform boundedness of the scaled initial vectors and identifies `x` as their limit.

Identification of a limiting control and strong solution also uses tightness of the prelimit controls `\hat U^n` in the space of paths with `d` coordinates that are right-continuous and have left limits. These are premises for the queue-to-diffusion limit. They do not restrict the selected limiting optimization to controls produced by a prescribed queueing sequence, impose such path regularity on every element of `\mathfrak U`, or restrict `x` to a queueing lattice.

## Decision variables

The decision is the entire random control process `\hat U`, denoted by `U` in the definition of the optimal value. Its coordinates `\hat U_i` are indexed by `i` in `\mathcal I`, nonnegative continuous time, and the underlying random outcome. Each coordinate is nonnegative and is at most one as a consequence of simplex normalization. Real-valued controls do not imply continuous control sample paths or a finite policy parametrization.

The endogenous state process is `\hat X`, with coordinates `\hat X_i` indexed by the same classes, times, and random outcomes. It has continuous paths and unrestricted real coordinates. It is determined by the fixed initial state, chosen control, and exogenous Brownian noise through the unique strong solution; it is not an independently chosen policy.

## Objective and running cost

The fixed function `\widetilde{\mathcal R}` maps `\mathbb R_+^d` to `\mathbb R_+`. For an input vector `y`, take its Euclidean norm, raise that norm to the power `m`, and multiply by `c`. At the zero vector its value is zero.

The running-cost function `\mathcal R` takes a state in `\mathbb R^d` and an action in `\mathbb U` and returns a nonnegative scalar. Construct the queue vector from that state and action as described above, then apply `\widetilde{\mathcal R}` to it. This retains the dependence on the class shares and the Euclidean norm of the entire queue vector. When the sum of the state coordinates is nonpositive, the queue vector and running cost are zero.

For fixed initial state `x` and control `\hat U`, the performance `\mathfrak J` is obtained by integrating `\mathcal R` along the controlled state and action from time zero through `T`, taking expectation under the controlled stochastic law, dividing by `T`, and then taking the limit superior as `T` tends to infinity.

The optimal value `\varrho_*`, evaluated at `x`, is the infimum of this performance over every control in `\mathfrak U`. The infimum is not assumed to be attained. The objective contains no discount factor, finite terminal horizon, or sample-average replacement.

## Constraints

### Controlled diffusion dynamics

For every nonnegative time `t` and every coordinate `i` in `\mathcal I`, `\hat X` satisfies the controlled stochastic dynamics with drift `b` evaluated at the current `\hat X` and `\hat U`, and additive noise `\hat W`. Precisely, the state at time `t` is almost surely the initial vector `x` plus the time integral of that drift from zero through `t`, plus the value of `\hat W` at time `t`. The process is interpreted as the unique strong solution driven by the specified noise. This identity specifies continuous-time evolution, without a time-stepping approximation.

### Initial condition

At time zero, every coordinate `\hat X_i` equals the corresponding coordinate of the supplied vector `x`, for every `i` in `\mathcal I`. The initial state is fixed data and cannot be optimized.

### State domain

At every nonnegative time `t`, `\hat X` takes values in `\mathbb R^d` and has continuous sample paths. Every class coordinate may be positive, zero, or negative. This preserves the centered diffusion state without imposing queue-count nonnegativity or integrality.

### Control nonnegativity

For every `i` in `\mathcal I` and every nonnegative time `t`, the coordinate `\hat U_i` is nonnegative. Each coordinate represents a nonnegative class share of the queue vector.

### Control normalization

At every nonnegative time `t`, add the coordinates of `\hat U` over all `i` in `\mathcal I`; the total must be exactly one. Equivalently, the inner product with the all-ones vector `e` is one. Together with nonnegativity, this places the action in `\mathbb U` and implies that no individual coordinate exceeds one. The condition also applies when the queue vector is zero.

### Admissible control class

The entire process `\hat U` on the continuous infinite horizon must belong to `\mathfrak U`. The stochastic dynamics and cost integrals must be well-defined, and the simplex, strong-solution, and nonanticipativity requirements must be preserved. Membership is not restricted to stationary Markov controls, positive-recurrent controls, controls with right-continuous paths and left limits, a finite policy family, or controls obtainable from a particular prelimit queueing sequence.

### Brownian nonanticipativity

For every pair of nonnegative times `s` and `t` with `s` no later than `t`, the increment of `\hat W` from `s` to `t` must be independent of `\mathcal F_s`. Construct `\mathcal F_s` as the sigma-field generated jointly by all values of `\hat U` and `\hat W` at times `r` from zero through `s`, completed by adjoining the null events in `\mathcal N`. Thus the control cannot use future noise increments, while it may depend on observed noise. Independence of the entire control process from the noise is not required.

### Stationary environmental balance

For every environmental-state column `l` in `\mathcal K`, multiply each entry of that column of `Q` by the corresponding row probability `\pi_k` and add over all rows `k` in `\mathcal K`. The result must be zero. These are fixed-data balance conditions determining the stationary distribution; they do not allow the optimizer to change `Q` or `\pi`.

### Stationary probability normalization

Add `\pi_k` over all `k` in `\mathcal K`; the total must be exactly one. Equivalently, the inner product of `\pi` with the environmental all-ones vector `e` is one. This is a scalar fixed-data condition, and irreducibility of `Q` ensures strict positivity of the stationary probabilities.

### Averaged critical load

For every `i` in `\mathcal I`, define `\rho_i` by dividing the stationary-average arrival coefficient `\lambda_i^\pi` by the stationary-average service rate `\mu_i^\pi`. Add these ratios over all classes; the total must be exactly one. This is the standing input condition of Assumption 2.2. It expresses critical loading after environmental averaging. The ratios are derived data, not decisions, and inconsistent inputs cannot be repaired by renormalizing them or replacing the equality with an inequality.

## Formulation scope

The operative model is the complete limiting-diffusion ergodic-control problem with the power running cost and all admissible controls. It does not impose a stationary occupation-measure formulation or optimality equations, and it does not substitute a discounted problem or prelimit queueing optimization.

The decision and constraint collections extend over stochastic processes and continuous infinite time. No exact finite formulation for Gurobi is supplied. Finite time or state grids, sampled Brownian paths, finite horizons, and finite policy parametrizations would introduce additional approximations that are not part of this model. No numerical instance, feasible-policy verification, simulation, or optimization result is asserted.

For common stationary-average service and abandonment rates, the checker certifies a constant simplex policy by the workload law and the minimum Euclidean norm. A history-dependent policy can require a separate admissibility and equality proof.
