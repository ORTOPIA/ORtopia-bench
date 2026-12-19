# Gaussian worst-case value-at-risk

## Scenario and decision order

A portfolio risk analyst wants to measure the downside risk of an existing allocation when the joint distribution of asset returns is uncertain. The analyst starts with a nominal Gaussian return law and a budget for transporting probability mass away from it. The portfolio `w`, the nominal law `\nu`, the ground norm `\|\cdot\|`, the tail probability `\alpha`, and the radius `\theta` are all known before the risk assessment. The portfolio stays fixed throughout. In the outer problem, an adversary uses these inputs to choose an admissible return law `\mu` before any return realization `\xi`. The analyst reports the largest strict value-at-risk of the portfolio loss over those laws.

## Sets and indices

- `\{1,\ldots,K\}` is the asset index set. The index `k` identifies asset return `\xi_k` and portfolio weight `w_k`. Asset-indexed vectors and both axes of the covariance matrix follow this order.
- `\Xi` is the space of all real return vectors with `K` coordinates. Both `\xi` and `\zeta` range over `\Xi`. In transport, `\xi` denotes a destination state and `\zeta` denotes a nominal source state.
- `\mathcal B(\Xi)` is the Borel sigma-algebra of the ground-norm topology, which is also the Euclidean Borel sigma-algebra. `\mathcal B_\nu(\Xi)` is its completion with respect to `\nu`. The symbol `A` denotes an event in the event space specified for the operation at hand.
- `\mathcal P(\Xi)` is the space of all Borel probability laws on `\Xi`. `\mathcal P_p(\Xi)` consists of those laws under which the expectation of the ground distance to some reference state `\zeta^0` in `\Xi`, raised to order `p`, is finite. The general moment definition takes any finite real order at least one. The selected order is one, so the relevant space is `\mathcal P_1(\Xi)`.
- `\mathcal P(\Xi\times\Xi)` is the space of all Borel probability laws on the product of two return state spaces. The coordinate index `i` takes the values one and two. The projection `\pi^i` returns coordinate `\xi^i` of a pair, with `\xi^1` the destination state and `\xi^2` the source state.
- `\mathfrak M` is the Wasserstein ambiguity set of candidate laws satisfying the domain and radius rules below.
- For any real threshold `q`, the open halfspace `C_q` contains the return states whose portfolio loss is strictly below `q`. The boundary `\partial C_q` contains exactly the states whose loss equals `q`. The indicator `\mathbb 1_{C_q}` is one inside `C_q` and zero elsewhere.

## Fixed inputs and derived quantities

- `K` is a strictly positive integer. The fixed portfolio `w` has `K` finite real weights. Every `w_k` is nonnegative, zero weights are allowed, and the weights across all assets total one. At any return state `\xi`, the loss is the negative of the inner product of `w` with `\xi`.
- The ground norm `\|\cdot\|` can be any norm on `\Xi`. For every pair of return states, the ground metric `d` is the norm of their difference. The Wasserstein order `p` is fixed at one, so the cost of moving mass between two states uses this distance directly.
- The tail probability `\alpha` is a finite real strictly between zero and one. The probability level used in the strict VaR convention is its complement, obtained by subtracting `\alpha` from one. The Wasserstein radius `\theta` is a finite, strictly positive real in units of ground distance.
- The nominal return law `\nu` is the multivariate Gaussian with finite real mean vector `\bar\mu` and finite real covariance matrix `\Sigma`. The mean has `K` entries, and the matrix has `K` rows and `K` columns. The matrix is symmetric, and its quadratic form is strictly positive on every nonzero real vector of dimension `K`. Thus `\nu` has positive density everywhere on `\Xi`. Dependence among assets is permitted.
- The nominal loss mean `m` is the negative inner product of `w` with `\bar\mu`. The nominal loss standard deviation `\sigma` is the positive square root of the covariance quadratic form of `\Sigma` at `w`. It is strictly positive because `w` is nonzero and `\Sigma` is positive definite.
- The nominal loss law `\nu_w` is the pushforward of `\nu` by the portfolio loss map. For every real cutoff `s`, its mass strictly below `s` is the nominal probability that the portfolio loss at a return state `\xi` is strictly below `s`. This law is Gaussian with mean `m` and standard deviation `\sigma`. Its density `\phi_{m,\sigma}` is positive at every real loss value `y`. To evaluate it, center `y` at `m`, divide by `\sigma`, take the exponential of negative one half of the squared result, and divide by `\sigma` times the square root of twice pi.
- The standard normal cumulative distribution function is `\Phi`. The nominal strict VaR `a` is obtained by evaluating its inverse at the complement of `\alpha`, multiplying by `\sigma`, and adding `m`. This inverse is used at a probability strictly between zero and one. Under `\nu_w`, the probability of a loss strictly below `a` equals the complement of `\alpha`.
- The dual norm `\|w\|_*` is the supremum of the absolute inner product of `w` with return-space vectors of unit ground norm. It uses the same ground norm as `d` and is strictly positive. For the attaining transport construction, `\xi_w^*` may be any vector in `\Xi` of unit ground norm whose inner product with `w` equals the positive dual norm.

## Decisions and auxiliary unknowns

- `\mu` is the outer decision, one entire probability law on `\Xi`. It determines probabilities simultaneously for all Borel events and has infinitely many degrees of freedom.
- `\gamma` is the joint probability law chosen in the inner transportation minimum for each fixed pair of laws. It specifies how nominal source mass is paired with candidate destination mass.
- `q` is a real scalar unknown in the exact characterization of the optimal value. Its solution `q_\star` determines the worst-case VaR and can be used to construct an attaining law. The same symbol `q` denotes an arbitrary real threshold when discussing halfspace probabilities.

## Objective

The objective value `\VaR_\alpha^{\mathfrak M}` for `w` is the supremum over `\mu` in `\mathfrak M` of the strict VaR `\VaR_\alpha^\mu` of the portfolio loss. In general, for a real-valued loss `Z` under a law `\rho`, `\VaR_\alpha^\rho` is the infimum over real thresholds `t` at which the probability under `\rho` that `Z` is strictly below `t` is strictly greater than the complement of `\alpha`. The threshold event excludes losses equal to `t`, and probability exactly at the required level fails the strict comparison. This convention applies to the nominal law and to every candidate law, including laws with atoms.

## Constraints

### Candidate law domain

The single outer decision `\mu` must belong to `\mathcal P(\Xi)`. Arbitrary Borel probability laws are eligible under this domain, including laws with atoms and laws that fail to have a density. The distance bound determines which of these laws are admissible.

### Wasserstein ambiguity radius

The order-one Wasserstein distance `W_1` between `\mu` and `\nu` must be at most `\theta`, with equality allowed. Together with the candidate-law domain, this defines membership in `\mathfrak M`. The nominal Gaussian has a finite first moment under any of the permitted ground norms. The ground-distance triangle inequality bounds distance from a candidate destination to a reference state by the transport distance plus the nominal source's distance to that reference state. Thus finite transport cost implies that each admissible candidate belongs to `\mathcal P_1(\Xi)`. Pairing every nominal state with itself gives zero cost and makes `\nu` feasible.

### Order-one transport value

For each pair of laws in `\mathcal P_1(\Xi)` at which `W_1` is evaluated, minimize the expected distance `d` between destination `\xi` and source `\zeta`. The expectation uses `\gamma` over the entire product state space. The minimum is over `\gamma` in `\mathcal P(\Xi\times\Xi)` subject to both marginal rules below. The resulting minimum is the distance used in the radius bound.

### First coupling marginal

For every `A` in `\mathcal B(\Xi)` in each transport problem, the first marginal `\pi^1_\#\gamma` must assign `A` the same probability as `\mu`. This marginal probability is the `\gamma` probability that the first coordinate is in `A`, with the second coordinate unrestricted. It fixes the destination law.

### Second coupling marginal

For every `A` in `\mathcal B(\Xi)` in each transport problem, the second marginal `\pi^2_\#\gamma` must assign `A` the same probability as `\nu`. This marginal probability is the `\gamma` probability that the second coordinate is in `A`, with the first coordinate unrestricted. It fixes the source law.

### Scalar root branch

The single real unknown `q` in the value characterization may range from `a`, inclusive, upward without an upper branch bound. The strictly positive radius and dual norm make the solution strictly greater than `a`.

### Gaussian worst-case VaR equation (41)

There is one scalar equality on the stated branch. Define `f` at `q` by integrating over real loss values `y` from `a` to `q`. Weight each gap from `y` up to `q` by the nominal loss density `\phi_{m,\sigma}` at `y`. The resulting integral must equal `\theta` multiplied by `\|w\|_*`. The function `f` is continuous and strictly increasing on the branch, starts at zero at `a`, and is unbounded above. Its unique solution `q_\star` gives the exact value of the outer objective.

## Halfspace probabilities and attaining transport

For a measurable map `T` from `\Xi` to `\Xi'`, the pushforward `T_\#\nu` assigns each event `A` in `\mathcal B(\Xi')` the `\nu` mass of its preimage, meaning all source states mapped into `A`. The coordinate projections apply this rule to `\gamma` to give the two marginals. The portfolio loss map applies the same rule to `\nu` to give `\nu_w`.

For every real `q`, the infimum over `\mu` in `\mathfrak M` of the probability that the loss is strictly below `q` is also the infimum of the expected indicator `\mathbb 1_{C_q}` at `\xi` over those laws. This common value is an attained minimum of the mass assigned to `C_q`. When `q` is above `a`, reducing the nominal mass of `C_q` to the complement of `\alpha` requires moving the excess of its nominal mass over that probability level. The least-cost construction moves the nominal mass closest to the boundary to `\partial C_q`.

For any source state `\zeta` in `C_q`, let `s` be its loss. To obtain the destination `\xi_\zeta`, divide the gap from `s` up to `q` by `\|w\|_*` and subtract a displacement of that length along the unit direction `\xi_w^*` from `\zeta`. The destination has loss exactly `q` and is a nearest point in the complement of `C_q`. Its ground distance from `\zeta` is the gap divided by `\|w\|_*`. The dual norm bounds the loss change per unit of ground distance, and the chosen direction attains that bound.

For `q` strictly above `a` and any real `t` strictly below `q`, construct `\mu_t^q` by moving exactly the nominal states whose losses are at least `t` and strictly below `q` to their destinations `\xi_\zeta`. All other states stay in place. For every Borel event `A`, the new law assigns it the total nominal mass of three disjoint source groups. These are the states in both `A` and `C_t`, the states in the moved slice whose destinations lie in `A`, and the states in `A` outside `C_q`. This is the Borel pushforward of `\nu` by the slice map. The transport display uses `\mathcal B_\nu(\Xi)` as its event domain. With at least two assets, the destination hyperplane has nominal measure zero, and the preimages of some subsets of that hyperplane under the slice map lie outside the nominal completion. The Borel pushforward gives the law on the operative event domain.

Under `\mu_t^q`, the strict VaR is `q` when `t` is at or below `a`, and `a` when `t` is above `a`. Its transport cost from `\nu` is nonincreasing as `t` rises. At cutoff `a`, the cost `W_1` is the integral with respect to `\nu_w`, from loss `a` up to `q`, of the gap from each loss `s` up to `q` divided by `\|w\|_*`. Equivalently, it is `f` evaluated at `q` divided by `\|w\|_*`. At `q_\star`, this cost is exactly `\theta`, and `\mu_a^{q_\star}` attains the outer supremum.

At the threshold `q_\star`, the attaining law assigns `C_q` at that threshold exactly the nominal mass of `C_a`, which is the complement of `\alpha`. Therefore the minimum halfspace probability fails the strict comparison at and below `q_\star`. For every `q` strictly above `q_\star`, each admissible law has strict VaR at most `q_\star`. By the strict VaR definition, its probability of a loss below `q` is then strictly greater than the complement of `\alpha`. Since the halfspace minimum is attained, that minimum also exceeds the probability level. The thresholds passing the strict comparison form the open ray above `q_\star`. Its infimum is the objective value, and its minimum is undefined.

## Numerical representation

A matrix-based input encoding can represent a ground norm by applying a finite, invertible real linear transformation to a return-space vector and then taking its order-one, Euclidean, or maximum absolute coordinate norm. The mathematical domain permits any genuine ground norm. A one-dimensional search on the stated branch can compute the exact characterization's root to a chosen numerical precision.
