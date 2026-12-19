# Parallel Bayesian Global Optimization of Expensive Functions

## Scenario and information

 A design team must choose continuous design settings whose performance is expensive to measure. An evaluation might require a detailed simulation, a laboratory experiment, or a prototype test. The team knows the feasible domain and has a limited allowance for new evaluations. At a feasible design, the objective interface returns one real scalar. The same design always produces the same value. The interface exposes only values, so the team has no access through it to the function's analytic representation, gradient, or Hessian.

The Gaussian process models the team's uncertainty about the objective. In this model, nature draws `f` once before any evaluations, and that realization supplies every response throughout the run. Before choosing a synchronous batch, the team has the prior, the completed design and value records, and the remaining evaluation allowance. It chooses the batch locations before receiving their responses and can use the completed batch to inform its next decision.

## Sets and indices

- `\mathbb{A}` is the application-supplied feasible design domain in the real coordinate space `\mathbb{R}^{d}`.
- Design coordinates are indexed from one through `d`.
- Completed records are indexed in history order from one through `n`. This index set is empty when `n` is zero.
- Batch positions are indexed from one through `q`. The same positions index the entries of a batch mean and both axes of a batch covariance.

## Inputs and parameters

- `d` is a positive integer. Every outer design and evaluation location has exactly `d` real coordinates.
- `\mathbb{A}` supplies exact membership semantics. Its defining information is assumed easy to evaluate, and projection is assumed fast. For every input in the ambient space, projection returns a feasible nearest point.
- `f` is the fixed realized objective. Its value oracle accepts a feasible design and returns the real value of that realization there.
- The evaluation budget is a finite, nonnegative integer allowance for individual new calls. Completed records supplied at startup are accounted for separately. A new full batch starts only if at least `q` calls remain, and it consumes `q` calls. Any additional oracle calls made to verify records also count against the allowance.
- `q` is a positive integer giving the number of evaluation positions in a synchronous batch. A batch size of one gives sequential evaluation.
- `\mu` is the real-valued prior mean function, defined over all of `\mathbb{A}`.
- `k` is the real-valued prior covariance kernel, defined on every pair of feasible designs. It is symmetric and gives a positive semidefinite Gram matrix for every finite collection of feasible designs.

### Optional implementation representations

The domain can be supplied through a registered membership and projection evaluator or represented explicitly as a box. For a box, each coordinate has finite lower and upper endpoints, with the lower endpoint no greater than the upper endpoint. Membership includes both endpoints, and nearest-point projection clips each coordinate to its interval. Registered value, mean, and kernel evaluators must implement their stated operations over the full domain of their arguments. A constant mean is also admissible.

## Decision variables

- `\bm{x}` is the sole outer decision vector. Its `d` coordinates are continuous, and any coordinate bounds follow from `\mathbb{A}`.
- `\bm{X}` is the ordered candidate batch considered by the inner search. Each position `i` contains a continuous design vector `\bm{x}_i` with `d` real coordinates. These locations specify where to ask for information for the outer decision.

## Objective

Minimize the true value returned by `f` at `\bm{x}` over the entire feasible domain `\mathbb{A}`. The finite-query task is to find a high-quality approximate design using the authorized scalar evaluations. The Gaussian process and the batch selection criterion guide this search for a low realized objective value.

## Constraint families

### Outer feasible-domain membership

The whole vector `\bm{x}` must belong to `\mathbb{A}` under the application's exact membership rule. This single outer requirement determines which designs can be selected.

### Batch domain for joint GP evaluation

For every position `i` from one through `q` in `\bm{X}`, the location `\bm{x}_i` must belong to `\mathbb{A}`. This membership requirement applies separately to each search location and ensures that the objective, prior mean, and kernel are defined there. The joint-prior interface permits repeated locations. The family `H` belongs to the inner batch selection problem.

## Completed evaluations and incumbent

`\bm{x}^{(1:n)}` is the ordered history of completed designs. For each history position `i`, the design `\bm{x}^{(i)}` is feasible, and the stored scalar `y^{(i)}` is the actual response of the same realized `f` at that design. The completed designs are pairwise distinct. `\bm{y}^{(1:n)}` stores the responses in the corresponding order. Existing records use their authoritative completed responses. New records use the values returned by authorized queries.

Derive `n` by counting the completed designs and require the response tuple to have the same length. Both tuples are empty when `n` is zero. When the history is nonempty, `f_n^\star` is the smallest stored response over all completed history positions. Its definition supplies a scalar incumbent only on that nonempty history.

## Gaussian-process search quantities

### Joint prior and batch responses

The prior `\mathcal{GP}` is specified by `\mu` and `k`. For a given `\bm{X}`, the vector of values of `f` at the batch locations, in batch order, has joint Gaussian prior `\mathcal{N}`. To construct `\bm{\mu}^{(0)}`, evaluate `\mu` at the location in each batch position. To construct `\bm{\Sigma}^{(0)}`, evaluate `k` on the ordered pair of locations at every row and column position of the batch. This covariance is the batch-to-batch `K` matrix. It is symmetric positive semidefinite, and it may be singular.

These prior quantities can be computed without objective calls. The realized batch value vector becomes available once all authorized scalar responses have arrived. Its entry at each position is the actual oracle response at that position's location. A simulated Gaussian draw can inform the search, while the completed batch record comes from the actual queries.

### History mean and covariance matrices

Evaluate `\mu` at each completed design in history order to obtain the history prior mean vector. Construct the observed-input `K` matrix by evaluating `k` at the ordered pair of completed designs for every row and column of the history. Construct the batch-to-history `K` matrix by evaluating `k` at the batch location for each row and the completed design for each column. The history-to-batch `K` matrix reverses the roles of batch and history and is the transpose of the batch-to-history matrix by kernel symmetry.

With an empty history, the history prior mean is empty and the observed-input matrix has zero rows and columns. The batch-to-history matrix has `q` rows and no columns. The history-to-batch matrix has no rows and `q` columns.

### Conditional batch distribution

With an empty history, use the joint prior. The batch mean `\bm{\mu}^{(n)}` is then `\bm{\mu}^{(0)}`, and the batch covariance `\bm{\Sigma}^{(n)}` is `\bm{\Sigma}^{(0)}`.

With a nonempty history, the noise-free posterior construction requires the ordinary inverse of the unadjusted observed-input `K` matrix. It therefore applies only when that matrix is nonsingular. Pairwise distinct history designs and a positive semidefinite kernel can still yield a singular history matrix. Nonsingularity is a prerequisite of this inverse-based calculation.

On the nonsingular branch, the batch values conditional on the batch locations and the completed designs and values have a joint Gaussian law. Construct `\bm{\mu}^{(n)}` by subtracting the history prior mean from the stored response vector in history order, applying the observed-input inverse to that residual, multiplying the result on the left by the batch-to-history matrix, and adding it to `\bm{\mu}^{(0)}`. To construct `\bm{\Sigma}^{(n)}`, multiply the history-to-batch matrix on the left by the observed-input inverse, multiply that result on the left by the batch-to-history matrix, and subtract the resulting matrix from `\bm{\Sigma}^{(0)}`. The posterior covariance is symmetric positive semidefinite. Both posterior quantities follow batch order and are formed for the current `\bm{X}`.

### One-step batch selection

When an incumbent and the conditional batch law are available, the inner search chooses locations by maximizing expected improvement over `H`. For each possible vector of batch responses, first take the smallest response across all batch positions. Subtract it from `f_n^\star` and replace a negative difference by zero. Then take the expectation under the conditional joint law. This ordering evaluates the opportunity for the batch as a whole to improve on the incumbent. At an empty history, the incumbent-based criterion is undefined.
