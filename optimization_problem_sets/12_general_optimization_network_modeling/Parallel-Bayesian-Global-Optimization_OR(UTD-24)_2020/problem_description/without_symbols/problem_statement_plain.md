# Parallel Bayesian Global Optimization of Expensive Functions

## Design decision and evaluation budget

A design team chooses continuous settings for a system whose performance is expensive to measure. An evaluation may require a detailed simulation, a laboratory experiment, or a prototype test. Each design consists of a fixed positive number of real-valued settings. The application specifies the exact set of feasible designs. The model assumes that the function defining feasibility is easy to evaluate and that, from any point in the space of settings, a nearest feasible design can be found quickly.

The goal is to minimize the true objective value over all feasible designs. Each query at a feasible design returns one real number without measurement noise. Repeating a query at the same design gives the same value. The interface supplies these values alone, with the objective’s analytic expression, gradient, and Hessian unavailable through it. With a finite evaluation budget, the team seeks a feasible design whose realized objective value is close to the global minimum.

The application sets a finite budget of zero or more new objective calls, counted in whole calls. Completed records available at startup are counted separately. Before selecting a synchronous batch, the team knows the prior model, the completed designs and their responses, and the remaining budget. The team chooses the entire ordered list of feasible designs before receiving any response from that batch. A batch contains a positive whole number of positions. A batch with one position gives sequential evaluation. A full batch requires and consumes one call per position. Once all responses arrive, the team has the realized values in batch order and can use the completed evaluations in its next decision.

## Completed evaluations

The evaluation history consists of two ordered lists of equal length, one for the feasible designs and one for their actual responses. Each design appears at most once in the design list, and the response in the same position is its true objective value. The common length is the number of completed records. With zero records, both lists are empty. For a nonempty history, the best value observed so far is the smallest recorded response.

## Gaussian-process search model

The team uses a Gaussian-process prior to represent uncertainty about the objective. The model draws one objective function before any evaluations take place. That same function supplies every response throughout the run. The prior mean function assigns a real number to each feasible design, and the covariance kernel assigns a real number to each pair of feasible designs. The kernel is symmetric, and every Gram matrix formed from a finite collection of feasible designs is positive semidefinite.

For a proposed batch, the response vector has a joint Gaussian prior. Each position has the prior mean of its design. The covariance entry for any row and column is the kernel value for the designs at those two batch positions. This construction permits repeated designs in the batch, and the prior covariance matrix can be singular.

For any two ordered design lists, form a kernel matrix by taking rows from the first list and columns from the second, using the corresponding pair’s kernel value at each entry. Using the batch for both lists gives its prior covariance matrix. Using the completed designs for both lists gives the history covariance matrix. The matrix from batch to history has one row per batch position and one column per completed record. The matrix from history to batch is its transpose. The history prior mean vector contains the prior mean of each completed design in record order. For an empty history, this vector is empty, and each matrix axis indexed by the history has zero entries along that axis.

With an empty history, the batch response distribution is the joint prior, with its prior mean and covariance. For a nonempty history, the stated noise-free posterior formula applies when the unadjusted history covariance matrix is invertible. A positive semidefinite kernel can give a singular history covariance matrix even when every recorded design is distinct.

When that matrix is invertible, the batch responses have a joint Gaussian distribution conditional on the chosen batch and both lists of completed records. To obtain the conditional mean, subtract each completed design’s prior mean from its observed response. Multiply the resulting vector on the left by the ordinary inverse of the history covariance matrix, then on the left by the matrix from batch to history. Add the result to the batch prior mean. To obtain the conditional covariance, multiply the matrix from history to batch on the left by the same inverse, then on the left by the matrix from batch to history. Subtract the result from the batch prior covariance. The resulting conditional covariance is symmetric and positive semidefinite.

## Choosing the next batch

When the best observed value and the joint conditional distribution of batch responses are available, the paper’s one-step rule selects a batch from its candidate family that maximizes expected improvement. For each possible batch response vector, find its smallest response and subtract it from the best value observed so far. The improvement is the greater of that difference and zero. Expected improvement is the mean of this quantity under the joint conditional distribution. The rule uses this expectation to decide where to evaluate the objective in pursuit of a lower true value. With an empty history, the rule is undefined.
