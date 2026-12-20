# Global Minimization of a Black-Box Function with a Limited Evaluation Budget

## Design decision and evaluation budget

A design team chooses continuous settings for a system whose performance is expensive to measure. An evaluation may require a detailed simulation, a laboratory experiment, or a prototype test. Each design consists of a fixed positive number of real-valued settings. The application specifies the exact set of feasible designs. The model assumes that the function defining feasibility is easy to evaluate and that, from any point in the space of settings, a nearest feasible design can be found quickly.

The goal is to minimize the true objective value over all feasible designs. Each query at a feasible design returns one real number without measurement noise. Repeating a query at the same design gives the same value. The interface supplies these values alone, with the objective’s analytic expression, gradient, and Hessian unavailable through it. With a finite evaluation budget, the team seeks a feasible design whose realized objective value is close to the global minimum.

Before selecting a synchronous batch, the team knows the prior model, the completed designs and their responses, and the remaining budget. The team chooses the entire ordered list of feasible designs before receiving any response from that batch. A batch contains a positive whole number of positions. A batch with one position gives sequential evaluation. A full batch requires and consumes one call per position. Once all responses arrive, the team has the realized values in batch order and can use the completed evaluations in its next decision.

## Completed evaluations

The evaluation history consists of two ordered lists of equal length, one for the feasible designs and one for their actual responses. Each design appears at most once in the design list, and the response in the same position is its true objective value. The common length is the number of completed records. With zero records, both lists are empty.

## Gaussian-process prior for the objective

The team uses a Gaussian-process prior to represent uncertainty about the objective. The model draws one objective function before any evaluations take place. That same function supplies every response throughout the run. The prior mean function assigns a real number to each feasible design, and the covariance kernel assigns a real number to each pair of feasible designs. The kernel is symmetric, and every Gram matrix formed from a finite collection of feasible designs is positive semidefinite.

For a proposed batch, the response vector has a joint Gaussian prior. Each position has the prior mean of its design. The covariance entry for any row and column is the kernel value for the designs at those two batch positions.
