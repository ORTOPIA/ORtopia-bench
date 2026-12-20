# Robust-to-Dynamics Optimization

A system operator must choose the starting state of a system that evolves in discrete time. Before making this choice, the operator knows the cost coefficients, the safety limits, and the full list of matrices that govern the updates. The operator chooses the initial state once, before any updates occur. This is the sole decision. Each coordinate of the initial state is continuous and may take any real value before the safety requirements are imposed. The subsequent states are determined by the chosen initial state and the sequence of matrices applied to it.

The objective is to minimize the total initial-state cost, calculated by multiplying each initial coordinate by its given cost coefficient and adding the results. The chosen state must be safe at the initial time and at every later time on every admissible trajectory.

## Input data and safety limits

The number of state coordinates and the number of supplied update matrices are both positive integers. The number of safety requirements is a nonnegative integer. There is one cost coefficient per state coordinate. Each safety requirement gives one coefficient per state coordinate and an upper bound. A state satisfies the requirement when the sum of its coordinates weighted by those coefficients is at most that bound. The safe region consists of all states satisfying every safety requirement. With zero safety requirements, the safe region is the entire state space. The region may be unbounded, and the origin may lie outside its interior.

Each update matrix is square, with one row and one column per state coordinate. The matrices are supplied in index order, and different positions may contain the same matrix. The matrix entries, cost coefficients, safety coefficients, and upper bounds may be arbitrary real numbers. The joint spectral radius of the supplied matrices may take any value in its domain.

## Admissible trajectories

Starting at time zero, each update applies a matrix from the convex hull of the supplied matrices to the current state to obtain the state at the next time. To form an admissible update matrix, assign a nonnegative real weight to each position in the supplied list so that the weights sum to one. Zero weights are allowed. The entry in each row and column of the update matrix is the sum of the corresponding entries of the supplied matrices, weighted by their assigned weights. Every matrix formed this way is admissible at every step, regardless of earlier choices.

## Exact safety requirements

The initial state must satisfy all safety requirements. After any positive number of steps, for every allowed choice of update matrix at each step, each weighted sum of the resulting state coordinates must remain at most its corresponding safety limit. The same limits apply at every time.
