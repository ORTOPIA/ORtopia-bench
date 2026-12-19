# Integer semidefinite optimization with rank at most one

A decision maker chooses a single square matrix of integers to meet a set of exact measurement targets at the lowest total cost. The matrix size, cost coefficients, measurement weights, and targets are all known before the decision maker chooses the entire matrix in one step. This is the deterministic formulation in Theorem Six of *Mixed-Projection Conic Optimization: A New Paradigm for Modeling Rank Constraints*, with the rank limit set to one.

## Given data

All matrices have the same positive number of rows and columns. The number of measurements is a nonnegative integer. Each measurement comes with a weight for every matrix position and a single target. Each position also has a cost coefficient. The input convention uses finite real numbers for all weights, targets, and cost coefficients. The source leaves their precise arithmetic domain unspecified.

## Decision, objective, and requirements

The sole decision is the matrix, and every entry must be an integer. To calculate total cost, multiply each entry by the cost coefficient at that position and add the products over the entire matrix. Minimize this total. Whenever a calculation sums over the matrix, the two positions obtained by exchanging distinct row and column indices both contribute separately.

- For each measurement, multiply every entry of the same chosen matrix by the measurement weight at that position and add the products. The total must equal that measurement's target exactly. When there are zero measurements, there are no measurement equalities to satisfy.
- The matrix must have rank at most one. If there is a nonzero column, every column must be a real multiple of that column. Every nonzero feasible matrix therefore has rank one.
- The matrix must be positive semidefinite. Its entries at positions obtained by exchanging the row and column indices must be equal. For every list containing one real number per row, multiply each matrix entry by the list numbers at its row and column positions, using the same list for both. The sum of these products over the entire matrix must be nonnegative. In particular, each diagonal entry is nonnegative.

The all-zero matrix has rank zero and is feasible exactly when every measurement target is zero. This condition holds automatically when there are zero measurements. Depending on the input, the feasible set may be empty, or the objective may be unbounded below. The supplied source leaves exact Gurobi compatibility for the complete integer semidefinite formulation unestablished.
