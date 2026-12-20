# Integer semidefinite optimization with rank at most one

A decision maker chooses a single square matrix of integers to meet a set of exact measurement targets at the lowest total cost. The matrix size, cost coefficients, measurement weights, and targets are all known before the decision maker chooses the entire matrix in one step.

## Given data

All matrices have the same positive number of rows and columns. The number of measurements is a nonnegative integer. Each measurement comes with a weight for every matrix position and a single target. Each position also has a cost coefficient. All weights, targets, and cost coefficients are finite real numbers.

## Decision, objective, and requirements

The sole decision is the matrix, and every entry must be an integer. To calculate total cost, multiply each entry by the cost coefficient at that position and add the products over the entire matrix. Minimize this total. Whenever a calculation sums over the matrix, the two positions obtained by exchanging distinct row and column indices both contribute separately.

- For each measurement, multiply every entry of the same chosen matrix by the measurement weight at that position and add the products. The total must equal that measurement's target exactly. When there are zero measurements, there are no measurement equalities to satisfy.
- The matrix must have rank at most one. If there is a nonzero column, every column must be a real multiple of that column.
- The matrix must be positive semidefinite. Its entries at positions obtained by exchanging the row and column indices must be equal. For every list containing one real number per row, multiply each matrix entry by the list numbers at its row and column positions, using the same list for both. The sum of these products over the entire matrix must be nonnegative.
