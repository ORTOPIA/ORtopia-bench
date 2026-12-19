# Integer semidefinite optimization with rank at most one

## Scenario and decision setting

A decision maker must choose a square integer matrix that reproduces a given collection of exact linear measurements at minimum linear cost. The selected formulation is the rank-at-most-one specialization of the deterministic integer semidefinite model. All dimensions, cost coefficients, measurement coefficients, and measurement targets are known before the decision maker chooses the entire matrix in a single step.

## Sets and indices

- `[n]` contains the consecutive integers from one through `n`. The index `a` identifies a row and the index `b` identifies a column. Both range over `[n]`.
- `[m]` contains the consecutive integers from one through `m`. The index `i` identifies a measurement. This set is empty when `m` is zero.
- `\mathbb Z^{n\times n}` is the set of square matrices of order `n` whose entries are all integers. The rank and positive semidefiniteness restrictions apply to this ambient domain.

## Parameters

- `n` is the positive integer order shared by the decision matrix and every coefficient matrix. Each such matrix has `n` rows and `n` columns.
- `m` is the nonnegative integer number of measurement equalities. The input supplies one coefficient matrix and one scalar target for each index in `[m]`.
- `\mathbf C` is the fixed objective coefficient matrix. Its entry at each row and column gives the linear cost coefficient of the decision entry at the same position.
- `\mathbf A_i` is the fixed coefficient matrix for measurement `i`. Its entry at each row and column gives the weight of the decision entry at the same position in that measurement.
- `b_i` is the fixed scalar target for measurement `i`. Each target is matched to `\mathbf A_i` at the same index.
- `k` is the rank upper bound. Its fixed value in this specialization is one.

The formulation leaves the precise arithmetic domain of the coefficient data unspecified. The numeric input convention uses finite real values for the entries of `\mathbf C` and `\mathbf A_i` and for each `b_i`, represented as JSON numbers. These values may have either sign or be zero and may be nonintegral. The two types of coefficient matrices may be asymmetric or indefinite. The matrix pairing uses the supplied values as encoded.

## Decision variable

`\mathbf X` is the sole decision variable, with ambient domain `\mathbb Z^{n\times n}`. Each entry at row `a` and column `b` may take any integer in the ambient domain. The matrix-level constraints below determine which combinations of entries are admissible.

## Matrix pairing

For two matrices `\mathbf U` and `\mathbf V` of order `n`, multiply the entries at each matching row and column and add the resulting products over all rows and columns in `[n]`. Each off-diagonal position contributes separately, including both positions obtained by exchanging a row index and a distinct column index.

## Objective

Minimize the scalar matrix pairing of `\mathbf C` with `\mathbf X`. The cost includes the product of the supplied cost coefficient and the chosen integer entry at every row `a` and column `b` in `[n]`. A binary-valued objective characterizes only a special class of instances.

## Constraints

### Measurement equalities

For every `i` in `[m]`, pair `\mathbf A_i` with `\mathbf X` over all rows and columns in `[n]` and require the resulting scalar to equal `b_i` exactly. A single choice of `\mathbf X` must reproduce all targets simultaneously. When `m` is zero, this constraint family is empty.

### Rank at most one

Impose the rank restriction once on the whole matrix `\mathbf X`. Its rank, denoted by `\Rank`, is the dimension of its column space and may be at most the fixed bound `k` of one. This admits the zero matrix at rank zero and limits every nonzero feasible matrix to rank one. In the nonzero case, every column lies in the same one-dimensional subspace.

### Positive semidefiniteness

Impose positive semidefiniteness once on the whole matrix `\mathbf X`. Require symmetry, so the entries at any pair of positions obtained by exchanging the row and column indices agree. For every column vector `v` in `\mathbb R^n`, multiply `\mathbf X` by `v` and take the dot product of the resulting vector with `v`. Require that scalar to be nonnegative for every such `v`. This also implies that every diagonal entry of `\mathbf X` is nonnegative.

## Boundary cases and solver scope

The zero matrix satisfies the variable domain and both matrix-level constraints. It is feasible exactly when every supplied `b_i` is zero, a condition that holds vacuously when there are no measurements. Depending on the input, the feasible set may be empty or the objective may be unbounded below.

An exact Gurobi-compatible formulation of the complete integer model, including positive semidefiniteness, remains unestablished.
