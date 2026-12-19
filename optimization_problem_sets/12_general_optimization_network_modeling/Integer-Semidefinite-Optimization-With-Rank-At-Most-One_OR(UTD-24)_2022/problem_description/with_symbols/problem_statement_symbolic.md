# Integer semidefinite optimization with rank at most one

A decision maker chooses a single integer matrix to reproduce a set of exact measurements at minimum linear cost. The matrix dimensions, cost coefficients, measurement weights, and measurement targets are all known before the decision maker chooses the entire matrix in one step. This is the deterministic formulation displayed in Theorem 6 of *Mixed-Projection Conic Optimization: A New Paradigm for Modeling Rank Constraints*, with the rank upper bound fixed at $k=1$.

## Given data

The positive integer $n$ is the order of all matrices. The row index $a$ and column index $b$ both range over $[n]=\{1,\ldots,n\}$. The nonnegative integer $m$ is the number of measurements. For each $i$ in $[m]=\{1,\ldots,m\}$, the matrix $\mathbf A_i$ supplies the measurement weights and the scalar $b_i$ supplies the target. The matrix $\mathbf C$ supplies the linear cost coefficient for each position. The input convention uses finite real values for these coefficients and targets. The formulation leaves their precise arithmetic domain unspecified.

For two matrices $\mathbf U$ and $\mathbf V$ of order $n$, the pairing is $\langle\mathbf U,\mathbf V\rangle=\sum_{a=1}^{n}\sum_{b=1}^{n}U_{ab}V_{ab}$. It multiplies entries at matching positions and sums those products over the full matrices. Both positions obtained by exchanging two distinct indices contribute separately.

## Decision, objective, and constraints

The sole decision variable is $\mathbf X\in\mathbb Z^{n\times n}$, so every entry is an integer. Minimize $\langle\mathbf C,\mathbf X\rangle$, the sum of each chosen entry multiplied by its cost coefficient, subject to the following requirements.

- For every $i\in[m]$, the same matrix $\mathbf X$ must satisfy $\langle\mathbf A_i,\mathbf X\rangle=b_i$ exactly. When $m=0$, there are no measurement equalities.
- The column space of $\mathbf X$ has dimension at most $k=1$. Every nonzero feasible matrix therefore has rank one.
- Require $\mathbf X\succeq 0$. The matrix must be symmetric and satisfy $v^\top\mathbf Xv\ge 0$ for every $v\in\mathbb R^n$. In particular, every diagonal entry is nonnegative.

The zero matrix has rank zero and is feasible exactly when all $b_i$ are zero. This condition holds automatically when $m=0$. Depending on the input, the feasible set may be empty, or the objective may be unbounded below. The supplied source leaves exact Gurobi compatibility for the complete integer semidefinite formulation unestablished.
