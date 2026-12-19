# Robust-to-Dynamics Optimization

## Scenario and decision timing

A system operator chooses the initial state of a discrete-time system that must operate within a prescribed safe region `P`. Before choosing the initial state, the operator knows the cost coefficients, the description of the safe region, and the full set of admissible one-step dynamics. Subsequent updates are external to the decision. At each step, the update matrix can be any member of the same convex hull, regardless of the matrices used in earlier steps. The operator seeks the least-cost initial state that stays safe at time zero and at every later time along every admissible trajectory.

The exact arbitrary-switching R-UTVLD-LP is a semi-infinite linear program with `n` continuous decision coordinates. It enforces trajectory safety through a single family of linear tests indexed by all finite products of the supplied dynamics matrices.

## Parameters and derived data

- `n` is the positive integer state dimension. State coordinates are indexed from one through `n`.
- `m` is the nonnegative integer number of rows in the description of `P`. The row indices run from one through `m`, with an empty row index set when `m` is zero.
- `s` is the positive integer number of matrices in the ordered dynamics input. The matrix index `i` runs from one through `s`. The input may contain a single matrix or repeated matrices.
- `A` is the real matrix of safety coefficients. It has `m` rows and `n` columns. The columns follow the state-coordinate order.
- `b` is the real vector of right-hand sides, with `m` entries in the row order of `A`.
- `c` is the real vector of initial-state cost coefficients, with `n` entries in state-coordinate order.
- `G_i` is the supplied real dynamics matrix at index `i`. It has `n` rows and `n` columns, both indexed in state-coordinate order. The entries of `A`, `b`, `c`, and each `G_i` may be arbitrary real numbers. The dynamics data admit any joint spectral radius.
- `I_n` is the identity matrix constructed from `n`. Both axes follow the state-coordinate order. Its diagonal entries are one and its off-diagonal entries are zero.

## Sets and indices

### Safe region

`P` is the polyhedron of real `n`-coordinate states that satisfy the rows of `A` against `b`. For each row from one through `m`, multiply each coefficient in that row by the corresponding state coordinate and add the resulting terms. The total must be at most the corresponding entry of `b`. When `m` is zero, `P` is the entire real state space. The general input domain admits unbounded polyhedra and polyhedra whose interior excludes the origin.

### Finite switching words and products

- `\mathcal G` is the set of matrices supplied as `G_i`. Switching words use the indices in the ordered input, so two different indices may refer to the same matrix.
- `k` ranges over all nonnegative integers and denotes both a time step and a product length. At positive length `k`, a switching word starts with index `i_1` and ends with index `i_k`. Each of its `k` positions permits any index from one through `s`, with repetition allowed. The sole word at length zero is empty.
- `\mathcal G^k` contains the matrices constructed from all words of length `k`. Start with `I_n` and read the word from first to last. At each appended index `i`, multiply the current product on the left by `G_i`. Thus the first index specifies the first matrix applied to the initial state. `\mathcal G^0` contains only `I_n`. Different words may produce the same matrix.
- `\mathcal G^*` is the union of `\mathcal G^k` over all nonnegative lengths `k`. The index `G` ranges over this set. Indexing the tests by all words gives the same requirements because words yielding the same product yield the same test.

### One-step uncertainty and trajectories

At each step, `\lambda` is an admissible vector of `s` real weights. The component `\lambda_i` corresponds to `G_i`, is nonnegative, and may be zero. The weights add to one. For every admissible `\lambda`, construct the hull matrix `M` with `n` rows and `n` columns. For every row `p` and column `q` from one through `n`, construct `M_{pq}` by weighting the entry in row `p` and column `q` of each `G_i` by `\lambda_i` and adding the results over all `i`. The set of all matrices obtained this way is the admissible one-step convex hull. The full weight simplex is available at every step for every preceding choice. Safety is imposed path by path, without probability weights.

For a given trajectory, applying its step matrix `M` to the current state `x_k` gives the successor state `x_{k+1}`. At positive length `k`, the product of the successive hull matrices expands into a convex combination of the word products in `\mathcal G^k`. Each word receives the product of the weights on its selected indices at the corresponding steps. These coefficients are nonnegative and add to one over all words of that length. Since `P` is convex, safety for every word product gives safety for all such combinations. Conversely, every word is an admissible trajectory prefix by placing all weight on its selected matrix at each step. This establishes the exact safety test for arbitrary switching over the full time horizon.

## Decision variable

`x` is the sole decision variable and denotes the initial state called `x_0` in the trajectory description. It has `n` continuous coordinates, each ranging over all real numbers before the safety constraints are imposed. The operator chooses `x` once, before the switching choices occur. Each later state is determined by `x` and the realized sequence of update matrices.

## Objective

Minimize the linear cost of the initial state. For each coordinate from one through `n`, multiply the corresponding entry of `c` by the coordinate of `x`, then add the resulting terms over all coordinates. The total ranks candidate initial states by their starting cost.

## Constraints

### State safety under all finite products

For every `G` in `\mathcal G^*`, apply `G` to `x` and require the resulting state to belong to `P`. For each row from one through `m`, evaluate that row of `A` on the resulting state and require its value to be at most the corresponding entry of `b`. Equivalently, the coefficients for that test on `x` are the corresponding row of the matrix obtained by multiplying `A` on the right by `G`, with the same entry of `b` as the upper bound.

The family includes every nonnegative length `k` and every word of that length. At length zero, `I_n` leaves the state unchanged, so the same tests require the initial state itself to belong to `P`. When `m` is zero, each product has a vacuous row test. When `s` is one, the family still covers every length of repeated application of the sole supplied matrix.

`\mathcal S` is the set of real initial states `x` that pass this family at every length. It is closed, convex, and invariant under each `G_i`. It can be nonpolyhedral even with a single supplied dynamics matrix.
