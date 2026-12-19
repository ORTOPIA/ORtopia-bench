# General multiple-expansion capacity planning on a scenario tree

## Scenario and background

A facility planner must decide when to expand facilities and how to operate them as demand, costs and other conditions become known. The planner knows the scenario tree, its probabilities and the data associated with each node. At a node, the planner observes the history through the current stage and chooses expansion grants and an operating plan. Scenarios with that history share those decisions. The same facility may be expanded at several distinct nodes along one scenario path.

The Dantzig–Wolfe master problem `MP` is a finite binary linear minimization problem. Each column at a node represents one complete tuple of expansion requests and carries the minimum discounted operating cost attainable with those requests.

## Sets and indices

- `\mathcal T` is the finite rooted scenario tree, and `\mathcal N` is its node set. The stage index `t` runs from one through the planning horizon `T`. Node one is the sole first-stage node and is common to every scenario. Each edge advances one stage. Each root-to-leaf path defines one scenario and extends through the horizon.
- `n` indexes an operating node. `\mathcal P_n` contains `n` and every ancestor of `n`. Its nodes are ordered from `n` back to the root by following the direct predecessor `p(n)` at each nonroot node. At the root, the path contains only the root.
- `h` indexes a possible grant node on `\mathcal P_n`. The inclusive subtree `\mathcal T_h` contains `h` and all its descendants. Thus the operating nodes whose paths contain `h` are exactly the nodes of `\mathcal T_h`.
- `f` indexes facilities from one through `F`, the length of the root expansion-cost vector `\mathbf c_1`. Grants, requests, expansion costs and the facility columns of the capacity-contribution matrices use this common order.
- `\mathcal Y_n` is the application-defined set of admissible operating vectors at `n`. `X_n` is the finite set of feasible expansion-request tuples at that node. `J_n` has one index `j` for each distinct tuple in `X_n`. Each node is assumed to have at least one feasible tuple.

## Parameters

- `T` is the finite positive number of decision stages. For every nonroot node `n`, `p(n)` identifies its parent. Repeatedly taking the parent reaches the root.
- `\phi_n` is the unconditional probability of reaching `n`. The input leaf probabilities range from zero to one inclusive and sum to one. For any node `n`, add the probabilities of all leaves in its inclusive subtree `\mathcal T_n` to obtain `\phi_n`. Equivalently, the children’s probabilities sum to the parent’s probability. The root has probability one, including when it is the only node. This construction also applies to branches of probability zero.
- `\mathbf c_n` gives the discounted cost of one expansion at each facility at `n`. `\mathbf q_n` gives the discounted unit cost of each operating activity at `n`. Both vectors have finite real entries of unrestricted sign.
- `\mathbf u_0` gives the initial capacity used at every node. Its length `R` is the number of capacity rows, which can differ from the number of facilities. `V_n` maps the operating vector `\mathbf y_n` to utilization in those rows. Its columns follow the order of the `m_n` operating coordinates in `\mathbf q_n`. The entries of `\mathbf u_0` and `V_n` are finite real data.
- `U_{hn}` gives the capacity at `n` contributed by expansions at `h`. There is one such matrix for every `n` in `\mathcal N` and every `h` in `\mathcal P_n`, including `n` itself. Its rows follow the order of `\mathbf u_0`, its columns follow facility order, and every entry is finite and nonnegative. Dependence on both nodes permits installation lags and contributions that rise or fall after installation.
- `\mathcal Y_n` specifies the domains and operating relationships for `\mathbf y_n` independently of expansion grants and requests. Depending on the application, its coordinates may be continuous or discrete, and its relationships may be linear or nonlinear.

### Feasible request tuples and their operating costs (11)

At each `n` in `\mathcal N`, construct a candidate tuple with one binary facility vector `\mathbf x_{hn}` for each `h` in `\mathcal P_n`. A component of one requests the corresponding facility’s expansion at `h` for use at `n`. A component of zero makes no such request. To obtain the tuple’s available capacity, start with `\mathbf u_0`. For every `h` on the inclusive path, add the column of `U_{hn}` for each facility requested there.

The tuple belongs to `X_n` exactly when there exists a single `\mathbf y_n` in `\mathcal Y_n` that respects every capacity row simultaneously. In each row, weight the operating coordinates by the corresponding entries of `V_n` and add them. The resulting utilization must be at most the available capacity in that row. Include every tuple that passes this test exactly once in `J_n`. For index `j`, `\widehat{\mathbf x}_{hn}^{\,j}` is the tuple’s fixed request vector at `h`.

For every `j` in `J_n`, hold the entire request tuple fixed. Among the operating vectors in `\mathcal Y_n` that meet its capacity limits, minimize the sum of the operating quantities weighted by their respective entries of `\mathbf q_n`. A finite minimum is assumed to be attained for every tuple, including at nodes of probability zero. Choose any attaining vector as `\widehat{\mathbf y}_n^{\,j}`. If several vectors attain the minimum, the tuple still has one column. Its request vectors, operating vector and minimum operating cost are fixed column data. The local minimization uses the discounted operating costs before probability weighting.

## Decision variables

- `\mathbf x'_n` is the expansion-grant vector at each `n` in `\mathcal N`. Its binary component `x'_{fn}` is one if facility `f` is expanded at `n` and zero otherwise. Each facility can receive one grant at a given node and further grants at other nodes on the same path.
- `w_n^j` is binary for each `n` in `\mathcal N` and `j` in `J_n`. One selects the entire column and zero leaves it unselected. For each `h` on the path, the selected `\mathbf x_{hn}` is recovered by weighting the corresponding `\widehat{\mathbf x}_{hn}^{\,j}` by the selectors and adding across `J_n`. Exactly one selector is one, so this recovers the chosen tuple and identifies its associated operating plan.

## Objective (12)

Minimize the expected discounted cost of expansion and operation over all nodes in `\mathcal N`. At each `n`, add the entries of `\mathbf c_n` for the grants made in `\mathbf x'_n` and weight that total by `\phi_n`. Each grant incurs its expansion cost once at the node where it is made, regardless of how many operating nodes request it.

For each `n` and each `j` in `J_n`, weight the fixed minimum operating cost of `\widehat{\mathbf y}_n^{\,j}` by `\phi_n` to obtain the objective coefficient of `w_n^j`. Add the coefficient of the selected plan at each node to the expected expansion cost. A node of probability zero contributes zero to both cost terms and remains subject to every feasibility and selection rule.

## Constraints

### Expansion requests require grants (13)

For every `n` in `\mathcal N`, every `h` in `\mathcal P_n` and every facility `f`, the selected request at that facility must be at most the corresponding component of `\mathbf x'_h`. The request is taken from `\widehat{\mathbf x}_{hn}^{\,j}` for the column chosen by `w_n^j`. A request of one requires a grant of one. A request of zero allows either grant value, subject to the links from other operating nodes. All selected plans in `\mathcal T_h`, including the plan at `h`, use the same grant at `h`.

### Select one feasible plan (14)

At every `n` in `\mathcal N`, the selectors `w_n^j` over all `j` in `J_n` must sum to one. Their binary domain therefore selects exactly one complete feasible request tuple and its associated operating plan, including at the root and at every node of probability zero.

## Scope and numerical instances

This problem uses the general multiple-expansion master problem on pages 10–11 of the 2005 author manuscript. The 2009 journal article calls the same master SV-MP on page 1275. The application supplies the operating set in (11). The solver accepts operating sets defined by rational linear constraints and bounds on continuous, integer or binary variables. For explicit columns, it checks coverage and conditional optimality. For this batch, fallback service meets demand for every request word. The number of requested units determines its exact minimum operating cost, covering the full index set at each node.

The ten synthetic cases use one expandable facility and two activities with distinct operating costs that jointly meet demand. Their small, medium and large trees span five, ten and sixteen stages, respectively. The complete request columns are represented exactly. Small cases are also materialized and solved by Gurobi. The medium and large cases use exact dynamic programming on the same mathematical model. The journal article gives its application-specific distribution-network model CF-E in equations (42)–(50) on page 1278.
