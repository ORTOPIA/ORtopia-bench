**Chance-constrained two-echelon vehicle routing with stochastic demands**

**Scenario and model scope.** Goods move from depots to customers through satellite transfer locations. Large first-echelon vehicles provide consolidated transport to satellites, while smaller second-echelon vehicles perform local deliveries. This arrangement supports urban distribution where consolidation and access by smaller vehicles are useful. Customer demands are uncertain, so each second-echelon route must satisfy a specified probability requirement for fitting its demand within vehicle capacity.

The selected formulation is the binary tour-tree master problem, MP, together with its printed minimum tour-tree strengthening. It selects from the complete set of feasible elementary tour-trees. The strengthening contains an unresolved coefficient, described below, which prevents complete numerical construction of the selected formulation.

**Sets, graph, and indices.**

- `D` is the finite set of depots, `S` is the finite set of satellites, and `C` is the finite set of customers. No particular cardinalities are prescribed.
- `V` contains all vertices in `D`, `S`, and `C`. The fixed undirected weighted transportation graph is `G`, with vertex set `V` and edge set `E`.
- `E^1` contains every depot–satellite edge and every edge between two distinct satellites. First-echelon vehicles use these edges.
- `E^2` contains every satellite–customer edge and every edge between two distinct customers. Second-echelon vehicles use these edges.
- `E` consists of the two echelon edge sets, which partition it. Edges have distinct endpoints, and reversing the endpoints identifies the same undirected edge.
- `C'` denotes a customer subset. Subset preprocessing considers all subsets of `C`, including the empty and full subsets. The customer subset of an actual second-echelon route is nonempty.
- `R_k` is the unordered set of second-echelon routes attached to the satellite at position `k` of a first-echelon route.
- `T` is the complete fixed set of feasible elementary tour-trees satisfying all route definitions and operating conditions below.
- `E(t)` is the set of undirected edges used by tour-tree `t`, obtained from consecutive vertices in its first-echelon and second-echelon route sequences.

The index `i` identifies a customer in demand data and coverage constraints. In network and route definitions, `i` and `j` can instead identify edge endpoints or intermediate sequence positions, as indicated by context. The index `e` identifies an edge, `t` identifies a tour-tree, and `k` identifies an intermediate satellite position on a first-echelon route. The positive integer `m` counts intermediate vertices in the particular route being described; different routes may have different counts.

**Fixed operating data.**

There is an unlimited homogeneous fleet for each echelon. The common first-echelon vehicle capacity is `Q^{\mathrm{FE}}`, and the common second-echelon vehicle capacity is `Q^{\mathrm{SE}}`. The former must be strictly greater than the latter. No additional universal requirement of positive or integer capacities is specified. Undefined divisions must nevertheless be reported wherever these capacities enter a ratio.

Goods are unloaded from first-echelon vehicles and directly loaded into second-echelon vehicles at satellites, without intermediate storage. Each second-echelon vehicle receives its entire departure load from a single first-echelon vehicle. Multiple first-echelon vehicles may visit the same satellite when they supply different second-echelon vehicles. Every second-echelon route departs with a full load.

For every edge `e` in `E`, `c_e` is its fixed finite transportation-cost weight. No nonnegativity, metric, or triangle-inequality requirement is imposed on these weights.

For every customer `i` in `C`, `\xi_i` is a nonnegative integer-valued random demand. Its mean is `\mu_i`, and its variance is `\sigma_i^2`. The entire joint demand distribution is fixed input. Customer demands may be statistically dependent. Means need not be integers, and means and variances alone do not determine route feasibility.

The fixed parameter `\eta` is the required capacity-fit probability for each individual second-echelon route. The general formulation supplies no additional numerical interval or endpoint restriction for this parameter. Its probability comparison is applied exactly, without an added tolerance.

For the specified finite-table input family, the joint distribution is represented by a nonempty table of distinct demand vectors with positive integer weights. Each vector has one nonnegative integer entry per customer, in the fixed order of `C`. Its probability is obtained by dividing its weight by the total weight of all vectors. This table is the entire chosen distribution. Exact subset probabilities use every vector and accumulate the weights of those satisfying the relevant capacity event before normalization. The customer means and variances are derived from the same distribution. This input family is not a sampling approximation or a universal restriction on the mathematical model; another joint law requires its own fully specified exact probability evaluator.

**Route definitions and the complete column set.**

A first-echelon route is denoted by `f`. Its origin `n_0` and final vertex `n_{m+1}` are the same depot in `D`. Between them, it visits at least one satellite. Every intermediate vertex, represented by `n_i`, belongs to `S`, and intermediate vertices at different positions are distinct. Thus a first-echelon route does not revisit an intermediate satellite.

A second-echelon route is denoted by `r`. Its origin `n_0` and final vertex `n_{m+1}` are the same satellite in `S`. It visits at least one customer between these endpoints. Every intermediate vertex belongs to `C`, and no intermediate customer is repeated. The set of these customers is `C'`. The route must also satisfy SE route chance feasibility (1).

A tour-tree `t` comprises exactly one first-echelon route and all second-echelon routes supplied by that route. At each intermediate satellite `n_k`, the associated set `R_k` contains second-echelon routes that start and end at that satellite. The underlying first-echelon route satisfies the preceding definition, and every attached second-echelon route satisfies its own route definition and chance requirement. No customer may appear more than once anywhere in the tour-tree, including across different attached routes. This is the elementarity condition.

Each `R_k` may be empty, and the entire attached second-echelon collection may be empty when the supply limit permits it. A visited satellite need not supply a second-echelon route. The number of visited satellites is not separately limited by `\theta`. Direct transfer, a single first-echelon supplier for each second-echelon vehicle, full departure loads, and the supply limit all define membership in `T`.

The set `T` includes every permitted first-echelon satellite sequence, second-echelon customer sequence, and assignment of second-echelon routes to visited satellites. Each `R_k` has set semantics, so its ordering is immaterial. Distinct route sequences, including distinct reversed sequences, remain distinct columns; equal costs or identical customer incidence do not justify merging them. A restricted collection of columns does not constitute the selected complete model.

**Derived coefficients and bound parameters.**

The fixed parameter `\theta` is obtained by dividing `Q^{\mathrm{FE}}` by `Q^{\mathrm{SE}}` and taking the greatest integer no greater than the resulting quotient. It limits how many fully loaded second-echelon routes one first-echelon vehicle can supply. If `Q^{\mathrm{SE}}` is zero, this construction is undefined. A negative value of `\theta` leaves `T` empty; a zero value permits only empty second-echelon collections and also makes the strengthening denominator zero.

For every `t` in `T`, `c_t` is the total of `c_e` over the edges `e` in `E(t)`. Each undirected edge in this set contributes once, even if a route or several routes within the same tour-tree traverse it repeatedly. In particular, an edge used for both directions of a singleton out-and-back route is counted once in that tour-tree's edge set. Traversal multiplicities are not added to this cost definition.

For every customer `i` in `C` and tour-tree `t` in `T`, `a_{it}` is a fixed binary incidence parameter. It is one when the tour-tree visits that customer and zero otherwise.

For each customer subset `C'`, `\mu(C')` denotes its total expected demand, obtained by adding `\mu_i` for the customers `i` in that subset. The empty subset has total expected demand zero. This definition remains valid under dependent demands.

The upper feasibility bound `\bar\mu` must have the following property for every subset `C'` of `C`: whenever `\mu(C')` strictly exceeds `\bar\mu`, the probability that the subset's total demand fits within `Q^{\mathrm{SE}}` must be strictly less than `\eta`. The strengthening parameter `\bar Q` takes exactly the same value as `\bar\mu` and must satisfy this same property.

The printed construction starts the preprocessing search value `\mu^*` at the total of the means `\mu_i` over all customers `i` in `C`. At each target, it seeks a subset `C'` whose `\mu(C')` is exactly that target and whose capacity-fit probability is at least `\eta`. On the first successful target, that target becomes `\bar\mu`. After an unsuccessful target, the search decreases `\mu^*` by exactly one. The quantity `\mu^*` is a preprocessing value, not an MP decision variable.

Both the first successful target of this unit-decrement search and the defining upper-bound property must be preserved. The latter must be checked over all customer subsets. Noninteger means can prevent the search from reaching any successful target or can allow it to miss feasible subsets above its returned value. Such a failure must be reported; it does not authorize rounding means, replacing the result with a different maximum, or inventing a termination convention. A preprocessing sentinel is not an accepted bound. The operative violation test is a capacity-fit probability strictly below `\eta`.

**Decision variables.**

For every tour-tree `t` in `T`, `x_t` is the sole MP decision variable. A value of one selects the tour-tree, including its first-echelon route and all attached second-echelon routes; a value of zero leaves it unselected. Route structures, the joint distribution, incidence coefficients, costs, and preprocessing values are fixed data rather than additional MP decisions.

**Objective.**

Minimize the combined transportation cost of selected tour-trees over all `t` in `T`. For each tour-tree, `x_t` determines whether its fixed cost `c_t` contributes: the full cost contributes when selected, and no cost contributes when unselected. The cost of each tour-tree follows the set-based edge convention above.

**Constraint families.**

### Exactly-one customer coverage (2)

For every customer `i` in `C`, consider every tour-tree `t` in `T`. The incidence `a_{it}` identifies whether that tour-tree visits the customer, and `x_t` identifies whether it is selected. Exactly one selected tour-tree with incidence one must cover the customer. This assigns every customer to exactly one selected elementary tour-tree. It imposes neither satellite exclusivity nor a finite fleet limit.

### Printed minimum tour-tree strengthening (3)

This single MP inequality counts selected tour-trees using `x_t` over all `t` in `T` and requires that count to be at least a rounded-up threshold. The printed threshold calls for accumulating `\mu_c` over the customer index `i` in `C`, dividing that accumulated quantity by the product of `\theta` and `\bar Q`, and taking the least integer no smaller than the quotient. Its stated role is to impose a minimum number of selected tour-trees.

The index `c` is unbound in this rule, and no executable definition of `\mu_c` is supplied. The defined customer means are `\mu_i`; they do not resolve this different occurrence. Substituting `\mu_i`, choosing an arbitrary customer for `c`, or supplying an independently chosen scalar would alter the retained specification. Equal customer means also do not establish the missing index binding. Consequently, the threshold remains undefined, and the complete selected formulation cannot currently be constructed or certified feasible.

The denominator must additionally be defined and nonzero. No convention is supplied for a zero product of `\theta` and `\bar Q`. Undefined arithmetic is a construction failure, not an infeasibility conclusion or permission to omit the strengthening.

### Binary selection domain

For every tour-tree `t` in `T`, `x_t` must take either zero or one. Fractional selection is not allowed. This retains the binary master problem rather than its linear relaxation.

### SE route chance feasibility (1)

For every second-echelon route `r` in every `R_k` of every tour-tree `t` in `T`, let `C'` be the customers visited by that route. Under the full fixed joint demand law, the probability that the combined demands `\xi_i` of all customers `i` in `C'` do not exceed `Q^{\mathrm{SE}}` must be at least `\eta`. Demand exactly at capacity satisfies the capacity event, and probability exactly at the required level satisfies the chance requirement.

This requirement determines whether the route, and therefore its tour-tree, belongs to `T`. It is not an additional MP row and does not apply to the combined stochastic demand of an entire tour-tree. Neither marginal moments alone nor a deterministic capacity test replaces it.

### Full-load FE supply limit

For every tour-tree `t` in `T`, count the routes in each `R_k` across all intermediate satellite positions `k`, from the first through the `m`th position of its first-echelon route. The total number of attached second-echelon routes must not exceed `\theta`.

Each counted route departs with the full capacity `Q^{\mathrm{SE}}`, supplied through direct transfer by the tour-tree's single first-echelon vehicle of capacity `Q^{\mathrm{FE}}`. This condition enforces the prescribed full-load supply limit. It defines membership in `T` and introduces no additional MP decision variables.

## Scope of the published instances

Each published input specifies one depot, one satellite, positive edge costs and the full joint demand law for all customers. The three small cases serve 99, 101 and 103 customers and use eight joint demand outcomes. The first- and second-echelon capacities are eight and five and the required service probability is three quarters. They have 7,384, 7,746 and 8,132 admissible tour-trees. The medium and large cases have four and five customers, capacities of five and two, and 59 and 156 admissible tour-trees respectively. In the printed minimum-count formula, every possible choice for the free customer index and the separately indexed sum give the same integer for these inputs. A numerical optimum is reported only in the domain where that check succeeds.

One depot, one satellite, finite integer-weight joint demand, positive integer physical edge costs and capacities satisfying first echelon > second echelon > 0. All customer interpretations of the source’s free index must agree on the same integer strengthening, and its positive maximum feasible mean must be reached by the source’s unit scan. Supply a list of chosen complete tour-tree identifiers. All cost and exact-cover conditions and the best objective are recomputed.
