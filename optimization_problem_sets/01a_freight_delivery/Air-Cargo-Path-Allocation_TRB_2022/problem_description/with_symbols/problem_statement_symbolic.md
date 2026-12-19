# Assigning Air Cargo to Given Paths and Recording Unmet Demand

An air-cargo planner allocates given orders $B$ over a common supplied path collection $P$ using given flight legs $L$. Each order has a given demand quantity $D_b$, a given unit revenue $q_b$, a given unit path cost $c_{bp}$ on every path and a given unit unmet-demand penalty $c_b$. Every flight leg has a fixed cargo capacity $Cap_i$ and a supplied group of paths using that leg $P_i$. These capacities and paths are inputs, not choices of aircraft tail or flight operation.

For every order and every path in the common collection, the planner chooses a nonnegative integer transported quantity $z_{bp}$. It also chooses a nonnegative integer unmet quantity $v_b$ for every order. Total transported quantity across all paths plus unmet quantity must equal the order’s demand. An order may therefore be split across several paths or left partly or wholly unserved. The common path collection is not independently reduced to a shorter order-specific collection.

For each flight leg, add the transported quantities of all orders on every path in that leg’s supplied path group. This total cannot exceed the leg’s cargo capacity. A path’s traffic consequently counts on each flight leg whose group contains that path. There is no separate aircraft-flow, tail-assignment or through-connection choice in this allocation.

The planner seeks the greatest net return. For every order-path pair, subtract its unit path cost from the order’s unit revenue and multiply by the transported quantity; add these margins across all pairs. Then subtract each order’s unit unmet-demand penalty times its unmet quantity. Unit revenue does not change with the selected path, and it is not multiplied by total order demand a second time.
