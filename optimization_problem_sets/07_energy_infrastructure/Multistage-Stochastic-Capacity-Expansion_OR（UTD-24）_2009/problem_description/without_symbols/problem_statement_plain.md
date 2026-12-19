# General multiple-expansion capacity planning on a scenario tree

A facility planner decides when to expand each facility and how to operate it as demand, costs, and other conditions become known. The planner knows the finite scenario tree, its probabilities, and the data at each node. Upon reaching a node, the planner observes the history through the current stage, decides which expansions to grant, and selects an operating plan. Scenarios with the same history share both decisions. The same facility may be expanded at several distinct nodes along one scenario path.

## Stages and probabilities

The planning horizon has a finite number of stages. The root is the only node in the first stage and is common to every scenario. Each edge advances exactly one stage. Every leaf lies in the final stage, including every leaf with probability zero. Every path from the root to a leaf defines one scenario and visits exactly one node in each stage. The path to a node includes the node itself and every ancestor reached by following its parents back to the root. The subtree rooted at a node consists of that node and all its descendants, precisely the nodes whose paths from the root include it.

Each leaf has a probability between zero and one, inclusive, and the leaf probabilities sum to one. The unconditional probability of reaching a node is the sum of the probabilities of the leaves in its subtree. At a node with children, it is also the sum of the probabilities of reaching its children. The root has probability one, even when it is the only node.

## Capacity requests and operating plans

Each node specifies the discounted cost of one expansion for each facility and the discounted unit cost of each operating activity available there. These costs are finite real numbers and may be negative, zero, or positive. The application specifies the permitted activity levels and the operating requirements they must meet. Individual activities may have continuous or discrete levels, and the operating requirements may be linear or nonlinear. These domains and requirements are independent of expansion requests and grants.

Every node starts with the same initial capacity for each capacity limit. To calculate utilization under a particular limit, multiply each activity level by its utilization coefficient for that node and limit, then add the results across activities. Initial capacities and utilization coefficients are finite real numbers of unrestricted sign. An expansion contributes a finite, nonnegative amount to the available capacity under each limit. For a given facility and limit, this amount depends on both the node where the expansion occurs and the node where its capacity is used. This allows for installation lags and for the contribution to rise or fall after installation.

At an operating node, a complete request pattern specifies, for every facility at every node on the path from the root through the operating node, whether the plan requests use of that particular expansion. Under each limit, the available capacity is the initial capacity plus the contributions of all requested expansions. A pattern is feasible exactly when a single permitted choice of activity levels keeps utilization at or below the available capacity under every limit simultaneously. Each node is assumed to have at least one feasible pattern.

For each distinct feasible pattern, hold all its requests fixed and find the least discounted operating cost among the permitted choices of activity levels that meet all its capacity limits. The cost is the sum, over activities, of each activity level multiplied by its discounted unit cost. This minimum is assumed finite and attained for every feasible pattern, even at a node with probability zero. The node’s finite list of plans contains exactly one entry per distinct feasible pattern. Each entry records the pattern, one choice of activity levels attaining the minimum, and its cost. If several choices attain the minimum, any one may be recorded.

## Expansion grants, plan selection, and cost

The finite binary linear master problem has two kinds of yes-or-no decisions at each node. For each facility, the planner decides whether to grant an expansion there. For each plan on the node’s list, the planner decides whether to select it. Exactly one complete plan must be selected at each node.

Every expansion requested by a selected plan must be granted for the specified facility at the specified expansion node. The same grant decision applies to the selected plan at the expansion node and to every selected plan at its descendants. If any of those plans requests the expansion, the grant is required. If none requests it, the planner may grant or decline it.

The planner minimizes expected discounted total cost. Count each granted expansion’s discounted cost once, weighted by the probability of reaching its grant node, regardless of how many plans use it. Add the selected plan’s minimum discounted operating cost at each node, weighted by the probability of reaching that operating node. A node with probability zero contributes zero to both costs and must still satisfy every feasibility, grant, and plan selection requirement.

## Scope and numerical instances

This problem uses the general multiple-expansion master problem on pages 10–11 of the 2005 author manuscript. The 2009 journal article calls the same master SV-MP on page 1275. The application supplies the operating set in (11). The solver accepts operating sets defined by rational linear constraints and bounds on continuous, integer or binary variables. For explicit columns, it checks coverage and conditional optimality. For this batch, fallback service meets demand for every request word. The number of requested units determines its exact minimum operating cost, covering the full index set at each node.

The ten synthetic cases use one expandable facility and two activities with distinct operating costs that jointly meet demand. Their small, medium and large trees span five, ten and sixteen stages, respectively. The complete request columns are represented exactly. Small cases are also materialized and solved by Gurobi. The medium and large cases use exact dynamic programming on the same mathematical model. The journal article gives its application-specific distribution-network model CF-E in equations (42)–(50) on page 1278.
