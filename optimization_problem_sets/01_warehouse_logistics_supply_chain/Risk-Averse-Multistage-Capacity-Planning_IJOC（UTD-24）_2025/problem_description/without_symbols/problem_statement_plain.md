# Risk-averse multistage capacity planning under uncertain demand

The required solution is a multistage policy. Report acquisitions and service allocations for each observed demand history, one cost threshold shared by the children of each nonterminal node, and an excess cost for each nonroot node. Use these decisions and the unconditional node probabilities to report the risk-adjusted total cost. Expansion may differ between histories observed in the same period.

A service provider must meet demand at customer sites using resources held at its facilities. The numbers of sites, facilities and planning periods are positive integers. In each period, the provider first observes demand at every site. It then decides how many resource units to acquire at each facility and how much service each facility will deliver to each site. A new unit can serve customers immediately and stays at the facility for all later periods. The provider seeks a policy that accounts for both average costs and the risk of high costs in each period.

## Demand histories and decisions

Each site's demand is a nonnegative real quantity. Demand is known for the first period. Later demands have a known finite discrete joint distribution that allows dependence across sites and periods.

A scenario tree records the information available when the provider acts. Its single root represents the first period. Each node represents the entire demand history through its period, including current demand. Each node after the root has one parent in the preceding period. The children of a parent represent distinct next-period demand outcomes following that parent's history. The leaves are exactly the final-period nodes. The path to the root contains only the root, and the path to each child extends its parent's path by that child. Each path from the root to a leaf is a complete scenario.

Scenarios with the same observed history share a node, its decisions and its period cost. Equal current demands following different earlier histories can lead to different decisions. In the first period all scenarios share one history. By the final period the observed history identifies the complete scenario.

Each leaf has a probability between zero and one inclusive, and the leaf probabilities sum to one. The unconditional probability of reaching a parent is the sum of the unconditional probabilities of its children. The root therefore has probability one, and the node probabilities in each period sum to one. At a parent with positive probability, a child's conditional probability is its unconditional probability divided by the parent's probability. All children of a zero-probability parent have probability zero. Every supplied node must satisfy its applicable constraints, including nodes with zero probability.

## Capacity, service and cost

At each node, acquisitions are nonnegative whole numbers, and service allocations are nonnegative continuous quantities. At the root, each facility holds exactly the units it acquires there. At every later node, it holds all the units it held at the parent plus its current acquisitions.

In each period, a facility has a finite, strictly positive service capacity per resource unit and a maintenance rate per unit held. It also has a service rate for each customer site, charged per unit of demand it serves there. Maintenance and service rates are finite real numbers and may be negative, zero or positive. All histories in a period use the same capacities and rates.

Allocations, service rates and the entries used to check demand and capacity follow the same order, first by facility and then by site. Each allocation counts in full toward service at its destination site alone. At each site, total service from all facilities must equal realized demand exactly, including when demand is zero. Each allocation also uses capacity at its supplying facility alone. For each facility, total service across all sites divided by its current capacity per unit must be no greater than the number of units it holds.

The full period cost includes maintenance on every unit held, including units acquired that period, at each facility's current rate. It also includes the amount served by each facility at each site multiplied by the current service rate for that pair. Every period uses its own allocations, including the penultimate period when one exists.

## Conditional risk and objective

Each period after the first has a fixed risk weight between zero and one inclusive. Its confidence level is strictly between zero and one, even when the risk weight is zero. For a given policy, count the full root cost once. For each later period, evaluate the full period cost separately at each positive-probability history in the preceding period. Using the conditional probabilities of its children, weight the conditional mean cost by one minus the current risk weight and the conditional value-at-risk by the current risk weight. Average these combined values using the unconditional probabilities of the preceding histories. Add the result for each later period to the root cost.

To compute conditional value-at-risk at such a history, take any real cost threshold. For each child, count the amount by which its full period cost exceeds the threshold, counting zero when its cost is at or below the threshold. Average these amounts using the conditional child probabilities. Divide that average by the upper-tail probability, which is one minus the confidence level, and add the threshold. Conditional value-at-risk is the minimum of this result over all real thresholds.

One minimizing threshold is the smallest cost at which the conditional probability of incurring that cost or less reaches or exceeds the confidence level. To evaluate the upper tail at this quantile, include the full conditional probability of every cost strictly above it, at its realized cost. At the quantile itself, include only the cumulative conditional probability through the quantile less the confidence level, valued at the quantile cost. Divide the resulting probability-weighted cost by the upper-tail probability. If no positive probability lies strictly above the quantile, conditional value-at-risk equals the quantile.

In the scenario-tree formulation, each nonleaf node chooses one unrestricted real threshold using its observed history, before the next demand is known. All its children share that threshold. Each child, after observing its demand, chooses its own nonnegative continuous excess. The excess plus the parent's threshold must be at least the child's full period cost. When the probability-weighted objective coefficient of the excess is zero, the excess may exceed its lower bound without increasing the objective.

The provider chooses acquisitions, allocations, thresholds and excesses to minimize the sum of these contributions, using unconditional node probabilities throughout.

- Count the full root cost. At every other node, count its full period cost multiplied by its probability and by one minus its current period's risk weight. This weighting applies to both maintenance and service.
- At each nonleaf, count its threshold multiplied by its probability and by the **next period's** risk weight. Only nonleaf nodes have thresholds.
- At each nonroot node, count its excess multiplied by its probability and by the **current period's** risk weight, divided by one minus the current period's confidence level. Only nonroot nodes have excesses.

A period with risk weight one uses conditional value-at-risk alone. When all risk weights are zero, the objective is to minimize expected total cost. With a single planning period, the root is also a leaf, there are no thresholds or excesses, and the objective consists solely of the full root cost.
