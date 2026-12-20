# Indivisible Freight Routing with Fixed Link Activation Costs

A transport operator must move multiple commodities through a directed transport network while deciding which transport arcs to activate. The network comprises nodes and directed arcs. Each commodity has a specified origin, destination, and strictly positive demand. Its entire demand must travel together along one origin-to-destination path rather than being divided across paths. Different commodities may share transport arcs.

The operator knows each arc’s transport cost per unit, fixed activation cost, and available capacity, all of which are nonnegative. Each commodity can choose from its complete collection of feasible origin-to-destination paths, and the arcs used by a path form its arc collection.

Exactly one path must be selected for each commodity. A path-selection status is one for a selected path and zero otherwise. An arc’s activation status likewise has only the two possibilities one and zero, meaning active and inactive. For each commodity and each arc, the number of that commodity’s selected paths containing the arc cannot exceed the arc’s activation status. Thus any arc used by a commodity must be active, although an active arc may remain unused.

The load on an arc is the sum of the full demands of all commodities whose selected paths contain that arc. This total must not exceed the arc’s capacity multiplied by its activation status: an active arc offers its stated capacity, whereas an inactive arc carries nothing. Commodity demand cannot be reduced to overcome insufficient capacity. If any commodity has no available path, or all commodities cannot be transported together within these capacities, no arrangement satisfies the requirements.

The operator wants the sum of transport expense and fixed activation expense to be as low as possible. Each commodity’s transport expense is its entire demand multiplied by the sum of unit transport costs on its selected path. The expenses for all commodities are added, together with one fixed charge for each active arc. That charge is not repeated when several commodities use the same arc, and an active but unused arc is still charged.
