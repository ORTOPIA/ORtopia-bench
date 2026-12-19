# Partitioning a Network into Groups with Short Internal Paths

A network organizer must divide all vertices of a finite undirected network, whose connections are given, into groups. The permitted diameter limit is a positive integer. For a candidate group, retain exactly its vertices and the connections whose two ends both lie in that group. The shortest connection paths between its members must then have maximum length no greater than the diameter limit. A path that leaves the group to pass through an outside vertex cannot be used to make the group acceptable.

The complete finite family of admissible groups and every vertex’s membership in every candidate group are supplied. When candidates are obtained from the network, this family consists of all vertex subsets whose induced internal network has diameter within the permitted limit. The choice uses this complete family, rather than replacing it with a sampled or shortened list. No restriction to a particular small set of diameter values or network sizes is added.

For each candidate group, the organizer chooses a selection state equal to zero or one. For every vertex, the selection states of all candidate groups containing that vertex must sum to exactly one. Every vertex therefore belongs to one selected group, without omission or overlap between selected groups. A candidate is selected as a whole, not fractionally, and cannot be selected repeatedly.

The organizer seeks the fewest selected groups: add one for every candidate whose selection state is one, with the same unit charge for every candidate. All permitted internal-path checks are already embodied in the complete candidate family, so the task is to select an exact partition from those candidates while keeping the group count as low as possible.
