# Single-Bus Generation Dispatch with Individual Generator Outages

For a single period, schedule normal output for all generators connected to one bus and prepare a separate response for each listed single-generator outage. The nonempty outage list contains distinct generators and all outages have equal weight. A designated responding generator is outside that list.

Demand and generator capacities are given and nonnegative. Every output is continuous and lies between zero and the unit's capacity. Normal generation must meet demand exactly. In each outage the failed generator produces zero, the responder adds a signed continuous adjustment to its normal output and every other unit keeps its normal output. Generation plus nonnegative continuous shortage must meet the same demand. There are no additional independent bounds on adjustment or shortage.

Each generator's normal cost is its squared output times its quadratic coefficient plus its output times its linear coefficient. Use the same convention for shortages with common penalty coefficients. Quadratic coefficients are positive and linear coefficients are nonnegative. Apply all coefficients directly. There is no separate charge for outage generation or adjustment. Choose normal outputs, adjustments and shortages to minimize normal generation cost plus the arithmetic mean of shortage costs over outages.
