# Scheduling Locker Deliveries and Empty Drone Repositioning

A drone operator serves a given set of locker sites. A given labelled delivery-task collection is supplied, and each task requires one loaded flight from its given origin to its given destination, with a given release time. Different tasks may share the same origin and destination but must remain separate tasks. Each site has a given initial parked-drone count and parking capacity no smaller than that initial count. Supplied flight distances are in kilometres. Any ordered pair of different sites is a candidate empty flight.

Choose a nonnegative integer empty-flight count for every such ordered pair. At each site, form its loaded-flight departure surplus by counting required departures less required arrivals. Add the departure surplus of all chosen empty flights, counting each outgoing empty flight positively and each incoming one negatively. This combined surplus must lie between initial parked count less parking capacity and initial parked count. Equivalently, initial parked count less this combined surplus is the final parked count and must lie between zero and capacity.

Consider every nonempty subset of sites with zero initial drones that touches at least one required task and has no required-task flight crossing between it and its complement. At least one selected empty flight must cross that subset boundary in either direction, counting multiplicities. The operator seeks the smallest empty-flight distance, obtained by multiplying each ordered pair’s distance by its empty-flight count and adding across pairs.

A complete operational plan must execute every labelled loaded task exactly once and exactly the selected number of empty flights of every pair. Each flight uses a drone actually present at its origin, no drone’s flights overlap, departure respects release and loading readiness, and parked counts remain between zero and site capacity at all times.

Loading can begin only after task release and drone availability. Loading and unloading each take the same given number of seconds for a loaded flight. Empty flights have zero release time and no handling time. Departure follows loading. Flight time in seconds equals one thousand times the distance in kilometres divided by the given positive speed in metres per second. The drone is available for its next flight after arrival and unloading.

Total distance equals the empty-flight distance plus the sum of the distances of all loaded tasks.
