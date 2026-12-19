# Single-vehicle dynamic traveling repairman problem

A dispatcher operates one mobile repair vehicle over an unbounded time horizon. Each repair request arrives with a service location and requires on-site work. The dispatcher chooses a real-time service policy to minimize the long-run expected time from a request’s arrival to completion of its on-site work.

## Service region and demand

The service region is given. It is a bounded, convex region in the Euclidean plane with finite, strictly positive area. Request locations are independent and uniformly distributed over the region. For any measurable subset of the plane, the probability that a request falls in that subset is the area it shares with the service region divided by the total area of the service region.

Requests arrive according to a Poisson process with a finite, strictly positive rate measured in arrivals per unit of time. Requests are numbered consecutively starting at one in arrival order. The vehicle may serve them in a different order. If the arrival rate is zero, no requests arrive and the objective defined by arrival number is undefined.

On-site service durations are nonnegative and independent across requests, and they follow the same given distribution. The mean duration is strictly positive. The second raw moment is the expected value of the squared duration. The fraction of time the vehicle spends on on-site work lies between zero and one, inclusive. In a stable system, this fraction equals the arrival rate multiplied by the mean on-site service duration.

## Service policy and operating constraints

The service policy is the dispatcher’s only decision. At each routing decision, the policy chooses which outstanding request to serve using only the information available to the dispatcher at that time. The dispatcher knows the stochastic description of future demand and can use information about actual requests as it becomes available. The policy may also specify where the vehicle waits when idle.

The vehicle travels between request locations at a constant speed of one unit of distance per unit of time. Once on-site service starts, the vehicle works without interruption for the request’s full service duration and can switch to another request only after completing that work.

## Objective and policy-induced times

For each request, the system time is the elapsed time from arrival to completion of on-site service. For a given policy, first take the expectation of this elapsed time over the stochastic inputs for each arrival number. Then take the limit of these expectations as the arrival number increases without bound. This limit is the steady-state system time. Minimizing it over admissible policies gives the optimal system time.

A request’s waiting time is its system time minus its on-site service duration. The steady-state waiting time is the steady-state system time minus the mean on-site service duration.

For each served request with a predecessor in service order, its travel time is the time the vehicle takes to go from the immediately preceding request’s location to its location. The request’s total service requirement is the sum of this travel time and its on-site service duration. Travel times are generally dependent. The model assumes that the expected travel times approach a steady-state limit as the arrival number increases without bound, with each request’s travel time defined by its position in service order.

This is the single-vehicle formulation in Section 2 of Bertsimas and van Ryzin (1991, p. 604).
