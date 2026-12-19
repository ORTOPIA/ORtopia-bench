# Fixed-route feeder bus design without schedule coordination

## Service region and design decisions

A transit agency designs fixed-route feeder bus service between a trunk-line rail terminal and its catchment on a dense street grid. By symmetry, the model covers one quarter of the catchment. This quarter is a closed rectangle with the terminal at the corner where both coordinates are zero. The longitudinal coordinate runs from zero to the full length, and the transverse coordinate runs from zero to the full width, with all edges included. The length and width are finite and strictly positive and are measured in kilometers. Buses stop along the transverse segment to collect or distribute passengers and run nonstop along the longitudinal segment to or from the terminal. Headways are regular at each line location, and the feeder and trunk timetables are uncoordinated.

Passengers use the nearest stop on the closest line. They arrive randomly at feeder stops without consulting a timetable. The next bus carries everyone waiting for it at the terminal or at a feeder stop, subject to the per-bus capacity constraints. The agency knows the demand fields and the operating and cost inputs when it designs the service. The arrival-process distribution and the initial and final operating states are unspecified.

For a supplied finite vehicle capacity, measured in passengers per vehicle and shared by both directions, the agency jointly chooses line spacing, collection headway, distribution headway, and stop spacing. Line spacing and the two headways are strictly positive, integrable real-valued functions of longitudinal position on the entire closed longitudinal interval. Stop spacing is a strictly positive, integrable real-valued function of both coordinates on the entire closed rectangle. Spacings are measured in kilometers and headways in hours. The function domains and the capacity constraints below govern spacing values, including at the boundaries. In the outer vehicle-size decision, the agency first supplies a candidate capacity and then evaluates the spatial design at that capacity. The admissible set, range, and integrality status of the outer capacity decision are unspecified.

## Inputs and demand quantities

Collection carries passengers from points in the region to the terminal. Distribution carries passengers from the terminal to points in the region. The given demand density for each direction is continuous, nonnegative, and time-invariant throughout the closed region, in passengers per square kilometer per hour. Either density may vanish locally or throughout the region.

For each direction and at every longitudinal position, integrate its demand density across the full transverse width to obtain the full-line demand per unit of service-swath width. To obtain the onboard flow per unit of service-swath width at any point, hold the longitudinal position fixed and integrate the same density from that point's transverse position to the outer transverse edge. These two quantities are continuous and nonnegative on their respective domains. At transverse position zero, the onboard flow equals the full-line demand per unit of width. At the outer transverse edge, the onboard flow is zero. Integrate the full-line demand per unit of width over the longitudinal interval to obtain the directional hourly total. The two directional hourly totals sum to the combined hourly demand.

The trunk headway is finite and strictly positive. The feeder headway lower and upper limits are finite. All three quantities are measured in hours. Walking speed and bus cruise speed are finite and strictly positive, in kilometers per hour. The fixed time loss per stop covers deceleration, acceleration, and door operation. Alighting and boarding times are measured in hours per passenger. The transfer delay from feeder to trunk includes transfer walking time. The transfer delay from trunk to feeder is a separate input. Both transfer delays are measured in hours per passenger. All stop, alighting, boarding, and transfer times are finite and nonnegative.

The average value of time is finite and strictly positive, in currency per hour. The amortized stop infrastructure rate is finite and nonnegative, in currency per stop per operating hour. The two vehicle rates may be supplied directly for the capacity under evaluation. Alternatively, Appendix D gives the vehicle-time rate as the sum of a base coefficient, a second coefficient multiplied by vehicle capacity, and a third coefficient multiplied by the average value of time. It gives the vehicle-distance rate as the sum of its own base coefficient and its own capacity coefficient multiplied by vehicle capacity. For the Appendix D calculation, supply five finite real coefficients and use the capacity under evaluation. The vehicle-time rate is in currency per vehicle-hour and the vehicle-distance rate is in currency per vehicle-kilometer. Both rates must be finite and nonnegative at that capacity.

## Capacity and headway constraints

The following constraints apply at every longitudinal position, including both endpoints.

- The collection load per bus is the full-line collection demand per unit of service-swath width multiplied by the local line spacing and the local collection headway. This load must be at most the supplied capacity.
- The distribution load per bus is the full-line distribution demand per unit of service-swath width multiplied by the local line spacing and the local distribution headway. This load must be at most the supplied capacity.
- The collection headway must be at least the feeder lower limit and at most the feeder upper limit.
- The distribution headway must be at least the larger of the feeder lower limit and the trunk headway, and at most the feeder upper limit. Distribution buses therefore run at intervals at least as long as the trunk headway.

When full-line demand in a direction is zero at a given position, the corresponding capacity constraint requires only that the capacity be at least zero. If either directional density is positive anywhere in the closed region, feasibility requires strictly positive capacity. Both headway bounds for each direction still apply where demand vanishes. The bounds are inclusive, subject to the strictly positive headway domains. Feasibility requires the larger of the feeder lower limit and the trunk headway to be at most the feeder upper limit.

## One-hour generalized cost

At the supplied capacity, choose the four spatial functions to minimize the sum of stop infrastructure, vehicle-distance, vehicle-time, access and egress, waiting and transfer, and in-vehicle costs. All costs are expressed in equivalent hours for one hour of operation. Fares are excluded as transfers between passengers and the agency. Evaluate line spacing and headways at the longitudinal position in question, and evaluate stop spacing and other quantities that depend on both coordinates at the point in question. For each area integral, integrate first across the full transverse width and then over the full longitudinal length. Even with strictly positive, integrable design functions, integrals involving reciprocals may diverge. Objective evaluation distinguishes finite costs, divergent integrals, and undefined expressions.

### Passenger costs

For access and egress, take one quarter of the sum of the local line spacing and stop spacing as the mean walking distance. Divide by walking speed, multiply by the sum of the two local demand densities, and integrate over the region.

Waiting and transfer cost is the sum of the two directional costs.

- For collection, add half the collection headway, the terminal alighting delay, the feeder-to-trunk transfer delay, and half the trunk headway. The terminal alighting delay is the alighting time per passenger multiplied by half the collection load per bus. Multiply the sum of the four times by the local collection demand density and integrate over the region.
- For distribution, add the trunk-to-feeder transfer delay, half the distribution headway, and the terminal boarding delay. To compute the boarding delay, multiply the full-line distribution demand per unit of service-swath width by the local line spacing and the trunk headway. Multiply half of this accumulated demand by the boarding time per passenger. Multiply the sum of the three times by the local distribution demand density and integrate over the region.

In-vehicle cost is the sum of cruising time, fixed stop losses, and delays to passengers already on board.

- For cruising time, add the longitudinal and transverse distances from the terminal and divide by bus cruise speed. Multiply by the sum of the two local demand densities and integrate over the region.
- For fixed stop losses, add the collection and distribution onboard flows per unit of service-swath width and divide by the local stop spacing. Integrate over the region and multiply the resulting integral by the fixed time loss per stop. The reciprocal of stop spacing is the number of stops per unit distance along a line.
- For delays to passengers already on board, compute the collection contribution by multiplying the boarding time per passenger, local line spacing, collection headway, local collection demand density, and collection onboard flow per unit of service-swath width. Compute the distribution contribution by multiplying the alighting time per passenger, local line spacing, distribution headway, local distribution demand density, and distribution onboard flow per unit of service-swath width. Add the two contributions and integrate over the region.

### Agency costs and required fleet

- For stop infrastructure cost, take the reciprocal of the product of the local line spacing and stop spacing to obtain local stop density. Integrate it over the region and multiply by the amortized stop infrastructure rate divided by the average value of time.
- For vehicle-distance cost, add the full transverse width to the longitudinal distance from the terminal to obtain the one-way distance along the full stopping segment and the nonstop leg. At each longitudinal position, divide that distance by the local line spacing and multiply by the sum of the collection and distribution service frequencies. Each frequency is the reciprocal of its directional headway. Integrate over the full longitudinal interval and multiply by the vehicle-distance rate divided by the average value of time.
- For vehicle-time cost, multiply the continuous fleet requirement by the vehicle-time rate and divide by the average value of time. The fleet requirement is the sum of the cruising, fixed-stop, and passenger-service components.
  - For the cruising component, divide the one-way distance at each longitudinal position by the product of local line spacing and bus cruise speed. Multiply by the sum of the two directional service frequencies and integrate over the full longitudinal interval.
  - For the fixed-stop component, at each point multiply the fixed time loss per stop by the local stop density and the sum of the two directional service frequencies. Integrate this product over the region.
  - For the passenger-service component, add the boarding and alighting times per passenger and multiply by the combined hourly demand. This accounts for boarding and alighting in both directions.
