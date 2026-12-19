# Joint bidirectional AB-type loop-corridor design

## Scenario and decision timing

A transit agency designs clockwise and counterclockwise service on a closed loop. It knows the time-invariant origin–destination demand, vehicle characteristics, and cost rates when it jointly chooses the line counts, dispatch headways, and shared stop layout. The model is a continuous approximation with integer line counts and spatially varying design functions. Passenger time and agency costs are evaluated per hour of operation.

Both directions use the same physical stops. A skip-stop bay spans two consecutive transfer stops. All lines serve transfer stops, and line assignments alternate at non-transfer stops. Dispatches in each direction cycle regularly through that direction’s lines, so the headway of an individual line is the directional dispatch headway multiplied by the directional line count. A single line provides all-stop service in its direction. Choosing one line in each direction and setting `T(x)` to one everywhere gives the stated bidirectional all-stop special case. The pointwise domain of `T(x)` applies to all line-count choices.

Passengers use the stops nearest their origins and destinations and arrive at their boarding stops randomly without consulting the schedule. Trips between non-transfer stops on different lines require one transfer. When both stops are in the same bay, passengers must backtrack and choose whichever ordering of backtracking and transfer has the lower cost. Passengers who transfer without backtracking randomly choose a transfer stop between their endpoints, distributing their flow evenly among the lines.

## Sets and indices

- `\mathcal D` is the direction set, consisting of `cw` for clockwise and `ccw` for counterclockwise. The index `d` ranges over these two directions.
- `[0,L)` is the base coordinate interval in kilometres, measured clockwise. It includes zero and excludes `L`. The coordinate `x` denotes an origin or a corridor location where a function is evaluated. The coordinate `y` denotes a destination. Both decision functions, both families of pointwise bounds, and both capacity maxima use this interval.
- `[0,L)^2` is the base domain of ordered origin–destination pairs. The dummy variable `z` serves as an origin coordinate in nested integrals. It can leave the base interval subject to the demand-copy rules below.

## Input parameters

| Symbol | Meaning and domain |
|---|---|
| `L` | Finite, strictly positive loop circumference in kilometres. |
| `H_{\min}` | Finite, nonnegative baseline vehicle separation threshold in hours. |
| `\tau` | Finite, nonnegative time loss in hours per served stop, shared by both directions. It covers boarding, alighting, deceleration, and acceleration. |
| `K` | Finite, nonnegative real-valued passenger capacity per vehicle, shared by both directions. |
| `v_w` | Finite, strictly positive walking speed in kilometres per hour. |
| `v` | Finite, strictly positive vehicle cruise speed in kilometres per hour, shared by both directions. |
| `C_t` | Finite, nonnegative time penalty in hours per transfer, with or without backtracking. |
| `\pi_k` | Finite monetary operating cost rate per vehicle-kilometre. |
| `\pi_h` | Finite monetary operating cost rate per vehicle-hour. |
| `\pi_i` | Finite amortized construction and maintenance cost rate per hour per kilometre of line. |
| `\pi_s` | Finite amortized construction and maintenance cost rate per hour per physical stop. |
| `\mu` | Finite, strictly positive passenger value of time in currency per passenger-hour. It uses the same currency as the four agency rates. |
| `\lambda(x,y)` | Given nonnegative, integrable, time-invariant, spatially slowly varying demand density on `[0,L)^2`, measured in trips per square kilometre per hour. Slow variation is qualitative. |

### Direction choice and demand at the coordinate seam

Use the signed displacement obtained by subtracting the origin coordinate from the destination coordinate. Assign the trip to `cw` when the displacement is strictly positive and at most half of `L`, or when it is at most negative half of `L`. Assign it to `ccw` when the displacement is greater than negative half of `L` and at most zero, or when it exceeds positive half of `L`. Both half-loop ties go to `cw`, and coincident coordinates go to `ccw`. These boundary assignments leave the density integrals unchanged.

For each base pair, `\lambda(x,y)` has the same value on its six specified copies. Shift either coordinate alone forward or backward by one `L`, or shift both coordinates forward by one `L` or both backward by one `L`. Evaluate a pair in any of these copies using the corresponding base pair, whose coordinates are unique under the half-open convention. This rule covers the directional origin, destination, and baseline on-board integrals. A bay window can reach beyond the seven domains consisting of the base and the six copies. Where its integral needs demand values outside these domains, the model leaves those values unspecified.

### Directional quantities derived from demand

- **Origin density `P_d(x)`.** At each base origin `x`, hold the origin fixed and integrate `\lambda(x,y)` with respect to the destination `y`. For `P_{cw}(x)`, integrate from `x` to half a loop above `x`. For `P_{ccw}(x)`, integrate from half a loop below `x` to `x`. The densities are measured in trips per kilometre per hour.
- **Destination density `Q_d(y)`.** At each base destination `y`, hold the destination fixed and integrate `\lambda(x,y)` with respect to the origin `x`. For `Q_{cw}(y)`, integrate from half a loop below `y` to `y`. For `Q_{ccw}(y)`, integrate from `y` to half a loop above `y`. The densities are measured in trips per kilometre per hour. `Q_d(x)` evaluates the same destination density at location `x`.
- **Hourly demand `\Lambda_d`.** For each `d` in `\mathcal D`, integrate `P_d(x)` over the full base interval. Integrating `Q_d(y)` over that interval gives the same total for that direction. Each total is finite and nonnegative, and the two directional totals may differ.
- **Baseline on-board flow `C_d(x)`.** At each base location `x`, integrate `\lambda(z,y)` over trips passing the location, with `y` as the inner variable and `z` as the outer variable. For `C_{cw}(x)`, take origins `z` from half a loop below `x` to `x`. For each such origin, take destinations `y` from `x` to half a loop above `z`. For `C_{ccw}(x)`, take origins `z` from `x` to half a loop above `x`. For each such origin, take destinations `y` from half a loop below `z` to `x`. These flows are measured in passengers per hour before adding backtracking. The approximation uses continuous locations in place of exact stops and is most appropriate when stop spacing is much smaller than average trip length.

## Decision variables

- `m_{cw}` and `m_{ccw}` are integer scalar line counts for clockwise and counterclockwise service, respectively. Each ranges from one through four.
- `H_{cw}` and `H_{ccw}` are strictly positive real scalars in hours, measuring the times between successive vehicle dispatches across all lines of the corresponding direction. In direction-indexed descriptions, `m_d` and `H_d` denote the corresponding count and headway. Both the counts and the headways may differ across directions.
- `s(x)` is the shared local physical stop spacing in kilometres. It is a continuous, slowly varying function on `[0,L)` and is strictly positive at every location.
- `T(x)` is a continuous, slowly varying real-valued function on `[0,L)` that approximates the number of stops in a bay. It is at least one at every location and can take fractional values. The local bay length is approximated by multiplying `T(x)` by `s(x)`.

The pointwise domains allow arbitrarily large values of both functions. Slow variation has no numerical threshold, and the decision functions are free of endpoint matching conditions.

## Design-dependent quantities

### Bay window and backtracking density

At every base location `x`, the lower endpoint `a_-(x)` and upper endpoint `a_+(x)` of the window `a_\pm(x)` are each half the local bay length from `x`, below and above it respectively. To construct the approximation `b_d(x)` for either direction, integrate `\lambda(z,y)` first over destinations `y` from the current origin `z` to the upper endpoint, then over origins `z` from the lower endpoint to the upper endpoint. The labelled bounds determine this order, while the printed differential order is inconsistent with those bounds.

For each `d` in `\mathcal D`, scale that integral by multiplying it by one less than `m_d` and by the square of one less than `T(x)`. Divide the result by the product of `m_d`, the cube of `T(x)`, and `s(x)`. This gives the modeled density of backtracking trips per kilometre per hour wherever the integral is defined. The scale factor is zero for a one-line direction or a local bay count of one. Both `b_{cw}(x)` and `b_{ccw}(x)` use the same demand integral and their own line counts. The direction rule for short counterclockwise trips suggests the opposite triangle, with destinations at or below their origins. The intended counterclockwise region remains unresolved, and the selected construction follows the line-count substitution.

### Commercial speed

At every base location `x` and for every `d` in `\mathcal D`, `v_d(x)^{-1}` is the vehicle travel time per kilometre including stop losses. To find the modeled number of stops served per bay, divide one less than `T(x)` by `m_d` and add one for the transfer stop. Multiply that number by `\tau` and divide by the local bay length to obtain the stop loss per kilometre. Add it to the reciprocal of `v`. This construction uses each direction’s own line count.

## Objective (14a)

Jointly choose `m_{cw}`, `m_{ccw}`, `H_{cw}`, `H_{ccw}`, `s(x)`, and `T(x)` to minimize the hourly generalized cost `GC`, measured in passenger-hour equivalents per hour of operation. Add the four passenger components and the four agency components below. Every full-corridor integral uses the base interval `[0,L)`. The pointwise bounds alone do not guarantee finite objective integrals.

### Access and egress time `UT_a`

At each `x`, add the origin and destination densities `P_d(x)` and `Q_d(x)` over both directions in `\mathcal D`. Multiply the result by `s(x)` and divide by four times `v_w`. Integrate along the corridor to account for walking at both ends of trips.

### Waiting time `UT_w`

For each `d` in `\mathcal D`, multiply `H_d` and `\Lambda_d` by one less than twice `m_d`, then halve the result. Add the two directional amounts to obtain the baseline for waiting at origin and transfer stops.

Subtract the full-corridor integral of the following local correction, added over directions. For each `d`, multiply one less than `m_d` by `H_d` and by the sum of `P_d(x)` and `Q_d(x)`, then divide by twice `T(x)`. This reduces waiting where the endpoint densities encounter the transfer-stop pattern.

Add the full-corridor integral of the signed backtracking adjustment. Take the counterclockwise individual-line headway less the clockwise individual-line headway, and halve this difference. Multiply it by the clockwise density `b_{cw}(x)` less the counterclockwise density `b_{ccw}(x)`.

### In-vehicle time `UT_v`

At each `x`, multiply `C_{cw}(x)` and `C_{ccw}(x)` separately by the clockwise reciprocal commercial speed `v_{cw}(x)^{-1}` and add the two contributions. The baseline thus uses `m_{cw}` in the stop-delay coefficient for both flows. Using the counterclockwise speed for the second contribution would change the coefficient when line counts differ. The selected objective retains the clockwise coefficient there.

For the additional ride time, add `v_{cw}(x)^{-1}` and `v_{ccw}(x)^{-1}`, multiply by the local bay length, and take one sixth of the result. This gives the extra time per backtracking trip, with the respective directional line counts in the two speeds. Multiply this extra time by the sum of `b_{cw}(x)` and `b_{ccw}(x)`. Integrate the baseline and additional ride-time contributions over the corridor.

### Transfer penalty `UT_t`

For each `d` in `\mathcal D`, use a share obtained by dividing one less than `m_d` by `m_d`. Multiply the share by `\Lambda_d` and add the two directions’ amounts to obtain the initial transfer count. At each `x`, add `P_d(x)` and `Q_d(x)` for each direction, apply that direction’s share, and add the resulting directional amounts. Scale the local total by one less than twice `T(x)` divided by twice the square of `T(x)`. Integrate this correction over the corridor and subtract it from the initial count. Apply `C_t` to the remaining count to obtain the modeled hourly transfer-penalty approximation.

### Distance-based operating cost `AC_K`

Add the reciprocals of `H_{cw}` and `H_{ccw}` and multiply by `L` to obtain the hourly vehicle distance over both directions. Apply `\pi_k` and divide by `\mu`.

### Time-based operating cost `AC_H`

At each `x`, multiply the reciprocal of `H_d` by `v_d(x)^{-1}` for each `d` in `\mathcal D`, using that direction’s commercial speed. Add across directions and integrate over the corridor to obtain hourly vehicle time. Apply `\pi_h` and divide by `\mu`.

### Line infrastructure cost `AC_I`

Charge `\pi_i` on the combined length of the two directional loops, each of length `L`, and divide by `\mu`. This term is fixed by the input data.

### Stop infrastructure cost `AC_S`

Integrate the reciprocal of `s(x)` over the corridor to approximate the number of shared physical stops. Apply `\pi_s` and divide by `\mu`. The resulting cost is designated `AC_s` in the stop-cost definition and `AC_S` in the objective.

## Constraints

### Directional line counts (14b)

For each direction in `\mathcal D`, the corresponding count `m_{cw}` or `m_{ccw}` must be one, two, three, or four. This bounds the number of distinct lines passengers must navigate in each direction.

### Clockwise separation (14c)

The scalar `H_{cw}` must be at least `H_{\min}` plus the applicable stop-loss allowance. The indicator `I(A)` takes the value one when its condition `A` holds and zero otherwise. For this bound the condition is that `m_{cw}` exceeds one. The allowance is therefore `\tau` with multiple clockwise lines and zero with one line. This enforces minimum separation between successive clockwise dispatches.

### Counterclockwise separation (14d)

The scalar `H_{ccw}` must be at least `H_{\min}` plus `\tau` when `m_{ccw}` exceeds one. With one counterclockwise line the indicator is zero and the lower bound is `H_{\min}`. This enforces minimum separation between successive counterclockwise dispatches.

### Clockwise capacity (14e)

At each `x` in `[0,L)`, add `b_{cw}(x)` and `b_{ccw}(x)`, multiply their sum by the local bay length determined by `T(x)` and `s(x)`, and assign half of that added flow to clockwise service. Add this share to `C_{cw}(x)`. Find the actual maximum of the resulting load over the entire half-open interval. The scalar `H_{cw}` must be no greater than `K` divided by that maximum, so vehicle capacity covers the peak modeled clockwise load.

### Counterclockwise capacity (14f)

At each `x` in `[0,L)`, add `b_{cw}(x)` and `b_{ccw}(x)`, multiply their sum by the local bay length determined by `T(x)` and `s(x)`, and assign half of that added flow to counterclockwise service. Add this share to `C_{ccw}(x)`. Find the actual maximum of the resulting load over the entire half-open interval. The scalar `H_{ccw}` must be no greater than `K` divided by that maximum, so vehicle capacity covers the peak modeled counterclockwise load.

Each capacity quotient is defined only for a finite, attained, strictly positive maximum. The half-open interval and the stated function domains permit an unattained or nonfinite peak. A zero demand density is admissible as input and can give a zero denominator. The quotient rules leave all three cases unspecified. A feasible design with defined quotients and strictly positive headways requires strictly positive `K`.

### Positive stop spacing (14g)

At every real location `x` in `[0,L)`, `s(x)` must be strictly greater than zero. This enforces positive physical separation between stops throughout the shared corridor.

### Minimum bay stop count (14g)

At every real location `x` in `[0,L)`, `T(x)` must be at least one. This supplies the lower bound on the continuous approximation to the number of stops per bay.
