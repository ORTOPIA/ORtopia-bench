# Fixed-route feeder bus design without schedule coordination

## Scenario and decisions

A transit agency designs fixed-route bus service connecting a trunk-line rail terminal to a catchment on a dense street grid. The catchment is symmetric, so the model represents one quarter of it as a closed rectangle with the terminal at the origin. Feeder buses pick up or drop off passengers along the transverse direction and travel without stops along the longitudinal direction to or from the terminal. Demand can vary by location and direction. Feeder headways are regular at each line location, and feeder and trunk schedules operate without coordination.

Passengers use the nearest stop on the closest line. They arrive randomly at feeder stops without consulting a timetable. The next bus takes everyone waiting at a feeder stop or at the terminal, subject to the design's capacity rules. The agency knows the two time-invariant demand fields and the operating and cost inputs when it makes the design. The arrival-process distribution and initial and final operating states are unspecified. Costs are measured in equivalent hours for one hour of operation. Fares are excluded as transfers between passengers and the agency.

## Sets and indices

- `\Omega` is the modeled service region. Construct it from the full longitudinal interval from zero through `L` and the full transverse interval from zero through `W`, including all boundaries.
- `x` is the longitudinal coordinate, from zero through `L`. It indexes line spacing, both directional headways, and every pointwise constraint.
- `y` is the transverse coordinate, from zero through `W`. Together with `x`, it indexes demand and stop spacing.
- `z` is the transverse integration coordinate for onboard demand. At a given `y`, it ranges from that location through `W`.
- `r` indexes exactly two service directions. `p` denotes collection from the catchment to the terminal. `d` denotes distribution from the terminal to the catchment.

## Given parameters

- `L` and `W` are the longitudinal length and transverse width in kilometers. Both are finite and strictly positive.
- `\lambda_p(x,y)` and `\lambda_d(x,y)` are the collection and distribution demand densities in passengers per square kilometer per hour. Each can be any continuous, nonnegative, time-invariant field on `\Omega`, including an identically zero field. Each direction has its own supplied density. Benchmark demand profiles and walking exclusions are experimental inputs.
- `H_t` is the finite, strictly positive trunk headway in hours. `H_{\min}` and `H_{\max}` are the finite minimum and maximum feeder headway limits in hours. For feasibility, `H_{\max}` must be at least as large as both `H_{\min}` and `H_t`. Equality is allowed. The feeder headway decisions themselves must be strictly positive.
- `K` is the finite scalar bus capacity supplied to the spatial problem, measured in passengers per vehicle and shared by both directions. Feasibility requires a nonnegative capacity. If either demand density is positive anywhere in `\Omega`, feasibility requires strictly positive capacity.
- `v_W` and `v_I` are the walking speed and bus cruise speed in kilometers per hour. Both are finite and strictly positive.
- `\tau_0` is the fixed time loss in hours per stop for deceleration, acceleration, and door operation. `\tau_a` and `\tau_b` are the alighting and boarding times in hours per passenger, respectively. All three are finite and nonnegative.
- `t_{f-t}` is the feeder-to-trunk transfer delay per passenger, including transfer walking time. `t_{t-f}` is the trunk-to-feeder transfer delay per passenger. Both are finite and nonnegative and are measured in hours per passenger. Their values may differ.
- `\theta` is the average value of time in currency per hour. It is finite and strictly positive. `\pi_s` is the amortized infrastructure cost in currency per stop per operating hour. It is finite and nonnegative.
- Supply both vehicle rates directly for the evaluated capacity, or use the Appendix D specification below.
- Under Appendix D, `a_m`, `b_m`, and `c_m` are finite real coefficients for the bus-time cost rate. They are its intercept, its coefficient per unit of capacity, and its coefficient per unit of value of time, respectively. `a_v` and `b_v` are the finite real intercept and capacity coefficient for the bus-distance cost rate. In this specification the coefficient values are supplied as data, with the admissibility requirements on the resulting rates given below.

## Derived parameters

- `\pi_m` is the bus-time cost in currency per vehicle-hour. Under Appendix D, add `a_m`, the product of `b_m` and `K`, and the product of `c_m` and `\theta`.
- `\pi_v` is the bus-distance cost in currency per vehicle-kilometer. Under Appendix D, add `a_v` to the product of `b_v` and `K`. Both `\pi_v` and `\pi_m` must be finite and nonnegative at each capacity evaluated.
- `\Lambda_{rx}(x)` is directional hourly demand per kilometer of swath width across the whole stopping segment. For each `r` and each `x`, hold `x` fixed and integrate the density for `r` over `y` from zero through `W`. The collection and distribution results are `\Lambda_{px}(x)` and `\Lambda_{dx}(x)`.
- `\Lambda_{rxy}(x,y)` is directional hourly onboard flow per kilometer of swath width at a location in `\Omega`. For each `r`, hold `x` fixed and integrate the density for `r` over `z` from `y` through `W`. The two results are `\Lambda_{pxy}(x,y)` and `\Lambda_{dxy}(x,y)`. At the transverse origin, each equals the corresponding full-line demand per unit width. At `W`, each is zero. Both the full-line and onboard demand functions are continuous and nonnegative on their respective domains.
- `\Lambda_r` is total hourly demand for direction `r`. Integrate the corresponding density over `\Omega`, or equivalently integrate `\Lambda_{rx}(x)` over the full longitudinal interval. `\Lambda_p` and `\Lambda_d` are the two directional totals. Their sum is `\Lambda`. All these totals are finite and nonnegative.

## Decision variables

- `S_I(x)` is the spacing between feeder lines, in kilometers. It is a strictly positive, integrable real-valued function on the full longitudinal interval.
- `B(x,y)` is the spacing between feeder stops, in kilometers. It is a strictly positive, integrable real-valued function on `\Omega`.
- `H_{Ip}(x)` and `H_{Id}(x)` are the regular collection and distribution feeder headways in hours. Each is a strictly positive, integrable real-valued function on the full longitudinal interval and satisfies the applicable pointwise limits below.

The spacing functions have no separate numerical bounds or prescribed endpoint values. The capacity constraints restrict line spacing jointly with the headways. At each supplied `K`, the agency chooses the four spatial functions together. In the outer vehicle-size decision, the agency first supplies a candidate `K` and then evaluates the spatial problem at that capacity using the rates derived for it. The outer admissible capacity set, range, and integrality status are unspecified.

## Objective

At the supplied capacity `K`, choose `S_I(x)`, `B(x,y)`, `H_{Ip}(x)`, and `H_{Id}(x)` to minimize the one-hour generalized cost `GC`. It adds the three agency costs `C_S`, `C_{vk}`, and `C_{vh}` and the three passenger costs `C_A`, `C_W`, and `C_T`. `C_S` refers to the stop infrastructure cost `C_s`. The costs and fleet quantities are calculated from the design and the inputs.

In all area integrals below, integrate first along `y` from zero through `W` and then along `x` from zero through `L`. In longitudinal integrals, use the full interval from zero through `L`. Evaluate each spatial function at the current location in its own domain. Positive, integrable spacing and headway functions alone do not guarantee finite reciprocal integrals. Distinguish finite objective evaluations from divergent integrals or undefined cost expressions.

### Passenger access and egress

For `C_A`, take one quarter of the sum of `S_I(x)` and `B(x,y)` as the mean walking distance at each location. Divide by `v_W`, weight by the combined local density from `\lambda_p(x,y)` and `\lambda_d(x,y)`, and integrate over `\Omega`.

### Passenger waiting and transfers

`C_W` adds the collection cost `C_{Wp}` and the distribution cost `C_{Wd}`.

- For `C_{Wp}`, add four per-passenger times at each location. Feeder-stop waiting is half of `H_{Ip}(x)`. Terminal alighting delay is half of `\tau_a` times the collection load per bus, obtained by multiplying `\Lambda_{px}(x)` by `S_I(x)` and `H_{Ip}(x)`. The other two times are `t_{f-t}` and trunk waiting of half of `H_t`. Weight the total by `\lambda_p(x,y)` and integrate over `\Omega`.
- For `C_{Wd}`, add `t_{t-f}`, feeder waiting of half of `H_{Id}(x)`, and the terminal boarding delay. The boarding delay is half of `\tau_b` times the distribution demand for the line swath during one trunk headway. Obtain that demand by multiplying `\Lambda_{dx}(x)` by `S_I(x)` and `H_t`. Weight the total by `\lambda_d(x,y)` and integrate over `\Omega`.

### Passenger in-vehicle time

`C_T` adds cruising time `C_{T1}`, fixed stop delay `C_{T2}`, and passenger-service delay `C_{T3}`.

- For `C_{T1}`, add the longitudinal and transverse distances `x` and `y` and divide by `v_I`. Weight this per-passenger cruising time by the combined density from `\lambda_p(x,y)` and `\lambda_d(x,y)` and integrate over `\Omega`.
- For `C_{T2}`, add the onboard flows `\Lambda_{pxy}(x,y)` and `\Lambda_{dxy}(x,y)` at each location. Divide by `B(x,y)` to account for stop frequency along the line and multiply by the fixed stop loss `\tau_0`. Integrate over `\Omega`.
- For `C_{T3}`, use two contributions at each location. In collection, obtain onboard passengers per bus by multiplying `\Lambda_{pxy}(x,y)` by `S_I(x)` and `H_{Ip}(x)`. Multiply that load by the boarding time `\tau_b` and the local collection density `\lambda_p(x,y)`. In distribution, obtain onboard passengers per bus by multiplying `\Lambda_{dxy}(x,y)` by `S_I(x)` and `H_{Id}(x)`. Multiply that load by the alighting time `\tau_a` and the local distribution density `\lambda_d(x,y)`. Add the two contributions and integrate over `\Omega` to account for the delays experienced by passengers already on board.

### Agency costs and required fleet

- For `C_s`, obtain local stop density by multiplying the reciprocals of `S_I(x)` and `B(x,y)`. Integrate over `\Omega`, multiply by `\pi_s`, and divide by `\theta`.
- For `C_{vk}`, the distance traversed by one bus in one direction at `x` is the full stopping length `W` plus the nonstop distance `x`. At each `x`, divide that distance by `S_I(x)` and multiply by the sum of the two service frequencies, the reciprocals of `H_{Ip}(x)` and `H_{Id}(x)`. Integrate along the longitudinal interval, multiply by `\pi_v`, and divide by `\theta`.
- For `C_{vh}`, multiply the continuous fleet requirement `V_h` by `\pi_m` and divide by `\theta`. The fleet requirement adds `V_{h1}`, `V_{h2}`, and `V_{h3}`.
- For `V_{h1}`, obtain one-direction cruising time at each `x` by adding `W` and `x` and dividing by `v_I`. Divide that time by `S_I(x)`, multiply by the sum of the reciprocals of `H_{Ip}(x)` and `H_{Id}(x)`, and integrate along the longitudinal interval.
- For `V_{h2}`, divide the fixed stop loss `\tau_0` by both `S_I(x)` and `B(x,y)` at each location. Multiply by the sum of the reciprocals of `H_{Ip}(x)` and `H_{Id}(x)` and integrate over `\Omega`. This accounts for fleet time lost to fixed stop operations in both directions.
- For `V_{h3}`, add the per-passenger alighting and boarding times `\tau_a` and `\tau_b` and multiply by the combined hourly demand `\Lambda`. This accounts for fleet time spent serving passengers.

## Constraints

### Collection capacity (15c)

At every `x` from zero through `L`, multiply `\Lambda_{px}(x)` by `S_I(x)` and `H_{Ip}(x)` to obtain the collection load per bus. That load must be at most `K`. When the directional line demand is zero at a location, the load is zero and this constraint there only requires nonnegative capacity.

### Distribution capacity (15d)

At every `x` from zero through `L`, multiply `\Lambda_{dx}(x)` by `S_I(x)` and `H_{Id}(x)` to obtain the distribution load per bus. That load must be at most `K`. When the directional line demand is zero at a location, the load is zero and this constraint there only requires nonnegative capacity.

### Collection headway limits (15e)

At every `x` from zero through `L`, `H_{Ip}(x)` must be at least `H_{\min}` and at most `H_{\max}`. Both bounds are inclusive, subject to the strictly positive headway domain. These limits apply even at locations with zero collection demand.

### Distribution headway limits (15f)

At every `x` from zero through `L`, `H_{Id}(x)` must be at least the larger of `H_{\min}` and `H_t`, and at most `H_{\max}`. Both bounds are inclusive. Thus distribution buses cannot run at shorter intervals than the trunk service. If the distribution lower bound exceeds `H_{\max}`, the model is infeasible. These limits also apply at locations with zero distribution demand.
