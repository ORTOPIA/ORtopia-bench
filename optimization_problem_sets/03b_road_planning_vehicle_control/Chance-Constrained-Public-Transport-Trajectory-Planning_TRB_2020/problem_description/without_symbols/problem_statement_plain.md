# Bus speed planning at signalized intersections

A bus plans its desired speeds up to the next stop after measuring its current position and speed. Position is in metres, time in seconds and speed in metres per second. Each step lasts two seconds. The larger of five and half the seconds remaining until scheduled arrival must be an integer and gives the number of steps. Each command is real-valued. Only the first command is applied before the next measurement.

At each step, speed changes by the difference between the desired and previous actual speeds times the step duration divided by the driver response time, which lies between 1.25 and 2.5 seconds. Position increases by the previous actual speed times the step duration. At each step end, the tracking error is the supplied timetable position minus predicted position.

Only the first command is bounded between zero and the lesser of the legal and current bottleneck speed limits. Final speed must be zero and the absolute final position error must be strictly below a given positive tolerance.

Signal timing is fixed over the horizon. Each signal has jam and discharge regions at each step end for the specified probability level. The retained open intervals or the vehicle-count selection and aggregation rules defining them are given. If the predicted position is inside a jam interval, speed must be zero. Inside a discharge interval, it must equal the critical discharge speed of that signal. Endpoints are excluded and overlapping regions impose all their conditions.

Traffic enters independently in free flow, with no queue spillback. The influence of the bus on the given triangular flow-density relation is negligible. Each signal has a stop line, cycle length, time origin and offsets for the start and end of red. Each constant-flow scenario has an arrival rate equal to the vehicle count divided by the cycle length, strictly between zero and capacity. Scenario probabilities are positive and sum to one. Capacity equals free-flow speed times critical density, both positive. Jam density exceeds critical density.

Arrival density equals arrival rate divided by free-flow speed. The queue wave speed is minus the arrival rate divided by jam density less arrival density. Discharge and pressure speeds both equal minus capacity divided by jam density less critical density. Departure speed equals capacity less arrival rate divided by critical density less arrival density.

For each signal and scenario, the initial residual point is given for an earlier cycle, no later than its red start and no farther than the stop line. Each wave moves at its own constant speed. The queue line starts at the previous residual point and the discharge line starts at the stop line at red end. Their intersection starts the departure line. The pressure line starts at the stop line at red onset. The next residual time is the earlier of red onset and the intersection of the departure and pressure lines. Its position is the lesser of the stop-line position and the departure-line position at that time. Intersecting lines must have distinct slopes.

At each step end, for the corresponding signal cycle, the jam region lies strictly below both the stop and departure lines and strictly above the discharge line and the next cycle’s pressure line. The discharge region lies strictly below the stop and discharge lines and strictly above the current pressure and queue lines.

Choose the command sequence minimizing total cost. Each stage costs half the weighted sum of squared tracking error and squared desired speed, with given strictly positive weights for each step. Total cost equals the sum of these stage costs less the corresponding sum for zero commands starting from the same measured state.
