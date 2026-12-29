# Dynamic Ambulance Redeployment After Hospital Handover

An emergency medical service operates a fleet that responds to calls, treats patients at the scene, and transports them to hospital when applicable. Immediately after an ambulance finishes transferring a patient at a hospital, the redeployment controller chooses a permissible base for that ambulance. The controller observes the state just after the event and knows the applicable call arrival and activity laws. The choice precedes the realization of the next event and future calls. The objective is to minimize the expected discounted count of urgent calls with late responses.

## Event state and input laws

Starting with the first event, the system records its state immediately after each event. Each state contains the nonnegative clock time, the event that just occurred, an ordered list of ambulance records, and an ordered list of call slots. The fleet size is a finite nonnegative integer. Each ambulance record gives its status, origin, destination, and start time. An ambulance may be idle at a base, travelling to a call scene, serving at the scene, travelling to hospital, transferring a patient at a hospital, or returning to a base. For a moving ambulance, the recorded start time is when the movement began. For a stationary ambulance, it is when the current service phase began, and the recorded origin and destination are the same.

The number of call slots is a finite nonnegative integer and also gives the waiting-queue capacity. Each occupied slot records whether the call is waiting or assigned to a particular ambulance, along with its location, arrival time, and priority. An unused slot has neither call attributes nor an assigned ambulance. Recorded times and assignment references must be consistent with the state. A call leaves its slot when an ambulance reaches its scene and begins service. Events record a call arriving and entering a particular slot, or a particular ambulance departing for the scene of a particular call, reaching the scene, leaving it for hospital, reaching the hospital, finishing at the hospital, or reaching a base.

Calls follow a space-time Poisson point process on a measurable region in the plane. Its known intensity is nonnegative and locally integrable on the region for nonnegative times.

The distribution of call priorities, the classification of urgent calls, and the order of service by priority are known. The duration distributions for travel, on-scene treatment, and hospital handover are also known.

## Feasible actions and next-event dynamics

The set of permissible bases is finite and may include other approved places to park and rest. At a hospital-completion event, the ambulance that just finished is the sole vehicle eligible for redeployment. For each permissible base, its assignment indicator is one when that ambulance is sent there and zero otherwise. A feasible action assigns the ambulance to exactly one base. Each permissible base therefore gives one candidate action, and at least one base is needed for feasibility at a hospital-completion event. All other events have no eligible vehicles, no assignment indicators, and no single-base assignment requirements. They admit exactly one action, the empty action, under which the system evolves naturally. A state-feedback policy selects a feasible action using the current state at each admissible event state.

An ambulance is dispatch-available if and only if it is idle at a base or returning to a base. Dispatch serves calls in decreasing priority order and in arrival order within each priority, using the closest available ambulance. When no ambulance is dispatch-available, a call joins the waiting queue if capacity permits. Excess calls may be diverted.

The controller acts before observing the next event. The next state update occurs at the earliest new call arrival, arrival of a moving ambulance at its destination, or completion of on-scene treatment or hospital handover. The current state and action determine the conditional distributions of call times, locations, and priorities and of the remaining travel and service times.

## Cost and policy objective

The planning interval begins at time zero and ends at a finite nonnegative time, with both endpoints included. The response-time threshold is finite and uses the same time units as the clock. A transition incurs a cost of one exactly when it starts at or before the end of the planning interval, its successor event records an ambulance reaching the scene of an urgent call, and the time from that call's arrival to the ambulance reaching the scene strictly exceeds the threshold. Use the call's arrival time from its record before the record is removed. The cost is zero in all other cases, including when the response time equals the threshold. A transition starting exactly at the end of the interval follows the same rule. A transition that starts at or before the end can therefore incur a cost even if its successor event occurs after the interval ends.

Given the state at the first event, choose a policy that minimizes the expected discounted total cost conditional on that state. On each trajectory, multiply each transition's cost by the fixed discount factor raised to the absolute clock time at the start of that transition. Add the weighted costs over the sequence of transitions from the first event onward and take the expectation conditional on the given state. The discount factor is at least zero and strictly less than one. The expected discounted count may be fractional.

## Decisions and evaluation by instance

The small, medium and large instances specify finite event histories and a discrete clock. A policy assigns a permissible base at each reachable redeployment decision using only the state available at that time. The objective uses the event probabilities and discount weights in the instance.

For the empirical instance, specify the base for each entry in the policy table. In every complete block of eight consecutive entries, the middle choice of any three adjacent entries must match at least one of its neighbors. The score averages the costs over the prescribed scenarios.

## Published instances

The finite event model uses `queue_capacity` for waiting calls. It equals 1 in each of the three released instances. The values 4, 6 and 8 in `source_queue_capacity` describe the source configurations. The evaluated action table, transition probabilities and discounted cost refer to the published event process.

Set the first base label and the input’s `initial_pending_return_tick` in `witness`. Cover every reachable pending decision once in `policy` with rows `[tick, hospital, remaining, base]`. Ticks start at `start_tick - 1`. Hospital and base indices start at zero. Sort the other vehicles’ phase codes in ascending order. The reachability table numbers bases, returns by hospital then base, scene and subsequent service states in order. Alternatively give objects with `hospital`, `remaining`, and `intervals` of the form `[first tick, last tick, base label]`, inclusive. The checker computes the fixed-policy discounted cost interval. A reported objective is optional.
