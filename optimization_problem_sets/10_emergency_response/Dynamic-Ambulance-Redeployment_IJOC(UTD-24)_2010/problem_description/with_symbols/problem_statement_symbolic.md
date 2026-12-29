# Dynamic Ambulance Redeployment After Hospital Handover

An emergency medical service operates a fleet that responds to calls, treats patients at the scene, and transports them to hospital when applicable. Immediately after an ambulance finishes at a hospital, the redeployment controller chooses a base for that ambulance. The controller observes the current post-event state and knows the applicable arrival and activity laws. The next event and future calls are still unknown when the action is chosen. The objective is to minimize the expected discounted count of late urgent calls.

## Event state and input laws

Let $s_k$ be the state just after event $k$, for $k=1,2,\ldots$. A state is $s=(\tau,e,A,C)$, with clock $\tau(s)=\tau\ge 0$ and event $e(s)=e$. The ordered fleet records are $A=(a_1,\ldots,a_N)$, where the fleet size $N$ is a finite nonnegative integer. Each $a_i=(\sigma_i,\ell_i,d_i,t_i)$ records the ambulance's status, origin, destination, and start time. The statuses are idle at base, travelling to a call scene, serving at the scene, travelling to hospital, transferring a patient at hospital, and returning to base. For a moving ambulance, $t_i$ is the start of the movement. Otherwise it is the start of the current service phase and $\ell_i=d_i$.

The ordered call slots are $C=(c_1,\ldots,c_M)$, where the finite nonnegative integer $M$ is also the waiting-queue capacity. Each occupied slot $j$ has a record $c_j=(\delta_j,p_j,\zeta_j,\eta_j)$ specifying whether the call is assigned to a particular ambulance or waiting, its location, its arrival time, and its priority. An unused slot has no call attributes or assigned ambulance. Recorded times and assignment references must be consistent with the state. A call leaves $C$ when an ambulance reaches its scene and begins service. The event types are a call arriving and entering slot $j$, ambulance $i$ departing for the scene of call $j$, arriving at the scene, leaving the scene for hospital, arriving at hospital, finishing at hospital, and arriving at base.

Calls follow a space-time Poisson point process on a measurable region $R\subset\mathbb R^2$ with known nonnegative, locally integrable intensity $\Lambda(t,x,y)$ for $t\ge 0$ and $(x,y)\in R$, where $x,y$ here are spatial coordinates.

The distribution of call priorities, the classification of urgent calls, and the order of service by priority are known. The duration distributions for travel, on-scene treatment, and hospital handover are also known.

## Feasible actions and next-event dynamics

Let $\mathscr B$ be the finite set of permissible bases, including any approved places to park and rest. For any fleet index $i$, if $e(s)$ records ambulance $i$ finishing at hospital, the eligible set is $\mathscr R(s)=\{i\}$. At every other event $\mathscr R(s)=\varnothing$. The finishing ambulance is the only candidate at its hospital-completion event. For each $i\in\mathscr R(s)$ and $b\in\mathscr B$, the binary component $x_{ib}(s)$ equals one if the ambulance is sent to $b$ and zero otherwise. The feasible set $\mathscr X(s)$ consists of exactly the binary families $x(s)$ on $\mathscr R(s)\times\mathscr B$ satisfying $\sum_{b\in\mathscr B}x_{ib}(s)=1$ for every $i\in\mathscr R(s)$. A hospital-completion state therefore needs at least one permissible base for feasibility, and each base gives one candidate action. With empty eligibility there are no components and no assignment equalities. The binary-family definition then gives $\mathscr X(s)=\{\varnothing\}$. The sole empty action lets the system evolve naturally.

The state-feedback policy selects $\mu(s)\in\mathscr X(s)$ at every admissible event state using the current state. Redeployment choices occur only at hospital-completion events. An ambulance belongs to the dispatch-available set $\mathscr A(s)$ if and only if its status is idle at a base or returning to a base. Dispatch serves calls in decreasing priority and first-in-first-out within each priority, using the closest available ambulance. If $\mathscr A(s)$ is empty, a call enters the waiting queue if capacity permits. Excess calls may be diverted.

The random input $\omega(s,x)$ describes the first event among new call arrivals, moving ambulances reaching their destinations, and completions of on-scene treatment or hospital handover. It includes the attributes of that event. The current state and action determine the conditional distributions of call times, locations, and priorities and of remaining travel and service times. The controller acts before observing the realization of $\omega(s,x)$. With action $x_k$ at event $k$, the next state is $s_{k+1}=f(s_k,x_k,\omega(s_k,x_k))$. Under policy $\mu$, the same transition applies to $s_k^\mu$ with action $\mu(s_k^\mu)$.

## Cost and policy objective

The planning interval is $[0,T]$ with finite $T\ge 0$. Fix a finite response-time threshold $\Delta$ in the common time units. The binary transition cost $c(s_k,x_k,s_{k+1})$ is one precisely when $\tau(s_k)\le T$, the successor event records ambulance $i$ arriving at the scene of an urgent call $j$, and $\tau(s_{k+1})-\zeta_j>\Delta$. Use the reached call's arrival time before removing its record. The cost is zero otherwise, including a response exactly at $\Delta$. A transition starting at $T$ is subject to the usual cost rule. A transition starting at or before $T$ may incur a cost even if its successor occurs after $T$.

Given $s_1^\mu=s$, choose $\mu$ to minimize $J^\mu(s)$. On each trajectory under $\mu$, weight each transition cost $c(s_k^\mu,\mu(s_k^\mu),s_{k+1}^\mu)$ by $\alpha^{\tau(s_k^\mu)}$ and add the weighted costs over $k=1,2,\ldots$. Then take the expectation conditional on the given starting state. The fixed discount factor is $\alpha\in[0,1)$, and the exponent in this objective is the absolute clock time of the starting state of the transition. The expected count can be noninteger.

## Decisions and evaluation by instance

The small, medium and large instances specify finite event histories and a discrete clock. A policy assigns a permissible base at each reachable redeployment decision using only the state available at that time. The objective uses the event probabilities and discount weights in the instance.

For the empirical instance, specify the base for each entry in the policy table. In every complete block of eight consecutive entries, the middle choice of any three adjacent entries must match at least one of its neighbors. The score averages the costs over the prescribed scenarios.

## Published instances

The finite event model uses `queue_capacity` for waiting calls. It equals 1 in each of the three released instances. The values 4, 6 and 8 in `source_queue_capacity` describe the source configurations. The evaluated action table, transition probabilities and discounted cost refer to the published event process.

Set the first base label and the input’s `initial_pending_return_tick` in `witness`. Cover every reachable pending decision once in `policy` with rows `[tick, hospital, remaining, base]`. Ticks start at `start_tick - 1`. Hospital and base indices start at zero. Sort the other vehicles’ phase codes in ascending order. The reachability table numbers bases, returns by hospital then base, scene and subsequent service states in order. Alternatively give objects with `hospital`, `remaining`, and `intervals` of the form `[first tick, last tick, base label]`, inclusive. The checker computes the fixed-policy discounted cost interval. A reported objective is optional.
