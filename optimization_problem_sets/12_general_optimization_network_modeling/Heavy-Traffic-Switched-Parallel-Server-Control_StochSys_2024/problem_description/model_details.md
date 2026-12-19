# Two-class, two-server queueing control problem

## Scenario

Customers arrive in two classes, wait for service, and leave after one service completion. Either server can serve either class. A controller allocates each server’s time as arrivals and completions are observed. A customer incurs the holding cost of its class throughout its time in the system, including time in service.

For each selected system, the objective is to minimize expected discounted holding cost over an infinite horizon. An auxiliary static allocation problem specifies the heavy-traffic setting. At the first-order rates, distinct allocations can meet the same class demands with both servers fully loaded.

## Sets and indices

- `\mathbb N` is the set of positive integers. The index `n` selects a system. The index `l` counts successive renewal intervals or entries of the auxiliary random sequence, starting at one.
- The class index `i` and the server index `k` each take the values one and two. The activity index `j` identifies an ordered class–server pair, with the class first. All four pairs are available.
- `\mathbb R_+` is the nonnegative real time domain for both calendar time and allocated service time. The symbol `t` denotes a time. In an observation history or a path increment ending at `t`, the time `s` ranges from zero through `t`, inclusive.
- All systems share the sample space `\Omega`, the event sigma-algebra `\mathcal F`, and the probability measure `\mathbb P`. The auxiliary randomization state space `\mathcal S_{\mathrm{rand}}` is Polish, meaning that it is separable and admits a complete metric generating its topology.
- `C_{\mathbb R}[0,\infty)` is the space of continuous real-valued paths on the time domain, with uniform convergence on compact intervals. `C_{\mathbb R}^{+}[0,\infty)` consists of its nonnegative, nondecreasing paths. `C_{\mathbb R}^{0,+}[0,\infty)` consists of those paths that also start at zero.
- `\mathcal F_t^n` contains the information available to the controller at time `t` in system `n`. `\mathcal A^n` is the set of stochastic controls satisfying the effort, path, balance, state, idleness, and information requirements over the entire horizon.

## Parameters and stochastic inputs

- **Costs.** The discount rate `\gamma` and class holding costs `h_1` and `h_2` are finite, strictly positive constants shared across the system sequence. Each `h_i` is the cost per unit of scaled class population per unit of time.
- **Rates.** Each class has a positive first-order arrival rate `\lambda_i` and a positive selected-system arrival rate `\lambda_i^n`. Each activity has a positive first-order service rate `\mu_{ik}` and a positive selected-system service rate `\mu_{ik}^n`. The centered rates `\widehat\lambda_i^n` and `\widehat\mu_{ik}^n` are derived from these data. Their designated limits `\widehat\lambda_i` and `\widehat\mu_{ik}` are finite real numbers of either sign or zero. Service-rate arrays have classes as rows and servers as columns.
- **Renewal laws.** The two primitive arrival counts `\check A_i` and four primitive potential service counts `\check S_{ik}` are mutually independent ordinary renewal processes. Within each stream, the successive intervals `\check a_i(l)` or `\check u_{ik}(l)` are independent and identically distributed, strictly positive, and have mean one and finite, strictly positive variance. Each count includes every interval whose ending epoch has been reached, including an epoch exactly at the observation time. Its paths are right-continuous. All systems use the same primitive realizations.
- **Variability.** The squared coefficients of variation `C_{A_i}^{2}` and `C_{S_{ik}}^{2}` are the respective interval variances divided by the squares of their means. Since each mean is one, each squared coefficient equals its interval variance. The shorter parameter names `C_i` and `C_{ik}` also occur, but their interpretation as coefficients or squared coefficients is unspecified. The renewal laws determine the counts directly.
- **Arrival clocks and intervals (2.1).** For each class, `A_i^n` counts arrivals by calendar time `t`. Read its primitive count `\check A_i` at the time obtained by multiplying `t` by `\lambda_i^n`. For every interval index `l`, obtain the system interarrival time `a_i^n(l)` by dividing `\check a_i(l)` by `\lambda_i^n`.
- **Potential service clocks and intervals (2.1).** For each activity, `S_{ik}^n` counts potential completions for a given amount of time devoted to that activity. Multiply that service time by `\mu_{ik}^n` and read `\check S_{ik}` at the resulting time. For every `l`, obtain the system service interval `u_{ik}^n(l)` by dividing `\check u_{ik}(l)` by `\mu_{ik}^n`.
- **Randomization.** The sequence `\Upsilon` has entries `\Upsilon(l)` in `\mathcal S_{\mathrm{rand}}`. Its joint law permits dependence among its entries. The sequence is independent of all six renewal streams, is shared across systems, and is available in full at time zero. One possible input representation uses finite atomic renewal laws satisfying the stated moment conditions and a finite-state Markov law for the auxiliary sequence, specified by initial and transition probabilities.
- **Derived first-order data.** The positive class factors `\alpha_i` and server factors `\beta_k` describe the first-order service rates. The optimal static load `\rho^*` and the two witness allocations `\xi^{(1)}` and `\xi^{(2)}` are determined from the static problem and the multiplicity condition below.

## Decision variables

The queueing control `T^n` consists of four real-valued stochastic processes `T_{ik}^n`. At a given time, each component records how much time server `k` has devoted to class `i` since the start. Its value ranges from zero to the elapsed calendar time. Equivalently, `\Xi^n` describes the decision through its instantaneous effort fractions `\Xi_{ik}^n`. Each fraction takes values from zero to one and is integrable over finite time intervals. A cumulative path determines its effort density up to equality almost everywhere in time. The density itself may vary discontinuously.

The auxiliary linear program has a static allocation matrix `\xi` with four nonnegative real entries `\xi_{ik}` and a common load bound `\rho` whose domain is all of `\mathbb R`. These variables determine whether the first-order data meet the heavy-traffic assumptions. The customer populations, actual departures, idleness, and instantaneous cost in the selected system are determined by the stochastic control and the inputs.

## Objective (2.6)

For a control `T^n` in `\mathcal A^n`, evaluate the holding-cost function `h` on the two scaled class populations `\widehat X^n` at every calendar time `t`. Discount the resulting instantaneous cost `\widehat H_t^n` by multiplying it by the exponential of the negative of `\gamma` times `t`. Integrate this discounted cost from time zero to infinity on each sample path. Its expectation `\mathbb E` under `\mathbb P` is the control’s cost `\widehat J^n`. For the selected `n`, the value `\widehat V^n` is the infimum of this cost over all controls in `\mathcal A^n`, whether or not a control attains it.

## Constraints

### Cumulative service-time path domain

For every class `i` and server `k` in the selected system, each sample path of `T_{ik}^n` belongs to `C_{\mathbb R}^{0,+}[0,\infty)`. Its service-time record starts at zero, remains nonnegative, and accumulates continuously without decreasing.

### Activity Lipschitz bound

For each activity and every pair of times `s` and `t` with `s` no later than `t`, the absolute change in `T_{ik}^n` between the two times is at most the elapsed time. A server can devote at most one unit of time to that activity per unit of calendar time.

### Nonnegative effort fractions

For every class `i`, server `k`, and time `t`, the effort fraction `\Xi_{ik}^n` is nonnegative. An activity may receive zero effort.

### Instantaneous server capacity

For each server `k` at every time `t`, the two class fractions `\Xi_{ik}^n` sum to at most one. Their total can use the server’s full capacity or leave some of it idle.

### Integral of allocated effort

For each activity and every time `t`, integrate the effort fraction `\Xi_{ik}^n` over calendar time `s` from zero through `t` to obtain cumulative service time. The integral relation names this quantity `T_{ik}`. The surrounding control definition and balances identify it as the same system-specific component `T_{ik}^n`. The display on PDF page 6 omits the superscript on its left side.

### Actual departures (2.2)

For each activity at every calendar time `t`, read `S_{ik}^n` at the cumulative service time recorded by `T_{ik}^n` at that instant. The resulting nonnegative integer is the actual departure count `D_{ik}^n` for that activity. Only time devoted to the activity advances its service clock.

### Class population balance (2.3)

For each class `i` and every time `t`, start with the arrival count `A_i^n` through that time and subtract the actual departure counts `D_{ik}^n` through the same time for both servers. The remainder `X_i^n` counts all class members still in the system, including those in service.

### Empty initial system

For every system `n`, both components of the population vector `X^n` are zero at calendar time zero.

### Cumulative server idleness (2.4)

For each server `k` and every time `t`, subtract from elapsed calendar time the cumulative service times `T_{ik}^n` devoted to the two classes. The remainder `I_k^n` is the server’s total idle time through `t`.

### Nonnegative class populations (2.5)

For every class `i` and time `t`, the integer population `X_i^n` given by the balance must be nonnegative. Across both servers, cumulative departures of a class can never exceed its cumulative arrivals.

### Idleness path domain (2.5)

For every server `k`, each path of `I_k^n` belongs to `C_{\mathbb R}^{0,+}[0,\infty)`. Idleness starts at zero, stays nonnegative, and accumulates continuously without decreasing. Thus, on every interval from `s` through `t`, the combined increase in that server’s two cumulative service allocations is at most the length of the interval.

### Adaptation to the observation history

At every `t`, the current value of `T^n` must be measurable with respect to `\mathcal F_t^n`. This sigma-algebra is generated by the class arrival vector `A^n` and the actual activity departure vector `D^n` observed at every time `s` from zero through `t`, together with the entire sequence `\Upsilon`. The departure history reflects the service time allocated by the control. These observations and the auxiliary randomization specify the information on which current cumulative allocations may depend.

### Diffusion scaling of class populations

For each class `i` at every time `t`, divide the population `X_i^n` by the square root of `n` to obtain `\widehat X_i^n`. Each unit on the original customer count therefore contributes the reciprocal of the square root of `n` to the population used in the cost.

### Holding-cost function

For every vector `x` of two nonnegative real populations, weight the first component `x_1` by `h_1` and the second component `x_2` by `h_2`. The function `h` returns the sum of these two charges.

### Instantaneous scaled cost (2.11)

At every time `t`, evaluate `h` on the vector `\widehat X^n` of current scaled populations. The result `\widehat H_t^n` charges each class’s scaled population at its own holding-cost rate and supplies the instantaneous cost before discounting.

### Arrival-rate sequence assumption

For each class `i`, subtract `n` times `\lambda_i` from `\lambda_i^n` and divide the difference by the square root of `n` to obtain `\widehat\lambda_i^n`. As `n` tends to infinity, this centered rate must converge to `\widehat\lambda_i`. Thus the arrival rate divided by the system index tends to the first-order class arrival rate. The second-order condition specifies a limit along the sequence.

### Service-rate sequence assumption

For each activity, subtract `n` times `\mu_{ik}` from `\mu_{ik}^n` and divide the difference by the square root of `n` to obtain `\widehat\mu_{ik}^n`. As `n` tends to infinity, this centered rate must converge to `\widehat\mu_{ik}`. Thus the activity service rate divided by the system index tends to its first-order service rate. The second-order condition again specifies a limit along the sequence.

### Static LP class balance (2.7)

For each class `i` in the static program, weight each allocation `\xi_{ik}` by the corresponding first-order service rate `\mu_{ik}`. The contributions from both servers must sum to exactly `\lambda_i`, so the allocation supplies the full first-order demand of that class.

### Static LP server load (2.7)

For each server `k` in the static program, add its allocations `\xi_{ik}` across the two classes. This total must be at most `\rho`. The same load bound applies to both servers.

### Static LP allocation domain (2.7)

For each of the four activities, the static allocation `\xi_{ik}` must be a nonnegative real number. Zero allows a class–server pair to be unused in that allocation.

### Definition of optimal static load

For each set of first-order rates, minimize `\rho` over `\xi` and `\rho` subject to the static class balances, server load bounds, and allocation domain. The minimum `\rho^*` is the smallest common server load bound that can support both class demands.

### Extended heavy traffic

For each set of first-order rates, the optimal static load `\rho^*` must equal one. This places the system at critical load on the first-order scale.

### Multiplicity under Assumption 2.2

For each set of first-order rates, there must exist two distinct allocations `\xi^{(1)}` and `\xi^{(2)}`. Each must satisfy every static constraint with `\rho` set to one, so both attain the optimal load. A particular pair of witnesses can be recorded by taking the endpoints of the optimal allocation segment in increasing order of the class-one, server-one entry.

### First-order nondegeneracy (2.8)

For each of the four activities, the first-order class arrival rate `\lambda_i` must differ from the first-order service rate `\mu_{ik}`. Each class demand must therefore differ from each individual server’s service rate for that class.

### First-order product form

For each activity, multiplying its positive class factor `\alpha_i` by its positive server factor `\beta_k` must give `\mu_{ik}`. Each class factor is shared across servers, and each server factor is shared across classes. This factorization applies to the first-order service matrix.

### Server-factor normalization

For each first-order service matrix, the two server factors `\beta_k` must sum to one. This fixes the scale of the factors. For each class, `\alpha_i` is then the sum of its two first-order service rates. Dividing a server’s entry `\mu_{ik}` by the corresponding class factor gives the same `\beta_k` from either row.

### Normalized first-order workload

For each set of first-order rates, divide each class demand `\lambda_i` by its own factor `\alpha_i`. The two resulting workloads must sum to one, exhausting the normalized first-order capacity.

For each registered system, take the entire family stated in its input. At every positive integer index, keep its base rates, corrections, renewal laws, shared primitive streams, discount and holding costs fixed. Find the limiting minimum scaled discounted holding cost and identify the paper's nonpreemptive policy sequence attaining this limit. Establish that the hypotheses on resource load, distinct allocations, nondegeneracy, variability and moments hold. Report the separate finite-system interval at the registered index. Each family has its own limiting cost. The ten systems supply ten different families.

## Workload and moment conditions for the heavy-traffic family

Divide each class population by its service factor and sum the two quantities to obtain workload. An admissible workload control uses information available up to the current time and may choose any point of the segment joining the two extreme static allocations. Each class contributes its second-order arrival correction less the effort-weighted service corrections, divided by its service factor, to the drift. For variance, add its arrival rate times the squared arrival-time coefficient of variation to the effort-weighted service rates times their squared service-time coefficients of variation, and divide by its squared service factor. Sum these contributions across classes. The continuous workload evolves with this drift and Brownian noise; the continuous regulator starts at zero and can increase only at zero workload. Minimize expected discounted workload over infinite time. From empty queues, multiply this minimum by the smaller holding-cost–service-factor product to obtain the limiting queue cost.

At each extreme allocation one class has one basic activity and the other has two. If a mode has both drift and volatility no greater than the other's, use that single mode. Choose P or T₂ according as the high-priority class has one or two basic activities there. When the drift and volatility rankings oppose, use the larger-drift, smaller-volatility mode at low workload and the smaller-drift, larger-volatility mode at high workload. The ordered counts of basic activities of the high-priority class in these two modes select PP, T₂T₂, T₁T₂ and T₂T₁ for (1,1), (2,2), (1,2) and (2,1), respectively.

Use the two interarrival laws and four potential service-time laws of the same family. All six unit-mean primitive intervals must have a finite moment of a common order strictly above two. For policies T₂, T₂T₂ and T₁T₂ this order must also exceed one half of five plus the square root of seventeen, with the sum taken before division. P, PP and T₂T₁ require the first condition. Compute the eighth moment of each of the six registered atomic laws from its masses and atom values, and record the applicable branch. With order eight the queue-threshold exponent, when needed, lies strictly between 75/176 and 1/2. The registered choice is 9/20.

In the finite queues, PP and T₂T₂ update the mode on completions of the current single-activity server. T₁T₂ and T₂T₁ update on every arrival and completion. At a sampling event use the low mode strictly below the switching level and the high mode at equality or above. These rules are nonpreemptive.

## The ten published instances

For each registered instance, report a nonpreemptive scheduling policy and an interval for its infinite-horizon discounted holding cost in the actual finite two-class, two-server queue of (2.6). The workload diffusion uses its own drifts and variances. Its limiting mode and the finite workload-grid calculation have separate objectives from the finite queue.

The reference dedicates one server to each class and serves that class first-come, first-served. The per-class renewal transforms bound discounted occupancy under this continuing policy. The resulting finite-queue cost is reported as an interval for all ten instances.
