# Diffusion-scaled stochastic scheduling control problem (13)

## Scenario and decision

In a parallel processing network, each arriving job joins the buffer for its type, receives service once, and leaves. A job may need several resources at the same time, and a resource may be needed by several job types. In a hospital, for example, an examination may require a clinician and a scanner together, while another activity needs only the clinician. Serving one buffer affects when the other can receive service. The scheduling decision allocates processing time to the buffers to minimize the expected discounted cost of jobs in the system, including jobs in service.

## Sets, indices, and network data

- `\mathbb N` is the set of nonnegative integers used for counts and renewal indices. `\mathbb N_+` is the set of positive integers used for system indices and individual renewal intervals. `\mathbb R_+` is the entire nonnegative real time axis. A time `t` is read on the physical, service, or diffusion clock specified in each definition. The index `s` also denotes a time when comparing two readings on the same clock.
- `r` selects one system from the sequence indexed by `\mathbb N_+`. The positive integers `I` and `J` give the numbers of resources and job types throughout the sequence. `\mathcal I` contains the resource indices from one through `I`, indexed by `i` or `k`. `\mathcal J` contains the type indices from one through `J`, indexed by `j` or `l`. There is one buffer per type.
- `A` is the fixed binary incidence matrix, with one row per resource and one column per type. Its entry `A_{ij}` is one when resource `i` is required by type `j` and zero otherwise. `\mathcal I_j` contains the resources marked one in column `j`. They simultaneously supply the same amount of service effort whenever type `j` receives service. `\mathcal J_i` contains the types marked one in row `i`.
- Every row and every column of `A` contains at least one entry of one. After redundant resources have been identified, the type sets of any two distinct resources are incomparable by inclusion. For resources `i` and `k`, neither `\mathcal J_i` nor `\mathcal J_k` is contained in the other.
- Collaboration is hierarchical. For any `j` and `l` in `\mathcal J`, if `\mathcal I_j` and `\mathcal I_l` share a resource, one of those sets must be contained in the other, with equality allowed. The collaboration graph has one node per type and an edge between distinct types exactly when they share a resource. The modeled graph is connected. Disconnected components are treated separately.

## Probability space and renewal parameters

All systems, random inputs, state processes, and controls use one complete probability space. `\Omega` is the sample space, `\omega` is an outcome, `\mathcal F` is the full event sigma-field, `\mathbf P` is the probability measure, and `\mathbf E` denotes expectation under that measure. An instance specifies the laws of the renewal inputs as well as their rates and variability.

For every `j` in `\mathcal J` and `n` in `\mathbb N_+`, `v_{jn}` is the service requirement of the `n`th job in the type's service sequence, and `\bar u_{jn}` is the `n`th base interarrival time. Within each sequence the durations are strictly positive, independent, and identically distributed. The service and base arrival streams are mutually independent across streams and types and independent of the other stochastic primitives. Every system uses the same service and base interarrival samples.

The positive service rate `\mu_j` is the reciprocal of the mean service requirement. `\sigma_j` is its coefficient of variation, the service standard deviation divided by its mean. The base interarrival time has mean one and standard deviation `\beta_j`, so its variance is the square of `\beta_j`. In system `r`, divide `\bar u_{jn}` by the strictly positive arrival rate `\lambda_j^r` to obtain `u_{jn}^r`. This is the time from the preceding type `j` arrival to the `n`th such arrival, measured from time zero for the first arrival. Its mean is the reciprocal of `\lambda_j^r`, and its coefficient of variation is `\beta_j`.

A single positive `\bar\alpha` must work for every type. For every real `\alpha` whose absolute value is strictly smaller than `\bar\alpha`, both `v_{j1}` and `\bar u_{j1}` must have a finite exponential moment at `\alpha`. To obtain that moment for either duration, multiply the duration by `\alpha`, exponentiate, and take `\mathbf E`.

| Renewal process | Clock and counting convention |
|---|---|
| `V_j(n)` | Cumulative service requirement of the first `n` jobs of type `j`. The zeroth epoch is zero. |
| `S_j(t)` | Number of potential completions by service-clock time `t`. Take the largest index in `\mathbb N` whose `V_j` epoch has been reached. A completion at the reading counts, and the count is zero before the first positive epoch. |
| `U_j^r(n)` | Physical arrival epoch of the `n`th type `j` job in system `r`. Accumulate the first `n` system-specific interarrival times, starting with a zeroth epoch of zero. |
| `E_j^r(t)` | Number of external type `j` arrivals by physical time `t` in system `r`. Take the largest index in `\mathbb N` whose `U_j^r` epoch has been reached. An arrival at the reading counts, and the count is zero before the first arrival. |

## Traffic regime and initial state

For each `i` in `\mathcal I`, compute the offered load `\rho_i^r` by dividing `\lambda_j^r` by `\mu_j` for each `j` in `\mathcal J_i` and adding the contributions. As the system index `r` tends to infinity, each `\lambda_j^r` must converge to a strictly positive `\lambda_j`. For each resource, subtract one from `\rho_i^r` and multiply the difference by `r`. The result must converge to `\theta_i`, which may be a finite real number or negative infinity. An individual system can have load above one.

`\mathcal I^H` contains the resources with finite `\theta_i`, and `\mathcal I^L` contains those with `\theta_i` equal to negative infinity. These classes partition `\mathcal I`, and at least one resource must belong to `\mathcal I^H`. For each heavy-traffic resource, the load computed with the limiting rates `\lambda_j` is one. A light-traffic resource can also have limiting load one. The scaled deviation determines its class.

`\mathcal J^H` contains every type requiring at least one resource in `\mathcal I^H`. `\mathcal J^L` contains all remaining types. Membership in `\mathcal J^{HL}` requires a *single* resource in `\mathcal I_j` to belong to both `\mathcal I^H` and `\mathcal I^L`. The two resource classes are disjoint, so `\mathcal J^{HL}` is empty.

In every system `r`, the components `Q_j^r(0)` form a joint vector of nonnegative integer counts independent of the stochastic primitives. Initial counts may be dependent across types, and initial vectors may be dependent across systems. As `r` tends to infinity, each fluid-scaled initial count `\bar Q_j^r(0)` must converge almost surely to zero. Each diffusion-scaled initial count `\widehat Q_j^r(0)` must converge in distribution to `\widetilde Q_j(0)`, a coordinate of a nonnegative random vector. Both convergence requirements are componentwise. The limiting coordinate must be zero for every type belonging to `\mathcal J^L` or `\mathcal J^{HL}`. Such a type may have a positive initial count in a finite system.

## Decision variables and induced processes

For the selected `r`, the decision variable `\pi^r` is a scheduling policy with one real-valued stochastic process `T_j^r` per type. At physical time `t` and outcome `\omega`, `T_j^r(t)` records the cumulative processing time allocated to type `j` since time zero. Each reading lies between zero and `t`, inclusive. The policy determines `I_i^r(t)`, the cumulative idle time of resource `i`, and `Q_j^r(t)`, the number of type `j` jobs present, including any job in service. It also determines the two scaled queues defined below. The decision specifies service allocations over the entire continuous time horizon.

## Objective (13)

Choose `\pi^r` from the admissible policy set `\Pi^r` to minimize total expected discounted holding cost in system `r`. For each `j` in `\mathcal J`, use `\widehat Q_j^{\pi,r}(t)`, the diffusion-scaled number of type `j` jobs under that policy. Weight it by an exponential discount factor that starts at one and decays at constant proportional rate `\delta` in diffusion time `t`. Integrate the discounted queue from zero to infinity, take `\mathbf E`, and multiply by `h_j`, the strictly positive holding cost per job of that type per unit time. Add the resulting costs for all types, including those in `\mathcal J^L`. The discount rate `\delta` is strictly positive.

## Constraints

### Policy components

For the selected system `r`, `\pi^r` consists of the processes `T_j^r` for all `j` in `\mathcal J`. Membership in `\Pi^r` requires these processes and their induced queues and idle times to satisfy the service and admissibility rules (1) through (4c) throughout physical time. The physical network describes a resource serving at most one job at an instant. The admissible policy class permits divisible allocations of that resource's time across types.

### Resource time balance (1)

For each `i` in `\mathcal I` and physical time `t` in `\mathbb R_+`, add `T_j^r(t)` over all `j` in `\mathcal J_i`. Subtract that total from the elapsed time `t` to obtain `I_i^r(t)`. A unit of collaborative service consumes a full unit of time from each resource the type requires.

### Queue balance (2)

For each `j` in `\mathcal J` and physical time `t` in `\mathbb R_+`, start with `Q_j^r(0)`, add the external arrival count `E_j^r(t)`, and subtract the completion count obtained by reading `S_j` at the allocated service time `T_j^r(t)`. The remaining count is `Q_j^r(t)`. A job stays in that count until it completes service.

### Queue nonnegativity (2)

For each `j` in `\mathcal J` and physical time `t` in `\mathbb R_+`, `Q_j^r(t)` must be nonnegative. Because the initial queue, arrivals, and completions are counts, this gives a queue in `\mathbb N` and prevents completions from exceeding the number of jobs initially present or arrived by that time.

### FIFO service-clock bracket (3)

For each `j` in `\mathcal J` and physical time `t` in `\mathbb R_+`, jobs receive service at the head of the buffer in order of arrival. Read `S_j` at `T_j^r(t)` to obtain the completed-job count. The `V_j` epoch for that count must be at or before `T_j^r(t)`, and the `V_j` epoch for the next count must be strictly later. A job therefore counts as completed at the instant its cumulative service epoch is reached.

### Control measurability (4a)

For each `j` in `\mathcal J` and each fixed physical time `t` in `\mathbb R_+`, `T_j^r(t)` must be a measurable nonnegative real random variable. For every Borel set of possible readings, the event that the reading falls in that set must belong to `\mathcal F`. Measurability uses the full event sigma-field, so an admissible policy may anticipate future events.

### Continuity of service allocation (4b)

For each `j` in `\mathcal J`, every path of `T_j^r` must be continuous in physical time throughout `\mathbb R_+`. Cumulative processing time cannot jump when the allocation changes.

### Monotonicity of service allocation (4b)

For each `j` in `\mathcal J` and any physical times `s` and `t` in `\mathbb R_+` with `s` at or before `t`, the reading of `T_j^r` at `t` must be at least its reading at `s`. Service effort already supplied remains credited to that type.

### Initial service allocation (4b)

For every `j` in `\mathcal J`, `T_j^r(0)` must be zero. The service clock starts at zero even when the buffer contains jobs initially.

### Continuity of idleness (4b)

For each `i` in `\mathcal I`, every path of `I_i^r` must be continuous in physical time throughout `\mathbb R_+`. Cumulative idle time cannot jump when the resource switches between service and idleness.

### Monotonicity of idleness (4b)

For each `i` in `\mathcal I` and any physical times `s` and `t` in `\mathbb R_+` with `s` at or before `t`, the reading of `I_i^r` at `t` must be at least its reading at `s`. By the resource time balance, the total service increments for all types in `\mathcal J_i` over that interval cannot exceed its duration. Distinct types sharing the resource may accumulate service simultaneously within that bound.

### Initial idleness (4b)

For every `i` in `\mathcal I`, `I_i^r(0)` must be zero. Each resource begins with zero accumulated idle time.

### Heavy-resource work conservation (4c)

For each `i` in `\mathcal I^H` and physical time `t` in `\mathbb R_+`, `I_i^r(t)` increases if and only if the total of `Q_j^r(t)` over all `j` in `\mathcal J_i` is zero. Thus a heavy resource must work whenever a job requiring it is present, and it accumulates idle time whenever all its associated queues are empty. Meeting this condition may require preempting service so that collaborating resources can serve a job together. A resource in `\mathcal I^L` may idle while jobs requiring it are present.

### Fluid queue scaling (7c)

For every `j` in `\mathcal J` and diffusion time `t` in `\mathbb R_+`, multiply `t` by the square of `r` to obtain the physical observation time. Read `Q_j^r` at that time and divide the count by the square of `r` to obtain `\bar Q_j^r(t)`. Each physical job contributes the reciprocal of the square of `r` to this fluid-scaled count.

### Diffusion queue scaling (8c)

For every `j` in `\mathcal J` and diffusion time `t` in `\mathbb R_+`, multiply `\bar Q_j^r(t)` by `r` to obtain `\widehat Q_j^r(t)`. Under `\pi^r`, the objective therefore uses `\widehat Q_j^{\pi,r}(t)` obtained by reading the physical queue `Q_j^{\pi,r}` at the accelerated observation time from (7c) and dividing that count by `r`.

## The ten published instances

Evaluate (13) on the instance’s actual finite-index stochastic network over the full discounted horizon. A reference policy is specified by its FIFO service and priority decisions. Report the certified interval for its cost, separately from bounds on the optimal cost and any truncated state-space calculation. In small_01 the network has two resources and three job classes, and its time and holding-cost multipliers are part of the input.

All ten cases use an admissible ancestor-priority scheduling policy. The system is observed at an independent exponential time to bracket its discounted holding cost. For small_01 the common physical clock and discount rate are multiplied by 5/4, and the three class costs are multiplied by 7/4, 7/8 and 5/4. A forced one-buffer optimum would describe a different instance. No original-model global optimum is claimed for these ten cases.
