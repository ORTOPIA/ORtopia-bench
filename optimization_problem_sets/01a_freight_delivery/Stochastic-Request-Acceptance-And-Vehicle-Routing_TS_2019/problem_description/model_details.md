# Full VRPSSR Markov decision process

## Scenario and model scope

A single vehicle provides services within a region during a working day. This setting describes urban logistics operations such as local courier services: some customers are known before departure, while additional requests arrive at uncertain times and locations throughout the day. The vehicle starts at the depot, must serve every early-request customer, and must return to the depot before the working day ends.

At each decision epoch, the vehicle permanently accepts or rejects newly observed requests and selects its next destination. It may also wait at its current location. Accepting a late request creates a service obligation; rejected requests are never reconsidered. Decisions therefore balance immediate service opportunities against the time and geographic flexibility needed for future requests.

The selected model is the full Markov decision process over all Markovian deterministic policies. Waiting remains available, and routing feasibility means that a qualifying route exists. The model does not impose a fixed customer order or replace route existence with cheapest insertion. The printed depot condition, waiting transition, and termination definitions retain the limitations described below.

## Sets and indices

- `\mathcal{C}` is the service region, containing customer locations and the depot. Its geometry, dimension, and cardinality are instance-dependent.
- `\mathcal{C}_{\mathrm{early}}` is the set of customers known before the working day. Every member belongs to `\mathcal{C}` and requires service.
- `k` indexes decision epochs from zero through `K`, inclusive. `K` is the possibly random terminal index along the realized process. Transitions to subsequent epochs apply only before `K`.
- `\bar{\mathcal{C}}_k` contains the assigned customers still awaiting service at epoch `k`. It is an endogenous state component, initially containing the early customers and empty at termination.
- `\tilde{\mathcal{C}}_k` contains the newly observed requests at epoch `k`. It is random and may be empty. It is empty initially and terminally; its other observation intervals are specified below.
- `\tilde{\mathcal{C}}'_k` contains the requests from `\tilde{\mathcal{C}}_k` accepted by the current action. It is derived from the assignment decision.
- `\bar{\mathcal{C}}_k^x` is the post-decision assigned-customer set, containing both previously assigned customers and newly accepted customers.
- `\mathcal{X}(s_k)` is the full feasible-decision set at state `s_k`, governed by the four printed action conditions described under `binary_assignment`, `destination_membership`, `printed_depot_restriction`, and `exact_route_existence`.
- `\Pi` is the set of all Markovian deterministic policies with feasible decisions at their applicable states. It is an optimization domain, not a supplied list of candidate policies.

## Parameters and fixed inputs

- `\mathcal{C}` supplies the exact location domain for the instance. No universal spatial geometry or finite discretization is imposed.
- `\text{depot}` is a distinguished location in `\mathcal{C}` at which the vehicle begins and ends its working day.
- `T` is the finite working-day duration. It is nonnegative and uses the same time unit as travel and waiting. No universal numerical duration is prescribed.
- `\mathcal{C}_{\mathrm{early}}` supplies the realized mandatory customer set. Its size may be zero. The input must admit a depot round trip serving all these customers within `T`; serialization order does not specify service order.
- `d(\cdot,\cdot)` is the known travel-time function between locations in `\mathcal{C}`. Its values are finite, nonnegative durations. No universal symmetry, triangle inequality, speed, or particular travel-time formula is imposed.
- `\bar t` is the base duration of waiting at the current location. The general specification gives no numerical value or explicit numerical range. Strict positivity is a choice for the supported nondegenerate generation family, not an additional printed bound. Waiting feasibility is checked for each action; there is no universal requirement that this parameter be at most `T`.
- `\mathbb{E}` denotes expectation under the exogenous law of request times and locations, conditional on the initial inputs. No separate mathematical symbol is supplied for this law. The law is an instance input and does not independently prescribe observed state sets, policy decisions, or `K`. Continuous and infinite-support laws remain permitted.
- `s_0` is the derived initial state, constructed from `\text{depot}` and `\mathcal{C}_{\mathrm{early}}` as specified under `initial_state`. It is not an independently randomized input.

These inputs are required when constructing an instance, even where a generic serialization schema marks their fields optional. Such optionality supplies no default values. A serialized cache of `s_0` is optional and must agree with its construction.

### Optional exact input representations

A finite set of distinct location identifiers and a closed coordinate box are supported representations of `\mathcal{C}`. The finite representation is nonempty. A box has a positive coordinate dimension, finite lower and upper bounds, and each lower bound is no greater than its corresponding upper bound. All represented locations must belong to the selected region. These are permissible instance families, not universal restrictions on the region.

For a finite region, `d(\cdot,\cdot)` may be represented by a complete directed table. For a coordinate box, a supported exact expression representation uses nonnegative finite constants, absolute differences in individual coordinates, and finite trees of sums, products, minima, and maxima, with nonempty argument lists and valid coordinate indices. Evaluated travel times must be finite throughout the represented domain. Other travel-time functions require their own exact representation; sampled checks alone do not establish validity over an entire domain.

One supported request-law family is an exact finite probability distribution over complete arrival records. Each record has positive probability, and the probabilities collectively total one. Requests are sorted by nondecreasing arrival time, occur strictly after time zero and no later than `T`, and have locations in `\mathcal{C}`. Within this particular family, request locations in each record are distinct and outside `\mathcal{C}_{\mathrm{early}}`. A stochastic instance contains genuinely different arrival records with positive probability. Joint probabilities retain dependence without introducing an independence assumption. This family represents a chosen instance law directly; it is not a truncation of another law.

For a specified nonterminal observation interval, conditioning retains complete arrival records consistent with all previous observations and renormalizes their probabilities. Records producing the same next observed request set contribute their combined conditional probability. Histories having the same epoch and state must induce the same conditional next-request law for every action available to both histories, so that the printed state is sufficient for the Markov model. This property requires validation once the missing dynamics are resolved. The raw arrival representation does not determine termination or explain the empty final request set.

Customer sets contain no duplicate locations. An ordering used to associate requests with assignment-vector components is solely a representation convention and does not prescribe a route.

## Decision variables and state quantities

The optimized decision is the policy `\pi`, comprising the epoch-specific decision functions `X_k^{\pi}`. Each function uses the current state and epoch to select an action. These are function-valued decisions over the complete domain `\Pi`; no scalar bounds, finite parametrization, or restricted policy family are specified.

The action `x` has two components. The vector `a` contains one binary acceptance decision for each newly observed request. The location-valued decision `c` selects a destination. Choosing the current location means waiting. The composite action and its location component are not scalar continuous variables merely because a serialization schema uses a continuous type tag.

The pre-decision state `s_k` records position `c_k`, time `t_k`, assigned unserved customers `\bar{\mathcal{C}}_k`, and newly observed requests `\tilde{\mathcal{C}}_k`. The time marks arrival at the current position and the beginning of the epoch. The post-decision state is named `s_k^x`. States, accepted subsets, post-decision sets, rewards, and request-to-component maps are endogenous or derived quantities rather than independently supplied data.

## Objective

Choose `\pi` from `\Pi` to maximize `\mathbb{E}` of the accumulated immediate rewards `R`, conditional on `s_0`. Rewards are accumulated over every epoch `k` from zero through the possibly random terminal index `K`. At each epoch, the reward uses state `s_k` and the action selected by `X_k^{\pi}`.

Each immediate reward counts newly accepted late requests. Early customers are mandatory but contribute no acceptance reward. The service obligations and empty terminal assigned set connect accepted late requests to completed service, giving the operational objective of maximizing the expected number of late customers served. The expectation retains the request uncertainty and random terminal index; it is not replaced by a fixed epoch limit or a sample average. Numerical evaluation requires a complete process law, which the unresolved definitions below do not establish.

## Constraint families

### policy_domain

Globally, `\pi` must belong to `\Pi`. The optimization ranges over the entire class of Markovian deterministic policies, preserving the full decision-function domain.

### policy_sequence

Along every realized process, `\pi` consists of the decision rules `X_k^{\pi}` for epochs from zero through `K`. The policy therefore specifies a rule for each applicable epoch while retaining the possibly random terminal index.

### feasible_decision_rule

For every epoch `k` from zero through `K` and every state to which its rule applies, `X_k^{\pi}` must select an action in `\mathcal{X}(s_k)` using the current state `s_k`. The same epoch and state must receive the same action even when reached through different histories. This enforces both feasibility and deterministic Markovian behavior.

### action_pair

At every applicable state and epoch, `x` consists of assignment vector `a` and destination `c`. These are the components of one joint action, not additional independent copies of the decision.

### binary_assignment

At every applicable state and epoch, printed condition (1) requires `a` to have exactly one binary component for each member of `\tilde{\mathcal{C}}_k`. A component of one permanently assigns its request to the vehicle; a component of zero permanently rejects it. Rejected requests are not offered again.

### destination_membership

At every applicable state and epoch, printed condition (2) permits `c` to be a member of `\bar{\mathcal{C}}_k`, a member of `\tilde{\mathcal{C}}'_k`, the current location `c_k`, or `\text{depot}`. Thus destinations include outstanding customers, newly accepted customers, waiting at the current position, and the depot. Selecting `c_k` means waiting for `\bar t`.

### printed_depot_restriction

At every applicable state and epoch, printed condition (3) relates `c`, `\text{depot}`, `\bar{\mathcal{C}}_k`, `\tilde{\mathcal{C}}'_k`, and `c_k`. Its stated operational meaning prohibits depot travel while assigned customers remain unserved.

The printed condition forms a union involving the two customer sets and removes the current location, but does not explicitly delimit the scope of that removal. It therefore leaves unresolved whether removal affects the combined customer sets or only `\tilde{\mathcal{C}}'_k`. Those readings can differ when `c_k` belongs to `\bar{\mathcal{C}}_k`. The condition prohibits choosing the depot when its resulting tested set is nonempty, but no grouping is selected here to turn the ambiguous printing into a unique executable predicate.

### exact_route_existence

At every applicable state and epoch, printed condition (4) requires a route to exist from `c_k` through every customer assigned after the decision, including both `\bar{\mathcal{C}}_k` and `\tilde{\mathcal{C}}'_k`, and back to `\text{depot}`. Its duration must not exceed the working time remaining after `t_k`, with any waiting at the current location also deducted. An action selecting the current location consumes `\bar t` before the routing allowance is assessed.

Travel uses `d(\cdot,\cdot)`. This condition protects the ability to complete all accepted obligations by `T`. It is an existential routing requirement; no fixed service order, cheapest-insertion criterion, additional service duration, or arc-based formulation is specified.

### accepted_customer_definition

At every applicable state and epoch, construct `\tilde{\mathcal{C}}'_k` by selecting exactly those members of `\tilde{\mathcal{C}}_k` whose corresponding component of `a` is one. The lookup `\tilde{\mathcal{C}}_k^{-1}(c)` returns the component index for the request named `c` in this definition. It identifies the acceptance decision and has no routing-order meaning.

### state_definition

For every epoch `k` from zero through `K`, `s_k` comprises, in order, `c_k`, `t_k`, `\bar{\mathcal{C}}_k`, and `\tilde{\mathcal{C}}_k`. These record current position, epoch time, assigned unserved customers, and the current batch of observed requests. The state provides the information used by the policy.

### state_location_domain

For every epoch `k` from zero through `K`, `c_k` must belong to `\mathcal{C}`. It represents a customer location or the depot, keeping the vehicle position within the service region.

### state_time_domain

For every epoch `k` from zero through `K`, `t_k` must be no earlier than zero and no later than `T`, including both endpoints. Every state therefore occurs within the working day.

### assigned_set_domain

For every epoch `k` from zero through `K`, every member of `\bar{\mathcal{C}}_k` must belong to `\mathcal{C}`. All outstanding assigned customers must be located in the service region.

### observed_request_domain

For every epoch `k` from zero through `K`, every member of `\tilde{\mathcal{C}}_k` must belong to `\mathcal{C}`. The set is determined by the request law and observation interval, subject to the initial and terminal conditions; it is not independently generated state data.

### initial_state

At epoch zero, `s_0` places the vehicle at `\text{depot}` at time zero. Its assigned unserved customer set is exactly `\mathcal{C}_{\mathrm{early}}`, and its newly observed request set is empty. This fixes the initial condition on which the objective is conditioned.

### initial_route_feasibility

For every input instance, a route must exist from `\text{depot}` through every member of `\mathcal{C}_{\mathrm{early}}` and back to `\text{depot}`, with duration no greater than `T` under `d(\cdot,\cdot)`. This is an input-feasibility assumption ensuring that the mandatory early obligations can initially be completed.

### terminal_state

At epoch `K`, `s_K` must place the vehicle at `\text{depot}` with both assigned unserved customers and newly observed requests empty. Its time `t_K` must be no earlier than zero and no later than `T`. This requires completion of all assigned obligations, including early customers, and timely return to the depot.

This boundary condition does not require completion exactly at `T`, fix `K`, or specify that the first visit to such a state terminates the process.

### terminal_request_assumption

At terminal epoch `K`, `\tilde{\mathcal{C}}_K` is explicitly empty. This assumption applies even though request observation otherwise uses arrival intervals. The specification does not establish how `K`, arrivals during the last interval, and this empty final set are jointly constructed. Automatically discarding final-interval arrivals is not an authorized interpretation.

### reward_definition

For every epoch `k` from zero through `K`, the immediate reward `R` evaluated at `s_k` and action `x` is the number of members of `\tilde{\mathcal{C}}'_k` selected by that state and action. It credits newly accepted late requests only, without counting early customers or crediting the same acceptance repeatedly.

### post_decision_state

At every applicable state and action, `s_k^x` records `c_k`, `t_k`, and `\bar{\mathcal{C}}_k^x`, in that order. Forming this post-decision state does not change the current location or time; it records the assigned-customer consequences of the action before subsequent evolution.

### post_decision_assigned_set

At every applicable state and action, `\bar{\mathcal{C}}_k^x` contains exactly the members belonging to either `\bar{\mathcal{C}}_k` or `\tilde{\mathcal{C}}'_k`, with duplicate membership counted only once. This retains previous obligations and adds newly accepted requests.

### movement_location

For every epoch `k` before `K`, when `c` differs from `c_k`, the next position `c_{k+1}` is the selected location `c`. The next decision epoch begins upon arrival there.

### movement_time

For every epoch `k` before `K`, when `c` differs from `c_k`, obtain `t_{k+1}` by increasing `t_k` by the travel time given by `d(\cdot,\cdot)` from `c_k` to `c_{k+1}`. Movement therefore consumes the supplied travel duration.

### movement_assigned_set

For every epoch `k` before `K`, when `c` differs from `c_k`, obtain `\bar{\mathcal{C}}_{k+1}` from `\bar{\mathcal{C}}_k^x` by removing the previous location `c_k`, if present. This reflects service at the location being left. It does not remove the arrival location merely because the vehicle has reached it.

### waiting_location

For every epoch `k` before `K`, when `c` selects `c_k`, the next position `c_{k+1}` remains the current position `c_k`. This is the direct consequence of the statement that the vehicle waits at its current location, rather than a separately printed location update.

### waiting_time

For every epoch `k` before `K`, when `c` selects `c_k`, obtain `t_{k+1}` by increasing `t_k` by `\bar t`. The next epoch begins after this waiting duration.

### printed_waiting_set_equality

For every epoch `k` before `K`, when `c` selects `c_k`, the printed relationship requires `\bar{\mathcal{C}}_k` to equal `\bar{\mathcal{C}}_k^x`. Both sets carry the current epoch index. It does not specify the next assigned set `\bar{\mathcal{C}}_{k+1}`.

Together with `post_decision_assigned_set`, this relationship entails that every member of `\tilde{\mathcal{C}}'_k` already belongs to `\bar{\mathcal{C}}_k`. This conflicts with genuinely new acceptances during waiting. Although the accompanying description says the assigned set is unchanged, it does not resolve the printed inconsistency or supply the missing successor. The relationship is retained without correcting its index, introducing an intended acceptance prohibition, inventing a successor set, or removing waiting.

### request_observation_interval

For every epoch `k` before `K`, the subsequent observed set `\tilde{\mathcal{C}}_{k+1}` contains customers requesting service strictly after `t_k` and at or before `t_{k+1}`, subject to the explicit requirement that `\tilde{\mathcal{C}}_K` be empty. Thus the starting endpoint is excluded and the ending endpoint is included. The next batch may be empty, and previously observed requests are not offered again.

The interval rule uses the exogenous request law underlying `\mathbb{E}` and the times produced by movement or waiting. It does not impose a particular distribution or resolve how termination and the final empty batch are constructed together.

## Interpretation and construction limits

The depot-condition grouping, missing waiting successor, and joint stopping/final-request construction remain unresolved. Numerical choices for travel times, waiting, and arrival probabilities cannot repair these structural issues. Neither a first-return stopping rule, a fixed terminal index, a new stopping action, nor suppression of final arrivals is specified.

Accordingly, this description preserves the full stated policy optimization and its printed limitations, but does not establish a complete executable transition kernel or a finite-dimensional solver formulation. General instances may have continuously many states or infinitely supported observations. The optional finite input representations do not restrict the policy domain or establish a finite process by themselves.

## Scope of the published instances

For the ten published inputs, a vehicle that waits keeps its outstanding assignments and the requests it has just accepted. On departure it serves the current location. It may return to the depot only when the union of previous and newly accepted assignments is empty after removing the current location. The first movement back to the empty depot ends service, and the terminal observation is empty. These conventions resolve the waiting, set-parenthesis and stopping ambiguities for computing the expectation above. New requests are only observed as time elapses. The reported optimum is the largest expected number of accepted late requests that can all be served by the end of the working day.

Finite distinct locations, positive integer travel off the diagonal, integer wait and horizon, distinct request identities, finite rational trajectory probabilities. The law must factor across arrival epochs. Waits retain new assignments, leaving a location serves it, first movement back to an empty depot or waiting at an empty depot until the horizon terminates. Supply one decision for each reachable predecision state.
