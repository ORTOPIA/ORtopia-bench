# Dynamic Home Care Routing and Scheduling with Uncertain Visit Requirements

## Scenario and formulation

A home care provider manages one regular nurse who serves patients across geographical regions. Each new referral has a service type, a location, a first-visit waiting target, and a prescribed interval between consecutive visits. Both daily referral arrivals and the total number of visits required by a patient are uncertain. The need for another visit becomes known at the preceding visit, so only the immediate next visit is scheduled.

Decisions are made before each working day. The provider accepts or rejects new referrals, assigns accepted first visits to permissible days, chooses any visits to divert to an on-call nurse, and selects the regular nurse's daily routing and overtime quantities. Only new referrals may be rejected. Accepted patients remain under care until discharge. Diversion transfers one visit to an on-call nurse and does not discharge the patient. Referrals arriving during a day do not require service that day, and visits have no within-day appointment restrictions.

The selected formulation consists of two sequential optimization problems: the full D-ALP, followed by a daily greedy optimization using its optimal dual prices. The D-ALP represents an affine approximation to the discounted infinite-horizon value function. It is not an exact dynamic-programming formulation. All scheduled-patient feature dimensions and the complete feasible action set are retained.

## Sets and indices

- `K` is the number of service types, and `k` ranges from one through `K`.
- `L` is the number of service regions. Both `l` and `l'` range from one through `L` in routing constraints. Location zero is the depot. Travel-time data include the depot and every region.
- `T` is the rolling planning horizon, obtained by taking the largest value among all intervisit intervals `h_k` and all first-visit targets `T_k`. The day index `t` ranges from one through `T`, with day one denoting the current day. At the next decision epoch, each future day moves one position closer.
- `J_k` is the maximum required number of visits for service type `k`. The completed-visit index `j` ranges from zero through one less than `J_k`; its range therefore depends on the service type. Every reference to all scheduled-patient indices uses the complete ranges of `t`, `k`, `l`, and `j`.
- `\Theta` contains exactly those valid scheduled-patient indices for which either at least one visit has been completed and the scheduled day is later than `h_k`, or no visit has been completed and the scheduled day is `T_k` or later. These are structural-zero state coordinates.
- `S` is the complete finite state set defined by the state domains and structural zeros below. Each unrestricted state coordinate ranges over all nonnegative integers up to the integer part of its supplied bound. Structural-zero coordinates have only the value zero. This Cartesian product is not replaced by sampled states.
- `A_s` is the complete feasible action set for state `s`, including the associated selected routing auxiliaries. Its membership rules are the action constraints and semantic domains below.

The full D-ALP is indexed by every state in `S` and every feasible action realization in its `A_s`. Although `S` is finite, continuous action and auxiliary quantities can make this full index set infinite. A restricted collection of columns does not define the full model.

## Parameters and derived quantities

### Operational data

For each service type, `h_k` is the positive integer number of days between consecutive visits, `T_k` is the positive integer latest permissible day for an accepted first visit, and `J_k` is a positive integer visit-count bound. A value of one for `J_k` is permitted. The deterministic, nonnegative service duration `e_k` includes a small allowance for replacing actual patient locations by region centers.

The finite, nonnegative travel time `d_{ll'}` is supplied for every ordered pair of travel locations, including the depot. Regions are represented by centers of equal-sized squares. The geographical setting can use a circular grid with Manhattan distances or an asymmetric area; travel-time symmetry is not imposed universally. Each daily route starts and ends at the depot.

The finite, nonnegative parameters `\chi` and `\chi'` specify regular shift duration and maximum overtime. All service and travel durations use a common time unit. The parameter `M` is a supplied finite positive big-number coefficient. No numerical construction or sufficient deactivation bound for `M` is specified.

The finite, nonnegative bounds `x^{\max}_{tklj}` and `y^{\max}_{kl}` define the state space. Their effective integer endpoints are their integer parts. These bounds do not prescribe how an out-of-range stochastic transition should be handled.

### Stochastic data

The random variable `\hat J_k` is the total required visit count for service type `k`. Its complete probability distribution is supplied on nonnegative integer counts up to `J_k`; a universal minimum of one is not imposed. The derived quantity `\mathbb E[\hat J_k]` is calculated by weighting each possible visit count by its probability and adding the results.

The continuation probability `p_{kj}` is the probability that `\hat J_k` reaches at least visit number `j`, conditional on reaching at least the preceding visit number. It is obtained by dividing the corresponding upper-tail probabilities when the conditioning probability is positive. No value is assigned when the conditioning event has probability zero. Every continuation probability actually consumed by the transition evaluator must be defined, even when its accompanying patient count happens to be zero.

For every service type and region, `Y_{kl}` is the stationary daily referral count, and `\mathbb E[Y_{kl}]` is its exact finite mean. These distributions are independent across service types and regions. Their general mathematical specification remains a supplied count law. A finite probability mass function or a Poisson law can encode an instance without restricting the general model to those families. A positive-rate Poisson law has unbounded support and is not silently truncated to a finite state bound.

The parameter `\gamma` is the daily discount factor. A finite feasible D-ALP solution requires it to be less than one because of normalization and nonnegative state-action weights. No additional lower endpoint or universal numerical value is specified here.

### Cost coefficients

The finite stakeholder preference weights are `\zeta^r`, `\zeta^z`, `\zeta^u`, and `\zeta^q`. No universal numerical values or sign restrictions are imposed on these weights.

For each service type, the whole-referral rejection cost `R_k` is obtained by multiplying `\zeta^r`, `\mathbb E[\hat J_k]`, and `e_k`. The per-visit diversion cost `Z_k` is obtained by multiplying `\zeta^z` and `e_k`. The unit overtime cost `U` takes the value of `\zeta^u`, and the unit travel-time cost `Q` takes the value of `\zeta^q`.

Rejection cost represents expected lost service over the entire referral. Diversion cost covers on-call service and loss of continuity of care, and does not depend on location.

### State-relevance coefficients

The tuning parameter `\varepsilon` is fixed before solving the D-ALP. It is not a decision variable. Zero is explicitly permitted, while no universal value or complete admissible interval is specified.

For every valid scheduled-patient coordinate, `\mathbb E_\alpha[X_{tklj}]` takes the value `\varepsilon` outside `\Theta` and zero inside `\Theta`. For every service type and region, `\mathbb E_\alpha[Y_{kl}]` takes the value `\mathbb E[Y_{kl}]`. These are the operative relevance coefficients.

The relevance notation also has a weighted-state interpretation: `\alpha(s)` weights each state in `S`; `\mathbb E_\alpha[X_{tklj}]` is the sum of the state coordinate `x_{tklj}` weighted by `\alpha(s)` over all states, and `\mathbb E_\alpha[Y_{kl}]` is defined analogously using `y_{kl}`. The accompanying exact-LP interpretation uses strictly positive `\alpha(s)`, but no normalization of these weights is specified. Strictly positive weights cannot give a zero moment to a coordinate that is positive in any state. Consequently, the allowed zero value of `\varepsilon` need not admit that interpretation. The operative coefficient recipe is retained without adding a normalization or requiring a strictly positive-weight representation.

The arrival mean `\mathbb E[Y_{kl}]`, relevance coefficient `\mathbb E_\alpha[Y_{kl}]`, and conditional transition expectation `\mathbb E[X'_{tklj}(s,a)]` have distinct roles, even where numerical values coincide.

## States, decisions, and auxiliary quantities

A state `s` consists of the scheduled-patient vector `\vec x` and referral vector `\vec y`. The coordinate `x_{tklj}` counts patients of service type `k` in region `l` who have completed `j` visits and have their next visit assigned to day `t`. Patients who have completed `J_k` visits have left the system. The coordinate `y_{kl}` counts new referrals awaiting an acceptance decision. State coordinates index the D-ALP and are fixed inputs to a daily greedy problem; they are not additional daily decision variables.

The D-ALP decision vector `\vec\beta` contains one continuous variable `\beta(s,a)` for every complete feasible state-action realization. These variables are nonnegative weights, not ordinary probabilities with total mass one.

An action `a` comprises `\vec r`, `\vec n`, `\vec z`, `\vec o`, and `u`:

- `r_{kl}` is the number of rejected new referrals for service type `k` and region `l`.
- `n_{tkl}` is the number of accepted new referrals whose first visit is assigned to day `t`, for every day, service type, and region.
- `z_{kl}` is the number of current-day visits diverted to an on-call nurse, for every service type and region.
- `o_{ll'}` is the binary indicator described as identifying whether the nurse serves region `l` before region `l'`. It exists for every ordered region pair, including diagonal pairs. Its algebraic restrictions are exactly those stated below.
- `u` is the current day's overtime duration.

The counts `r_{kl}`, `n_{tkl}`, and `z_{kl}` are nonnegative integers by their stated meanings. Rejections and each permissible first-visit assignment cannot exceed the corresponding available referrals. Assignments beyond `T_k` are zero. These semantic domains are not separately numbered domain rows in the printed action block.

The routing auxiliaries are the binary visit-location indicator `w_l`, accumulated depot-to-region travel time `f_l`, total daily travel time `q`, and total daily tour duration `g`. The quantities `u`, `f_l`, `q`, and `g` are continuous, nonnegative durations; no integer time restriction is imposed. The lower bound on `f_l` and the remaining duration relationships are specified below.

Each feasible action realization retains its selected `w_l`, `f_l`, `q`, and `g`. The notation `q(s,a)` means the selected `q` from that same realization. Feasible realizations with identical states and primary action components but different auxiliary selections remain distinct; their costs must not be merged. There is no separate rule that uniquely selects or independently minimizes the auxiliaries.

The parent ALP has the unrestricted continuous intercept `\eta`, the nonnegative continuous scheduled-patient coefficients `\tau_{tklj}`, collected in `\vec\tau`, and the nonnegative continuous referral coefficients `\rho_{kl}`, collected in `\vec\rho`. The coefficient `\tau_{tklj}` represents the marginal approximate discounted cost of another patient in that scheduled-visit coordinate; `\rho_{kl}` represents the corresponding marginal cost of another referral. All scheduled-patient coefficients, including those indexed by `\Theta`, are retained.

## Stochastic transitions and expectation evaluator

The next state is denoted by `s'`, with scheduled-patient vector `\vec x'` and referral vector `\vec y'`. The random scheduled-patient vector is `\vec X'`. For every state in `S`, every action in `A_s`, and every valid scheduled-patient coordinate, the following five cases define `X'_{tklj}(s,a)` and its expectation `\mathbb E[X'_{tklj}(s,a)]`.

1. When `j` is one and `t` is `h_k`, the trial count is the current-day first-visit state count `x_{1,kl,0}` together with the newly assigned current-day first visits `n_{1,kl}`. The next-state count is binomial with that many trials and probability `p_{k,2}`. Its expectation is the trial count multiplied by that probability.
2. When `j` is at least two and `t` is `h_k`, the trial count is the current-day state count for the same service type and region with one fewer completed visit, denoted by `x_{1,kl,j-1}`. The next-state count is binomial with that many trials and probability `p_{k,j+1}`. Its expectation is the trial count multiplied by that probability.
3. When `j` is nonzero and `t` is earlier than `h_k`, the next-state count is the existing state count for the same service type, region, and completed-visit count scheduled one day later. This shift is deterministic, so its expectation is the same count.
4. When `j` is zero and `t` is earlier than `T_k`, the next-state count combines the existing first-visit state count scheduled one day later with the newly accepted first visits assigned to that later day. This shift is deterministic, and its expectation is that combined count.
5. Every remaining coordinate is zero, with zero expectation.

The notation `B(x,p)` denotes the binomial count with trial count `x` and success probability `p`. The first two cases include diverted patients because their current visits are still served. Existing follow-up state entries scheduled one day beyond `h_k` are structural zeros, so no additional carried-over term appears in these cases. When `J_k` is one, there is no valid coordinate with `j` equal to one, and no first-continuation branch or associated probability is evaluated.

The vector `\vec\xi`, with elements `\xi_{klj}`, counts patients served on the preceding day who need another visit. Its elements are independent. The next referral counts are independent across service types and regions and independent of `\vec\xi`. The transition probability `\mathbb P(s'\mid s,a)` is formed by multiplying the applicable continuation-count probabilities and referral probabilities, while enforcing every deterministic shift exactly. A candidate next state inconsistent with a deterministic branch has probability zero.

No clipping, overflow, or arrival-conditioning convention is supplied to reconcile these transitions with the finite bounds defining `S`. An interpretation as a closed finite-state decision process therefore requires a separate support check for all feasible state-action realizations. For a binomial branch with positive success probability, the largest possible count is its trial count; with zero success probability, the count is always zero. Deterministic shifts and the full arrival support must also respect their bounds. Failure of this property must not be repaired by silently changing distributions, state transitions, or feasible actions. The displayed expectation coefficients can still be evaluated independently of this closure issue when their required probabilities are defined.

## Costs, value approximation, and objectives

### Immediate cost (14)

For each feasible realization, `c(s,a)` adds four components: rejection counts `r_{kl}` weighted by `R_k` over every service type and region; diversion counts `z_{kl}` weighted by `Z_k` over the same pairs; overtime `u` weighted by `U`; and the realization's selected travel time `q(s,a)` weighted by `Q`. Thus the same selected `q` participates in routing feasibility and cost evaluation.

### Affine value approximation (17)

For each state in `S`, `\widetilde v(s)` consists of the intercept `\eta`, the sum of every scheduled-patient state coordinate `x_{tklj}` weighted by its `\tau_{tklj}`, and the sum of every referral coordinate `y_{kl}` weighted by its `\rho_{kl}`. This approximation retains the full four-index scheduled-patient coefficient family.

### D-ALP objective (20a)

Minimize the total immediate cost weighted by `\beta(s,a)` over every state in `S` and every complete feasible action realization in `A_s`. Each contribution uses `c(s,a)` evaluated with that realization's retained auxiliaries. The variables optimized at this stage are `\vec\beta`.

The optimal multipliers of normalization, scheduled-patient moments, and referral moments supply `\eta^*`, `\tau^*_{tklj}`, and `\rho^*_{kl}`, respectively. Together they form the policy parameter set `\pi^*`. The first multiplier is unrestricted in sign, while the latter two families are nonnegative. Arbitrary supplied coefficients do not acquire optimal-policy status merely by being used in a daily problem.

### Greedy daily objective (22)

At a fixed observed state `s` in `S`, select an action and its associated auxiliaries from the complete `A_s`. Minimize immediate cost `c(s,a)` plus the discounted approximate expected next-state value. To construct that next-state value, start with `\eta`, add the expected next-state scheduled-patient coordinate `\mathbb E[X'_{tklj}(s,a)]` weighted by `\tau^*_{tklj}` over every valid feature index, and add each arrival mean `\mathbb E[Y_{kl}]` weighted by `\rho^*_{kl}` over every service type and region. Apply the discount factor `\gamma` to the entire next-state value.

The intercept is deliberately written as unstarred `\eta`, matching the stated daily objective; it is constant with respect to the action. The arrival contribution is also action-independent. The transition expectations are evaluated by the complete five-case rule above. The D-ALP and greedy objectives are sequential, not combined into one simultaneous objective.

The collected expansion (23) differs only by collecting action-independent terms into an unspecified constant. Its printed first-continuation coefficient `\tau^*_{tkl,1}` is outside the valid feature range when `J_k` is one. The operative daily objective is therefore (22) with the complete expectation evaluator; no out-of-range coefficient convention or extra visit-count restriction is introduced.

### Parent ALP objective (18a)

The parent ALP maximizes the intercept `\eta`, with coefficient one, plus all scheduled-patient coefficients `\tau_{tklj}` weighted by `\mathbb E_\alpha[X_{tklj}]`, plus all referral coefficients `\rho_{kl}` weighted by `\mathbb E_\alpha[Y_{kl}]`. Its variables are `\eta`, `\vec\tau`, and `\vec\rho`. This parent formulation explains the dual-price linkage; it is not an additional simultaneous objective or an extra daily feasibility problem.

## Constraint families

### D-ALP normalization (20b)

Over every state in `S` and every feasible realization in `A_s`, add all `\beta(s,a)` values and multiply the total by the difference between one and `\gamma`. The result must be one. This fixes the discounted total weight; the weights themselves are not required to sum to one.

### D-ALP scheduled-patient moments (20c)

For each valid `t`, `k`, `l`, and `j`, form a contribution from every state-action realization by subtracting the discounted conditional expectation `\mathbb E[X'_{tklj}(s,a)]` from its current coordinate `x_{tklj}` and weighting that difference by `\beta(s,a)`. The sum over the complete state-action index set must be at least `\mathbb E_\alpha[X_{tklj}]`. This imposes the scheduled-patient moment requirement. Rows indexed by `\Theta` remain present.

### D-ALP referral moments (20d)

For each service type `k` and region `l`, subtract the arrival mean `\mathbb E[Y_{kl}]` discounted by `\gamma` from the current referral count `y_{kl}` in each state-action realization. Weight the difference by `\beta(s,a)` and add over every state and feasible realization. The result must be at least `\mathbb E_\alpha[Y_{kl}]`. The arrival mean on the left and relevance coefficient on the right retain their distinct definitions.

### D-ALP nonnegativity (20e)

For every state in `S` and every realization in `A_s`, the continuous variable `\beta(s,a)` must be nonnegative. This supplies the domain of every full D-ALP state-action weight.

### Scheduled-patient state domain (1)

For every valid scheduled-patient index, `x_{tklj}` must be a nonnegative integer no larger than `x^{\max}_{tklj}`. These restrictions define membership in `S`; they do not introduce scheduled-patient decisions into the D-ALP master or a fixed-state daily problem.

### Referral state domain (1)

For every service type and region, `y_{kl}` must be a nonnegative integer no larger than `y^{\max}_{kl}`. This defines the referral-coordinate part of `S`.

### Structural-zero state coordinates

For every index in `\Theta`, `x_{tklj}` must be zero. Thus follow-up states cannot be scheduled later than their intervisit interval, and existing first-visit states can be nonzero only before their first-visit target. These are restrictions on states, not restrictions setting `\tau_{tklj}` to zero.

### Referral acceptance balance (2)

For each service type and region, `r_{kl}` must equal the current referral count `y_{kl}` after subtracting all accepted first-visit assignments `n_{tkl}` from day one through `T_k`. Together with nonnegative integer count domains, this allocates every new referral either to rejection or to one permissible first-visit day.

### First-visit target support

For each service type and region, `n_{tkl}` must be zero on every planning day later than `T_k`. The variables retain the complete day range through `T`, but accepted first visits use only their permitted waiting window. This restriction follows from the assignment meaning and is not an additional numbered equation.

### Diversion availability (3)

For each service type and region, `z_{kl}` cannot exceed the total of today's existing scheduled visits `x_{1,klj}`, counted over all valid completed-visit indices, and newly assigned first visits `n_{1,kl}`. Only visits actually due today may be diverted.

### Location activation (4)

For each region `l`, count all existing current-day visits over service types and completed-visit indices, add all newly assigned current-day first visits, and subtract all diverted visits. This remaining regular-nurse visit count cannot exceed `M` multiplied by `w_l`. A positive remaining count therefore requires the location indicator to be active; the supplied coefficient also bounds that count when the indicator is active.

### Location-indicator domain (5)

For every region, `w_l` must be either zero or one. It indicates a location selected for visiting, subject to the stated activation and travel rows; no additional equivalence between activation and a positive visit count is imposed.

### Depot-to-location travel lower bound (6)

For every region, `f_l` must be at least the direct depot-to-region travel time `d_{0,l}`. This lower bound applies whether or not `w_l` is active.

### Printed precedence travel rows (7)

For every ordered pair of distinct regions `l` and `l'`, begin with `f_l` and add `M` multiplied by the quantity obtained from two by adding `o_{ll'}` and subtracting both `w_l` and `w_{l'}`. The result must be at least `f_{l'}` plus the travel time `d_{l'l}` from region `l'` to region `l`.

This is the exact specified relationship among the accumulated travel quantities and indicators. Its direction and signs are retained. No reciprocal-ordering, antisymmetry, or additional tour-repair relationship is imposed, and no unsupported claim is made that the supplied `M` always deactivates a row.

### Precedence-indicator domain (8)

For every ordered region pair, including equal-region pairs, `o_{ll'}` must be either zero or one. Diagonal indicators remain in this family even though they do not appear in the distinct-region travel rows. There is no additional equation linking opposite-direction indicators.

### Return-to-depot travel rows (9)

For every region, accumulated travel `f_l` plus return travel `d_{l,0}` cannot exceed total daily travel `q` augmented by `M` multiplied by the difference between one and `w_l`. When the region indicator is active, `q` must cover the accumulated travel and return to the depot. The printed row also remains operative for inactive indicators with its stated allowance.

### Tour-duration definition (10)

The scalar `g` must equal total travel time `q` plus the total service time of all current-day visits served by the regular nurse. For each service type, obtain that visit count by adding the existing current-day counts over regions and completed-visit indices, adding newly assigned current-day first visits over regions, and subtracting diversions over regions. Multiply the resulting count by `e_k` and add across service types. This defines the full current-day work duration.

### Shift and overtime capacity (11)

The tour duration `g` cannot exceed the regular shift `\chi` extended by selected overtime `u`. This scalar restriction limits the regular nurse's total current-day work.

### Overtime limit (12)

The selected overtime `u` cannot exceed `\chi'`. Together with its nonnegative duration domain, this limits the daily extension of the shift.

### Geographical accessibility premise

For every region, the travel time `d_{0,l}` from the depot, the longest service duration among all `e_k`, and return travel `d_{l,0}` must together fit within `\chi`. This is a relationship among input parameters, ensuring that a single visit of even the longest service type is geographically accessible within a regular shift. It is not a decision-dependent routing repair.

### Parent ALP inequalities (18b)

For every state in `S` and every complete feasible action realization in `A_s`, form an intercept contribution by multiplying `\eta` by the difference between one and `\gamma`. Add, over every scheduled-patient feature, its coefficient `\tau_{tklj}` multiplied by the current state count after subtracting its discounted expected next-state count. Also add, over every service type and region, `\rho_{kl}` multiplied by the current referral count after subtracting the discounted arrival mean. The complete result cannot exceed `c(s,a)` for that realization.

These inequalities constrain the parent affine value approximation and establish its connection to the D-ALP multipliers. They are not appended as extra primal constraints to the D-ALP or as extra feasibility rows in the daily greedy problem.

### Parent ALP scheduled-patient coefficient domain (18c)

For every valid scheduled-patient index, including those in `\Theta`, `\tau_{tklj}` must be nonnegative and continuous. The same domain applies to the corresponding optimal D-ALP moment multipliers used by the policy. Structural-zero states do not require zero coefficients.

### Parent ALP referral coefficient domain (18c)

For every service type and region, `\rho_{kl}` must be nonnegative and continuous. This is the domain of the parent referral coefficients and the corresponding optimal D-ALP multipliers. The intercept `\eta` remains unrestricted in sign.
