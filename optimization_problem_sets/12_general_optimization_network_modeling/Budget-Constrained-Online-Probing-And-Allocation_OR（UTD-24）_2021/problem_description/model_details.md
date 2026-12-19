# Budget-constrained, unit-weight online probing

The controller processes arrivals over a finite horizon. Each arrival has an observable public type and an initially unknown random reward. The controller may accept immediately, reject immediately, or spend a probing unit to learn the reward before deciding whether to accept. Every acceptance consumes one resource unit, and every probe consumes one probing unit. The objective is to collect rewards while managing both budgets.

The selected design consists of the continuous linear program designated Equation (7), the two-stage relaxed values designated Equation (8), Algorithm 2, and their Bellman linkage. The linear program is a relaxation of the information-augmented Offline problem. It is not asserted to be an exact reformulation of the Offline dynamic program. Probing is budget constrained; there is no probing-cost term.

## Sets, indices, and information

- `[n]` is the set of public types numbered from one through `n`. The indices `j` and `i` denote public types.
- `[m]` is the set of reward subtypes numbered from one through `m`, separately for each public type. The index `k` denotes a subtype.
- `[T]` is the set of periods numbered from one through `T`. Execution starts at `T` and counts down to one. The index `t` is the number of periods remaining. Each period has an integer first stage and a second stage one half-step later.
- `\mathrm a`, `\mathrm p`, and `\mathrm r` denote acceptance, probing, and rejection. All three are available first-stage action labels. After probing, the second-stage action labels are `\mathrm a` and `\mathrm r`. Without probing there is no second-stage decision.
- `\mathcal S` is the state space. Each state records nonnegative integer budgets `b_h` and `b_p`, together with a marker `\diamond`. The marker is `\emptyset` at the first stage and records `\mathrm a`, `\mathrm p`, or `\mathrm r` at the second stage. No finite truncation of the budget coordinates is imposed.
- `\Omega`, `\Sigma`, and `\mathbb P` denote the outcome space, event sigma-algebra, and probability law. An outcome is denoted by `\omega`.
- `\xi^t` is the public type observed at the first stage. The second-stage input `\xi^{t-1/2}` identifies the same public type and its realized reward subtype. The associated reward is denoted by `r_{\xi^{t-1/2}}`.
- `\mathcal F_t` is the natural information available from inputs already observed at stage `t`, including elapsed second-stage inputs. Online decisions are non-anticipative with respect to this information.
- `\Theta` contains exactly the periods in `[T]`. For each augmentation index `\theta`, `G_\theta` reveals `\xi^\theta`. The collection `G_\Theta` therefore reveals every public type in advance. The augmented information `\mathcal G_t` consists of the observed history together with these public types. It contains `\mathcal F_t`, and information accumulates as execution proceeds, so `\mathcal G_{t-1}` contains `\mathcal G_t`. Offline uses this augmented information but does not know future reward realizations.
- `\mathcal U` and `\Xi` are the generic action and input spaces used in the Bellman framework. The probing specialization uses the stage-dependent actions and inputs described above.
- `\mathcal B(t,b_h,b_p)` is the Bellman exclusion event for a period and residual budget pair. It is determined by optimal-solution tests described below, not supplied as a list or imposed as an LP restriction.

## Parameters and derived quantities

The dimensions `n`, `m`, and `T` are positive integers. No particular numerical cardinalities or horizon are fixed.

The vector `\mathbf p` is the common marginal public-type distribution. Its component `p_j` is a probability between zero and one, and the components over `[n]` sum to one. Public types need not be independent across periods. If a full public-type process law is supplied, every period must have this same marginal distribution. Independent categorical public arrivals are one admissible choice; a joint distribution over complete public-type sequences is another. A joint law must assign nonnegative probabilities totaling one and must preserve every prescribed period marginal.

For every public type `j` and subtype `k`, `r_{jk}` is a finite real reward and `q_{jk}` is its conditional probability. For each type, the rewards increase strictly in subtype order, and `r_{jm}` is strictly positive. Lower outcomes may be negative. Each `q_{jk}` lies between zero and one, and the probabilities over `[m]` sum to one for each `j`. Zero-probability entries are permitted. The random reward `R_j` is drawn independently for each arrival using the conditional distribution of its public type.

For each `j` in `[n]`, `\bar r_j` is the expected reward of accepting without probing. Construct it by weighting each `r_{jk}` by `q_{jk}` and adding the weighted rewards over all `k` in `[m]`. It may be negative. The operative objective coefficient is `\bar r_j`, distinct from a realized reward `r_{jk}`.

The parameter `w_j` is one for every public type. Acceptance therefore uses one resource unit regardless of type, and probing uses one probing unit regardless of type.

The initial budgets `B_h` and `B_p` are nonnegative integers. For an individual LP call, `b_h` and `b_p` are its nonnegative integer residual budgets. Neither initial nor residual budgets have an imposed ordering or an imposed upper bound based on `T`. Zero budgets are included. The cases of no probing budget and probing budget sufficient for the entire horizon are permitted boundary cases.

The LP arrival-total vector `\mathbf z` has one nonnegative real component `z_j` for each public type. These totals need not be integers, normalized probabilities, or counts summing to a particular horizon. An explicit LP call supplies both residual budgets and this vector.

For each `j` in `[n]`, `Z_j^t` counts occurrences of public type `j` among the remaining periods numbered one through `t`. The vector `Z^t` collects these counts. Its entries are nonnegative integers totaling `t`, and every entry of `Z^0` is zero. Offline relaxation calls use these realized counts.

Online instead uses the unconditional expectation of `Z^t`. Its component for public type `j` is obtained by multiplying `t` by `p_j`. This follows from the common period marginals and linearity of expectation; it does not require independent public types. The forecast is formed before the current public type is observed.

A realized input stream supplies one public type and one reward subtype per period. Stored future inputs must remain hidden from Online until their observation stage. Generated positive-probability observations must respect the selected public-type law and the conditional subtype probabilities. Conditioning on a zero-probability history does not define an arbitrary replacement distribution.

## Decision variables and state quantities

The LP has five continuous action-summary families:

- `x_{j\mathrm a}` counts type-`j` arrivals accepted without probing, for every `j` in `[n]`.
- `x_{j\mathrm p}` counts type-`j` arrivals probed, for every `j` in `[n]`.
- `x_{j\mathrm r}` counts type-`j` arrivals rejected without probing, for every `j` in `[n]`.
- `x_{jk\mathrm a}` counts probed arrivals of public type `j` and subtype `k` subsequently accepted, for every `j` in `[n]` and `k` in `[m]`.
- `x_{jk\mathrm r}` counts probed arrivals of public type `j` and subtype `k` subsequently rejected, over the same index scope.

The vector `\mathbf x` concatenates these five families and introduces no additional variables. All components are nonnegative continuous quantities, with no separately imposed finite upper bounds. They are aggregate LP summaries, not integer decisions for individual arrivals.

For every period, `X^t` is an optimizer of the online LP call. The vector `\bar X` is an optimizer of a realized-count LP used in the analytical tests. Both instantiate the same five families rather than add duplicate variables to one LP. The scalar `P` denotes the optimal value of a call with its specified budgets and arrival totals.

The first-stage decision `\hat U^t` is categorical, choosing acceptance, probing, or rejection. Its storage encoding assigns zero to acceptance, one to probing, and two to rejection. The local second-stage decision `u` exists only after probing and chooses acceptance or rejection; its storage encoding assigns zero to acceptance and one to rejection. These encodings do not impose integrality on any LP summary. Elsewhere in the framework, `u` is a bound action index.

The quantities `B_h^t`, `B_p^t`, and their budget vector `\mathbf B^t` are runtime residual budgets. The state `S^t` records the current state. They follow initialization and transitions rather than form independently optimized budget variables.

## Objective

Every Equation (7) call maximizes the total reward represented by its acceptance summaries. Over all `j` in `[n]` and `k` in `[m]`, weight `x_{jk\mathrm a}` by the revealed reward `r_{jk}`. Add these contributions to the contributions obtained by weighting `x_{j\mathrm a}` by `\bar r_j` over all `j` in `[n]`. Probing alone and rejection contribute no objective reward.

The resulting optimum is `P`. Algorithm 2 repeatedly solves this objective and interprets an optimizer as action scores; it does not replace the design with a single deterministic optimization of the entire online policy.

## Constraints and action-selection requirements

### Resource budget

For each LP call, add every `x_{jk\mathrm a}` over public types and reward subtypes and every `x_{j\mathrm a}` over public types. Their combined total must not exceed `b_h`. This accounts for one resource unit per acceptance, whether acceptance occurs before or after probing.

### Probing budget

For each LP call, the total of `x_{j\mathrm p}` over all `j` in `[n]` must not exceed `b_p`. Every probed arrival uses one probing unit, regardless of its eventual acceptance or rejection.

### Public-type balance

For every `j` in `[n]`, the combined quantities `x_{j\mathrm a}`, `x_{j\mathrm p}`, and `x_{j\mathrm r}` must equal `z_j`. This partitions the supplied public-type total completely among the three first-stage actions.

### Subtype balance

For every `j` in `[n]` and `k` in `[m]`, the combined quantities `x_{jk\mathrm a}` and `x_{jk\mathrm r}` must equal the quantity obtained by weighting `x_{j\mathrm p}` by `q_{jk}`. This allocates the prescribed subtype fraction of probed type-`j` arrivals between acceptance and rejection. A zero subtype probability forces both corresponding summaries to zero through this balance and nonnegativity.

### Nonnegativity

Every component of `\mathbf x` must be a nonnegative real number. This applies to all five action-summary families over their complete index sets. No integer or binary restriction applies to these LP variables.

### Online optimal-summary selection

Execute periods from `T` down to one. Before observing `\xi^t`, obtain `X^t` by completely solving Equation (7) with resource budget `B_h^t`, probing budget `B_p^t`, and arrival totals given by the unconditional expectation of `Z^t`. The solution must maximize the stated LP objective subject to all five LP constraint families. This is an algorithmic requirement, not another row inside the LP.

### First-stage score rule

After observing public type `j` through `\xi^t`, select `\hat U^t` from the actions whose scores `X^t_{j,u}` are largest among acceptance, probing, and rejection. Every maximizing action remains eligible. No particular tie-breaking rule or separate budget-feasibility override is specified.

### Post-probing score rule

In each period where `\hat U^t` selects probing, observe the reward subtype `k` for public type `j`. Choose the local action `u` from acceptance and rejection by maximizing the corresponding scores `X^t_{j,k,u}`. Use the same optimizer `X^t` obtained before observing the public type. There is no second LP solve, no prescribed tie-breaking rule, and no second-stage decision when the first-stage action was acceptance or rejection.

## Initialization, transitions, and reward timing

Initialize `B_h^T` with `B_h` and `B_p^T` with `B_p`. The first-stage marker is `\emptyset`.

At the first stage, acceptance reduces the resource budget by one and records marker `\mathrm a`; probing reduces the probing budget by one and records marker `\mathrm p`; rejection changes neither budget and records marker `\mathrm r`. Every first-stage transition has reward zero.

At the second stage, marker `\mathrm a` delivers the realized reward `R_j` without further expenditure. Marker `\mathrm p` permits acceptance, which spends one resource unit and delivers the realized reward, or rejection, which spends no additional budget and delivers zero. Marker `\mathrm r` delivers zero without expenditure. The marker then resets to `\emptyset`, and the resulting budgets become those for the next period.

Thus each probe reduces the period's probing budget once, and each acceptance reduces its resource budget once, whether acceptance was immediate or followed a probe. Budgets remain in their nonnegative state domain.

On positive-probability trajectories, the stated score rules respect these boundaries by the supplied balance argument. At zero resource budget, all acceptance scores are zero. An observed type with positive `p_j` has a strictly positive total first-stage score, so zero-score acceptance cannot maximize. The same reasoning excludes probing when the probing budget is zero. If probing is selected, its score is positive; a realized subtype with positive `q_{jk}` consequently has a positive total second-stage score. At zero resource budget, rejection then has the larger score. This argument adds neither an override nor a tie-breaking convention.

## Two-stage relaxed values

At a first-stage state, `\varphi` is the optimal value `P` using residual budgets `b_h` and `b_p` and realized remaining counts `Z^t`, with information argument `\mathcal G_t`.

At the second stage, all continuation calls use `Z^{t-1}`. The budgets `b_h` and `b_p` are already the second-stage residual budgets, so any first-stage expenditure has already occurred. Equation (8) specifies the following cases:

- With marker `\mathrm a`, the value is the realized reward `r_{\xi^{t-1/2}}` plus the continuation LP value at unchanged second-stage budgets.
- With marker `\mathrm p`, compare two values and take the larger. Acceptance contributes the realized reward plus a continuation LP value with the resource budget reduced by one and the probing budget unchanged. Rejection contributes the continuation LP value with both second-stage budgets unchanged.
- With marker `\mathrm r`, the value is the continuation LP value with both budgets unchanged and no current reward.

This execution version expressly selects the second-stage information `\mathcal G_{t-1/2}` printed on original physical pages18 and38, and uses negative infinity for the empty feasible set of the same continuation LP requirements. The operative definition, proof and archived source conflicts appear in this execution directory's `02_mathematical_model.tex`; the unchanged archived original is at `../paper/02_mathematical_model.tex`.

## General relaxation and estimation framework

For a time `t` and state `s`, the generic representation uses a feature `f_t` of the input history from the initial period through the current period together with augmentation `G_\Theta`. The functions `h_t` and `g_t` describe its objective and constraint vector. The value `\varphi` is obtained by maximizing `h_t` over a real vector `\mathbf x` indexed by actions in `\mathcal U` and inputs in `\Xi`, requiring every component of `g_t` to be nonpositive. Each `x_{u,\xi}` summarizes remaining uses of action `u` for input `\xi`, or serves as its score.

The non-anticipative estimate `\hat\varphi` replaces the feature by its conditional expectation given `\mathcal F_t` and then performs the corresponding optimization with vector `\mathbf y`. Its entries `y_{u,\xi}` are scores over the same action and input indices. This averages the feature before optimization; it does not take the conditional expectation of an already optimized value. The functions remain abstract, and this representation adds no separate independently parameterized model to the probing specialization.

The generic policy initializes `S^T`, solves for these scores at the current state, chooses a highest-scoring action for the observed input, collects immediate reward through `\mathcal R`, and obtains `S^{t-1}` through the transition map `\mathcal T`. For probing, Algorithm 2 supplies the specific optimization and the two-stage transitions above.

A separate probing-specific description uses an expectation of `Z^t` subscripted by `\xi^{t-1/2}`. That expression is not identified with the unconditional expectation used by Algorithm 2. The operative policy retains Algorithm 2's unconditional forecast and its order of solving before observing the current public type.

## Bellman linkage and analytical conditions

These statements define the benchmark and retain analytical definitions and claims from the source. They are not additional rows of Equation (7); the final section records the selected execution form and the analytical counterexample.

### Benchmark value and feasible actions

The function `V` is the optimal benchmark value under augmented information. For each period `t` and state `s`, consider every action `u` in `\mathcal U`. Its return consists of immediate reward `\mathcal R` evaluated at `s`, `\xi^t`, and `u`, followed by the conditional expected next-period value at the successor state supplied by `\mathcal T`. The next-period value uses `\mathcal G_{t-1}`, and the expectation is conditional on `\mathcal G_t`. The largest such return defines `V`. At time zero, `V` is zero for every state.

An action is feasible when its immediate reward is greater than negative infinity. For every state in `\mathcal S` and input in `\Xi`, the feasible-action set is nonempty. Immediate rewards have a finite supremum over all states, inputs, and actions. The calligraphic maps `\mathcal R` and `\mathcal T` are distinct from subtype rewards and the horizon `T`.

### Initial comparison, terminal value, and measurability

At each period, `\varphi` and `L_B` must be measurable with respect to `\mathcal G_t`. At the initial state `S^T`, the conditional expected benchmark value given `\mathcal G_T` must not exceed the initial relaxed value. At time zero, `\varphi` is zero for every `s` in `\mathcal S`.

The additional probing-specific initial comparison holds for every permitted budget pair `b_h`, `b_p` and arrival counts `Z`: the unconditional expected benchmark value at the initial budget state must not exceed the unconditional expected relaxed value at the corresponding state with marker `\emptyset`.

### Bellman inequality and satisfying actions

For every `t` in `[T]` and every `s` in `\mathcal S`, the current relaxed value must not exceed the largest action return formed from immediate reward and conditional expected next-period relaxed value, with `L_B` added. The successor state is obtained through `\mathcal T`; the successor relaxed value uses `\mathcal G_{t-1}`, and its expectation is conditional on `\mathcal G_t`.

An action is satisfying when its own immediate reward, conditional expected successor relaxed value, and Bellman loss together reach or exceed the current relaxed value. This comparison uses that action's return rather than the maximum across actions.

### Probing-specific monotonicity

For every outcome outside `\mathcal B(t,b_h,b_p)`, the first-stage relaxed value must not exceed the largest conditional expected second-stage relaxed value among the three first-stage actions. The expectation is over `\xi^{t-1/2}` conditional on `\mathcal G_t`, while the second-stage relaxed value in this statement uses `\mathcal G_{t-1/2}`.

The budget pair denoted by `s_\diamond` is obtained by reducing `b_h` by one for acceptance, reducing `b_p` by one for probing, and leaving both unchanged for rejection. The second-stage marker records the corresponding action. First-stage immediate rewards are zero, so this comparison uses the continuation values directly.

### Maximum loss and exclusion event

The quantity `r_\varphi` is the maximum, over times, states, and feasible actions, of the current relaxed value minus that action's immediate reward and conditional expected successor relaxed value. Feasibility uses the immediate-reward convention above. The successor value and conditioning use the same information arguments as the general Bellman inequality. This is a signed difference, without an absolute value or a truncation at zero.

To determine the exclusion event, fix realized current public type `i`, realized subtype `k`, residual budgets, and counts `Z^t`. Consider the entire set of optimal solutions `\bar X` of the corresponding realized-count LP. The following alternatives are sufficient:

1. Some optimizer has `\bar X_{i\mathrm a}` at least one; acceptance is satisfying.
2. Some optimizer has `\bar X_{i\mathrm r}` at least one; rejection is satisfying.
3. Some optimizer has `\bar X_{i\mathrm p}` at least one and `\bar X_{ik\mathrm a}` at least one; probing followed by acceptance is satisfying.
4. Some optimizer has `\bar X_{i\mathrm p}` at least one and `\bar X_{ik\mathrm r}` at least one; probing followed by rejection is satisfying.

The outcome belongs to `\mathcal B(t,b_h,b_p)` exactly when all four alternatives fail. Each alternative may be tested separately on the optimal face by preserving the original objective at its optimal value and imposing that alternative's thresholds. Testing only one arbitrary optimizer is insufficient. These unit thresholds are analytical tests, not action-selection thresholds in Algorithm 2.

For the specified period and budget state, `L_B` takes the value `r_\varphi` on the exclusion event and zero outside it. These are derived analytical quantities, not independently chosen penalty parameters.

## Selected executable source form and retained analytical issues

The second-stage value uses information after the reward subtype is observed; the first-stage action still cannot see that reward. The first-stage information label printed in original Equation8 is archived as a conflicting form, while the half-stage form expressly printed on physical pages18 and38 is selected here.

Let `P_ext` be the extended-real supremum over precisely the same feasible set of Equation7. A negative budget contradicts the unchanged nonnegative resource-use row, making that set empty and its supremum negative infinity. For nonnegative budgets, the original attained maximum is unchanged. This completes only continuation-value expressions, creates no negative-budget physical state and changes or deletes no budget, allocation or nonnegativity requirement.

The whole algorithm still optimizes before each public-type observation and reuses the same optimizer after probing; the complete conditional benchmark uses both decision stages. The original exclusion-event loss and monotonicity claims remain explicit analytical diagnostics. A two-period example with one public type, budgets one and two, rewards negative one and positive one, and probabilities nine tenths and one tenth has initial LP value one fifth and conditional probe return nineteen hundredths, leaving a one-hundredth deficit. That source counterexample creates no extra policy constraint and does not prevent execution. No numerical execution result is claimed.

## Scope of the supplied results

Each case executes Algorithm 2 in its prescribed information order. The reported objective sums realized period rewards. The separate conditional offline benchmark sees the full public-type sequence and integrates the unknown subtypes under their conditional distribution. An optimal execution status certifies the required linear subproblems. Global optimality over online policies remains outside that certificate.
