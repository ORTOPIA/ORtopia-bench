# Nonanticipative American put with observed variance and stochastic rates

## Scenario and decision timing

The holder of an American put has the right to sell a stock at the fixed strike `K`. The holder chooses an exercise policy for a finite grid of dates, from the initial date through expiration. Before acting at each date, the holder observes the stock price, instantaneous variance, and risk-free short rate at that date and retains all earlier grid observations. The holder can exercise once or let the option expire unexercised. The market outcome space and its risk-neutral probabilities are exogenous to the holder's actions.

The problem is to take the supremum of the expected discounted reward over nonanticipative policies. The Bellman recursion below evaluates the same problem under the supplied joint path law.

## Sets and indices

- `\{0,\ldots,T\}` is the set of exercise-date indices. The index `t` ranges from the initial date zero through expiration at `T`, inclusive. The history index `i` ranges from zero through `t` for observations and from zero through the date immediately before `t` for discounting.
- `\Omega` is the market outcome space. Each outcome `\omega` is a path of ordered triples, one at each exercise date, with coordinates `s_t`, `v_t`, and `\gamma_t` in that order. `\mathcal F` is the event sigma-algebra on `\Omega`.
- `A_t` is the set of the two action labels, exercise and do not exercise, at each date `t`. `A` is the common set of complete feasible action sequences `a`. It contains one sequence for exercise at each possible date and one sequence for expiration without exercise.
- `A_t(a_0,\ldots,a_{t-1})` is the set of actions in `A_t` that extend the given feasible prefix to a prefix of some sequence in `A`. If the holder has exercised earlier, only do not exercise can extend the prefix. Otherwise both actions can. At the initial date the prefix is empty, and `A_0()` contains both actions in `A_0` because either action can be followed by do not exercise at every later date.
- `\mathcal A` is the class of policy maps from `\Omega` to `A`. `\mathcal A_{\mathbb F}` is its subset satisfying the date-by-date prefix measurability rule below.

## Required inputs and derived quantities

- `T` is a positive integer giving the number of steps to expiration. `\delta` is the common finite, strictly positive step length, in time units consistent with the rate observations. At each `t`, construct `\tau_t` by taking `t` steps of length `\delta` from time zero. The last time `\tau_T` is expiration.
- `K` is a fixed finite real strike in the same price units as `s_t`. The general model specifies no numerical strike bounds.
- `\mathbb P` is the supplied risk-neutral probability measure on `\mathcal F`. It is nonnegative and countably additive and assigns total mass one to `\Omega`. Each path has one triple per grid date. All observed coordinates are measurable and finite real, and each `v_t` is nonnegative. The support of the discrete short rate is governed by the supplied law. The initial coordinates `s_0`, `v_0`, and `\gamma_0` are fixed and agree pointwise across `\Omega`. The joint law retains dependence across dates and across the three coordinates.
- `\mathbb F` is the sequence of observed-history sigma-algebras. At each `t`, generate `\mathcal F_t` from all three observed coordinates at every grid date `i` from zero through `t`. These sigma-algebras are nested in date order and contained in `\mathcal F`. The initial `\mathcal F_0` contains only the empty event and `\Omega`, consistent with the pointwise fixed initial triple.
- `\phi_t` is the dimensionless date-zero discount factor for each `\omega` and `t`. Add the short rates `\gamma_i` from date zero through the date immediately before `t`, multiply that total by the negative of `\delta`, and take its exponential. This gives a positive factor for finite rates. At date zero the rate range is empty, its total is zero, and `\phi_0` is one. The rate observed on the exercise date itself is outside that date's discounting range.

## Decision variable

The single decision variable is the policy function `\alpha` in `\mathcal A_{\mathbb F}`. Its value on each `\omega` is a complete sequence of categorical actions. The coordinate at date `t` is `a_t(\omega)`. If expressed in binary form, exercise is coded as one and do not exercise as zero. The coordinates and their exercise indicators are evaluations of the policy.

## Objective

For each `\omega` and every `t` from zero through `T`, the period reward `r_t(a,\omega)` is determined by the action at that date. An exercise earns the signed difference obtained by subtracting `s_t` from `K` and discounting that difference by `\phi_t`. Do not exercise earns zero. The exercise indicator `\mathbf{1}` is one when `a_t(\omega)` is exercise and zero when it is do not exercise. Exercise therefore has a negative reward above the strike, a zero reward at the strike, and a positive reward below the strike. For a fixed action sequence, the period reward is `\mathcal F_t`-measurable and its action dependence is confined to the prefix through `t`.

The total reward `r(a,\omega)` adds the period rewards from the initial date through expiration. The realized reward `r(\alpha)(\omega)` uses the policy's sequence on that path. For each feasible policy take the expectation `\mathbb E` of this path total under `\mathbb P`, then take the supremum of those expected values over `\alpha` in `\mathcal A_{\mathbb F}`. The all-decline policy is feasible and has value zero. For finite-valued evaluation, the sum of positive discounted exercise rewards over the dates is a pathwise upper bound on every policy's reward. A finite expectation of this bound gives a finite upper bound on the policy values. Well-definedness and finiteness of the expectations used in evaluation depend on the supplied law.

## Constraints

### Policy domain and action feasibility

For every `\omega` in `\Omega`, `\alpha` must return a sequence in `A` with exactly one action from `A_t` at each `t`. At most one of those actions can be exercise. If the put is still unexercised, exercise is available at every date, including `T`. After an exercise, every remaining action is do not exercise. Choosing do not exercise at every date is allowed. This rule applies pointwise, including on outcomes in events of probability zero.

### Action evaluation

For every `\omega` in `\Omega`, use the coordinates of `\alpha(\omega)` in date order as the realized actions `a_t(\omega)` for all `t` from zero through `T`. The objective thus uses the actions returned by the same policy whose feasibility is required on that path.

### Nonanticipativity

For each `t` from zero through `T`, the prefix of actions from `a_0` through `a_t` must be `\mathcal F_t`-measurable. For every Borel subset `R` of the finite prefix range, the event that the realized prefix belongs to `R` must be in `\mathcal F_t`. The finite range has the discrete sigma-algebra, so this applies to every subset of that range. Paths with the same observed history through `t` must produce the same action prefix through `t`. In particular, the initial action is common to all outcomes. Later actions can respond to new grid observations as they arrive.

## Equivalent Bellman evaluation

Set `V_{T+1}` to zero for every complete feasible action sequence in `A` on every outcome. Work backward from `T` through zero. At each `t`, evaluate `V_t` for each feasible action prefix ending just before that date, using the empty prefix and `A_0()` at zero. For each candidate current action `a_t` in `A_t(a_0,\ldots,a_{t-1})`, add the current reward `r_t` for the extended prefix to the conditional expectation `\mathbb E` of `V_{t+1}` for that same extended prefix, given `\mathcal F_t`. Use `\mathbb P` for this expectation. Take the supremum over the feasible current actions after computing their conditional continuation values. At `T` the continuation is zero. The initial value `V_0` is the primal supremum. These value functions are computed quantities.

Before expiration the continuation can also be evaluated by integrating the next value over the next observed triple given the full grid history through `t`. The joint law determines the regular conditional distribution up to a set of histories of probability zero. Use conditional expectations up to almost-sure equality, with no prescribed pointwise version on null histories. Pointwise policy feasibility and measurability still apply on `\Omega`.

## Optional underlying process inputs

When continuous-time process data are supplied, use the same initial state and time units and supply the six dynamics coefficients, the stock–variance driving-increment correlation, and the dividend specification together. The complete joint discrete path law remains a required input. At continuous time `\tau` between dividends, preserve the following risk-neutral dynamics.

- The drift of `s_\tau` is the short rate `\gamma_\tau` times the stock price. Its coefficient on the stock driving increment `dz^s_\tau` is the stock price times the square root of `v_\tau`, which is the instantaneous stock volatility.
- The drift of `\gamma_\tau` is the negative of its signed deviation from the long-run level `\bar\gamma`, scaled by `\kappa_\gamma`. Its coefficient on `dz^\gamma_\tau` is `\sigma_\gamma` times the square root of the short rate.
- The drift of `v_\tau` is the negative of its signed deviation from the long-run level `\bar v`, scaled by `\kappa_v`. Its coefficient on `dz^v_\tau` is `\sigma_v` times the square root of the variance.

The long-run levels, mean-reversion rates, and diffusion coefficients are finite real process parameters, jointly admissible for the stated dynamics and incorporating any required risk premiums. The continuous rate and variance are nonnegative for the real square roots, including at initialization. The correlation `\rho_{sv}` is between negative one and one inclusive and applies to `dz^s_\tau` and `dz^v_\tau`. The rate driving increment has zero correlation with each of the other two increments. The normalized representation `C_{s,\gamma,v}` places the stock, rate, and variance increments in that order. Each diagonal entry is one, both stock–variance entries contain `\rho_{sv}`, and each off-diagonal rate entry is zero. The joint law governs any further dependence.

At every dividend time `\tau`, obtain the post-payment stock price `s_\tau` by subtracting the actual amount `d_\tau` from the stock price `s_{\tau-}` immediately before payment. A fixed-cash input uses paired payment dates and finite nonnegative amounts admissible for the process, with pre-payment prices taken from the underlying history. The finite-calendar format uses distinct, strictly increasing dates in the modeled interval, including either endpoint if applicable. Both lists are empty in the explicit no-dividend case. For a general dividend specification, supply the payment times, actual pre-payment prices, and realized amounts jointly with the exercise-date paths, directly or through an exact construction that determines the event data. Its exercise-date marginal must agree with the required discrete law, and its payment dates must agree with any supplied common calendar. The jump applies to off-grid payments as well. The holder's information remains the grid history specified by `\mathcal F_t`.

For any `\tau_1` and `\tau_2` in the same interval between dividends, with the second time at or after the first, discount the later stock price `s_{\tau_2}` back to the first time. Use the exponential of the negative time integral of the rate `\gamma_u` between those times. Under the risk-neutral law, the conditional expectation of that discounted price given the continuous observed history `\mathcal H_{\tau_1}` equals the earlier stock price `s_{\tau_1}`. The discrete exercise reward uses `\phi_t`.

## Reconstructing the published lattice

Take k = `subdivisions` squared. At date t, net moves run from −t to t in steps of one. The stock at net move h is `spot` times `up` raised to h, times (1 − `dividend`) once for each dividend date up to and including t. Exercise pays the signed strike minus this price. On continuation, choose the next regime using the current row of `regime_products` divided by 10,000, and the next subcell uniformly among k. Use `root_regime` and `root_weights` at date zero. Later use `step_weights[regime][subcell]`. The three entries correspond to moves −1, 0, +1. Divide each by W to obtain discounted transition weights. Their sum is the one-step discount factor. Do not discount again.

Supply a Boolean root action. For dates 1 through T−1 use decimal date keys and hexadecimal bit strings. In increasing order of net move, regime (0–8), then subcell (0 to k−1), encode 1 for exercise and 0 for continuation. Pack most significant bit first, with zero padding on the right of the final byte. At T choose `expire`, `exercise`, `exercise if stock <= strike`, or an object with `exercise_bits` in the same format. An exercise ends the path. Set `value` to the expected discounted payoff of the submitted policy. The lattice evaluation certifies only this finite instance.
