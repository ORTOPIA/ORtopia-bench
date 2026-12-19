**Online dynamic pricing: recursive variational reformulation**

Each of the ten cases supplies a bounded uniform valuation law and a finite selling horizon. Its lower valuation is nonnegative and at most half its upper valuation. For each remaining inventory level, report the optimal value, initial posted price and initial purchase probability. The reported decimal value is the midpoint of a certified interval of width below one hundred-millionth. The policy is defined in continuous time, including the zero-inventory boundary.

A risk-neutral firm sells a single product from a finite initial inventory over a finite selling horizon. Marginal costs are zero, and each customer can purchase at most one unit. Customers arrive according to a Poisson process with known rate `\lambda`. Customer valuations `X_n`, indexed by `n` in `\mathbb N_+`, are nonnegative, independent and identically distributed with known distribution function `F` and finite mean. The firm knows the valuation distribution but does not observe individual valuations before choosing prices. A customer purchases when the valuation is at least the posted price.

The selected model is the complete recursive variational formulation A115–A116. It optimizes a function over continuous time and uses optimal continuation values from the same online pricing problem at lower inventory levels. Its optimal value is `J^\star`. The concrete numerical input family described below consists of bounded uniform valuation distributions; this input choice does not restrict the general mathematical model to uniform distributions.

All random variables and processes share a probability space: `\Omega` is the outcome space, `\mathcal F` is its sigma-algebra, and `P` is the probability measure. The symbol `E` denotes expectation under this measure.

The sets and indices are:

- `\mathbb N`: the nonnegative integers, indexing inventory levels, including the zero-inventory boundary.
- `\mathbb N_+`: the positive integers. The variational optimization applies at each inventory level in this set.
- `\mathbb R_+`: the nonnegative real time domain on which the decision path is defined. Path values belong to `\mathbb R`, the real numbers.
- `[0,t]`: the closed interval from zero to the selected horizon `t`, over which the objective is integrated.
- `s`: a continuous time index. In the variational objective, the continuation value has remaining horizon `s`. In the stochastic policy definitions, `s` denotes elapsed time, and the remaining horizon is obtained by subtracting `s` from `t`.
- `u`: a dummy continuous time index used in accumulated purchasing intensities and path integrals. Neither `s` nor `u` denotes a time grid.
- `\mathcal G`: the admissible class of real-valued, absolutely continuous paths on `\mathbb R_+` with a measurable density taking values between zero and one, inclusive. The terminal condition is imposed separately.
- `\mathcal W`: the class of admissible purchasing-probability policies used to define inherited online values. Its state dependence, measurability and stockout requirements are described below.
- `\mathcal V`: the corresponding class of admissible pricing policies used to define the same inherited online optimum.

The fixed inputs and derived quantities are:

- `q`: the initial inventory of the selected variational problem, which must be a positive integer. The recursive construction also includes every lower inventory level down to zero.
- `t`: the finite, nonnegative selling horizon. Positive horizons describe ordinary selling instances; zero is an admissible boundary case.
- `\lambda`: the finite, strictly positive customer arrival rate. It remains unchanged throughout all inventory levels and remaining horizons within an instance.
- `F`: the known cumulative distribution function of customer valuations. It has finite mean and a positive density throughout its support.
- `x_L`: the nonnegative lower limit of the valuation support, determined by `F`.
- `x_U`: the upper limit of the valuation support, also determined by `F`. The general model permits this endpoint to be infinite.
- `f`: the valuation density corresponding to `F`, positive throughout its support. It is not an independently chosen distribution.
- `F^{-1}`: the inverse valuation function on the closed probability interval from zero to one. It is specified as the unique support value at which `F` attains the input probability. Endpoint evaluation for infinite upper support has the limitation described below.
- `p_\infty`: a designated null price at which the purchasing probability is zero, meaning that `F` at this price is one. Its existence is assumed.
- `N`: the standard rate-one Poisson counting process used in the inventory time change. Its probability law is fixed; a realized sample path is not instance data. Its unit rate does not replace the separate arrival-rate parameter `\lambda`.
- `E[X]`: the finite mean valuation associated with `F`.
- `J^\star`: the recursively inherited optimal-value family. At a given inventory and remaining horizon, it is the optimal expected revenue of the same online pricing problem with the same `\lambda` and `F`. It is neither a freely supplied coefficient nor an additional decision variable.

For the concrete bounded-uniform input family, `x_L` and `x_U` are finite, `x_L` is nonnegative, and `x_U` is strictly greater than `x_L`. The distribution function `F` is zero below `x_L`, rises linearly from zero to one across the support, and is one above `x_U`. Within the support, its value is the distance above `x_L` divided by the support width. The density `f` is the reciprocal of that width throughout the support, including the chosen endpoint density values, and is zero outside it. To evaluate `F^{-1}`, multiply the input probability by the support width and add `x_L`. Thus its endpoint values are `x_L` and `x_U`. The mean `E[X]` is the midpoint of the support, and the chosen numerical representative of `p_\infty` is `x_U`.

These distribution quantities must all be derived consistently from the same `F`. Neither a unit mean nor any particular inventory value is required. Other distributions satisfying the general assumptions are not thereby mathematically excluded, but the bounded-uniform numerical representation does not supply evaluators for them.

The inherited online problem is defined through the following policy and revenue relationships. These definitions give meaning to `J^\star`; they do not introduce additional independent controls into the selected variational optimization.

For a purchasing-probability policy in `\mathcal W`, the value `\pi_s` at each elapsed time `s` from zero through `t` is obtained by evaluating the policy `\pi` at the fixed arrival rate `\lambda`, current inventory `Q_s`, and remaining horizon obtained by subtracting `s` from `t`. For every inventory level in `\mathbb N`, the policy is measurable in its remaining-horizon argument. Its values lie between zero and one, inclusive, and its value at zero inventory is zero for every remaining horizon.

A pricing policy `p` in `\mathcal V` has the same dependence on `\lambda`, `Q_s`, and remaining horizon. For each inventory level in `\mathbb N`, it is measurable in remaining horizon. It takes nonnegative real prices or the designated null price `p_\infty`, and it uses `p_\infty` whenever inventory is zero. The posted price at elapsed time `s` is denoted by `p_s`. Purchasing probability at a price is one minus the value of `F` at that price. Conversely, the corresponding price for a purchasing probability is obtained by applying `F^{-1}` to one minus that probability.

The initial inventory `Q_0` is `q`. For each elapsed time `s` in `[0,t]`, accumulate the state-dependent purchasing probability from zero to `s`, using `u` as the integration index and evaluating the policy at inventory `Q_u` and the horizon remaining at `u`. Multiply this accumulated quantity by `\lambda`, evaluate the counting process `N` at that resulting time, and subtract the count from `Q_0` to obtain `Q_s`. In the pricing representation, use one minus `F` evaluated at the state-dependent price in the same accumulation. These are the inventory definitions A108 and 2. The process `Q_s` is induced by a policy and is not another independent variational decision.

For any fixed policy in `\mathcal W`, `J_\pi` is the conditional expected revenue given initial inventory `q`. At every elapsed time from zero to `t`, multiply `\lambda`, the state-dependent purchasing probability, and the price obtained from `F^{-1}` at the complementary probability; integrate this revenue rate over the horizon and take its conditional expectation. For a fixed policy in `\mathcal V`, `J_p` is defined by integrating `\lambda` times the state-dependent price times its purchasing probability and taking the same conditional expectation. The value `J^\star` is the supremum of `J_\pi` over `\mathcal W`, equivalently the supremum of `J_p` over `\mathcal V`.

At zero inventory, `J^\star` is zero for every nonnegative remaining horizon. At zero remaining horizon, it is zero for every positive inventory. Starting from these boundary values, define the optimum at each successive positive inventory using the complete variational problem below for every remaining horizon up to `t`. Each such problem inherits the preceding inventory level's value function, with the same `F` and `\lambda`. The full construction through inventory `q` contains `q` positive-inventory value-function levels and the zero-inventory boundary function, with a continuous horizon argument at every level. The top-level integrand uses the function for one fewer unit than `q`; when `q` is one, that continuation value is identically zero. Suppression of the arrival-rate argument in a continuation value does not change its fixed value. Fixed-policy values `J_\pi` cannot replace the optimal continuation values `J^\star`.

The sole independent decision is `\Pi`, a real-valued function on all of `\mathbb R_+` for the fixed instance. Its value at time `s` is `\Pi_s`. The function `\pi`, with values `\pi_s`, is its measurable density and is determined by the derivative relationship below; it is not an additional independent control. The left endpoint `\Pi_0` is free subject to feasibility, while the right endpoint at the selected horizon is fixed.

The objective is to maximize revenue in the sense of taking a supremum over admissible paths satisfying the terminal condition. For each `s` in `[0,t]`, construct the integrand `L_q^\star` as follows. Evaluate `F^{-1}` at one minus `\pi_s`, and add the continuation value `J^\star` for one fewer unit than `q` and remaining horizon `s`. Multiply this sum by `\pi_s`, by `\lambda`, and by the exponential of the product of `\lambda` and `\Pi_s`. Integrate the resulting quantity over `s` from zero to `t`, and take its supremum over feasible `\Pi`. The resulting optimal value is `J^\star` for arrival rate `\lambda`, initial inventory `q`, and horizon `t`.

The integrand combines the price received at a sale with the optimal revenue available afterward. Its exponential weight depends on the chosen path. It is not an externally specified probability or discount parameter.

The four feasibility requirements are the following.

**Terminal path equality**

For the selected horizon `t`, the terminal value `\Pi_t` must be zero. This is one fixed right-endpoint condition. It prescribes no independent value for `\Pi_0` and imposes no normalization requiring the density to integrate to one. When `t` is zero, it fixes `\Pi_0` at zero.

**Absolute continuity**

The decision function `\Pi` must be absolutely continuous on the entire domain `\mathbb R_+`. This preserves the functional domain defining `\mathcal G` and rules out jumps or singular path changes that cannot be represented by integrating its density. No finite basis, time grid or parametric family replaces this requirement.

**Density definition**

For almost every `s` in `\mathbb R_+`, the derivative of `\Pi` with respect to time must equal `\pi_s`. The density `\pi` must be measurable. This relationship links the purchasing-probability density to the decision path rather than creating a separate control. Its values on sets of measure zero may be represented within the allowed probability range without changing the path integrals.

**Purchasing-probability range**

For every `s` in `\mathbb R_+`, the chosen measurable representative of `\pi_s` must lie between zero and one, inclusive. This gives the density its purchasing-probability interpretation and bounds the rate at which `\Pi` can increase. Zero and one are both admissible.

Several properties follow from these four requirements. For `s` from zero through `t`, `\Pi_s` is the negative of the integral of its density from `s` to `t`. Consequently, it lies between the negative remaining duration and zero. In particular, `\Pi_0` lies between the negative horizon length and zero. Beyond `t`, the path is the integral of its density from `t` to `s` and lies between zero and the elapsed duration since `t`. These bounds are consequences of feasibility, not additional prescribed endpoints or constraints.

The exponential weight in the objective can therefore also be described as the exponential of negative `\lambda` times the accumulated density from `s` to `t`. It lies between the exponential of negative `\lambda` times the remaining duration and one. Under time reversal, this is the first-sale survival weight. Specifically, `\tau` denotes the first time inventory falls below `Q_0`; it need not occur before the selling horizon. For an elapsed time `s` before `t`, conditional on initial inventory `q`, survival without a sale is the exponential of negative `\lambda` times the accumulated purchasing probability from zero to `s`, evaluated at the unchanged inventory `q` and the horizon remaining at each integration time. This interpretation introduces no requirement that a sale occur before `t`.

For optimal families, `\pi^\star` is the derivative of `\Pi^\star` at positive inventory for almost every time within the selected horizon, and it is zero at zero inventory. The correspondence between optimal variational paths and optimal online purchasing-probability policies holds in both directions. The corresponding optimal prices `p^\star` are obtained by applying `F^{-1}` to complementary optimal purchasing probabilities. No additional uniqueness assumption is imposed.

When `t` is zero, the objective is zero. For bounded-uniform valuations, the identically zero path is feasible and has objective zero using ordinary finite arithmetic. Expected revenue is bounded above both by initial inventory times `x_U` and by `\lambda` times `t` times `E[X]`. These are analytical consequences, not numerical test results.

For a general distribution with infinite `x_U`, the admitted zero purchasing probability makes the objective's multiplication of that probability by its endpoint quantile unresolved unless an endpoint convention is specified. No such convention is imposed here. The bounded-uniform family avoids this ambiguity because its endpoint quantiles are finite.

The formulation retains the unrestricted functional decision domain and exact recursively inherited values. It requires no Gumbel-domain, von Mises, unimodality or additional uniqueness assumptions. No finite exact Gurobi representation or executed numerical solution is established. Discretizing time, restricting paths to a finite parameterization, or replacing continuation values by approximations would require a separately stated approximation.

The checker verifies a continuous-time uniform-law feedback identified by its differential equations and rational enclosures at each initial inventory. It certifies this feedback representation; alternative path descriptions require their own attainment proof.
