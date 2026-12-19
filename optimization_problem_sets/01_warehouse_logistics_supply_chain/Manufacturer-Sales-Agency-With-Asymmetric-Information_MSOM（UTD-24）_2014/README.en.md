# The Impact of the Manufacturer-Hired Sales Agent on a Supply Chain with Information Asymmetry

**English** · [简体中文](README.md#chinese)

**P0474** · Warehousing, Logistics and Supply Chains

Sales-Agent Contract Menu Design Problem with a Fixed Wholesale Price

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The agent and retailer share a market signal that the manufacturer cannot observe. After the agent selects a contract and promotes the product, the retailer orders at the fixed wholesale price. The agent’s commission depends on that order.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/3](assets/mathematical_model/page-01.svg)

![Mathematical model 2/3](assets/mathematical_model/page-02.svg)

![Mathematical model 3/3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

## Scenario and model scope

A manufacturer supplies one product to a retailer during a single selling period and hires a sales agent to promote consumer demand. The agent works near the retailer and can improve demand through selling or marketing effort. The retailer chooses its order quantity, while the manufacturer designs a menu of compensation contracts. The wholesale price is fixed.

The retailer and agent observe the same private market signal before the manufacturer offers the menu. The manufacturer cannot observe this signal. The agent selects a contract or rejects participation, then exerts effort. The retailer observes that effort and orders. The manufacturer pays the agent and delivers the order before consumer demand is realized. Effort is observable to the retailer but cannot be contracted upon by the manufacturer. Compensation depends on the retailer’s order, rather than realized consumer demand. Unsold products have zero salvage value, and the agent’s reservation payoff is zero.

The selected model is the complete integral maximization over the commission schedule and an envelope integration constant. Salaries are recovered from these decisions. Endogenous wholesale pricing and alternative information or timing arrangements are outside this model.

## Sets and indices

The set `\mathbb{R}` is the full real-valued signal domain. The type indices `\psi` and `\psi'` range over every finite real number. The symbol `y` is an integration variable; in the envelope construction it runs from minus infinity to the current type `\psi`. The notation `\alpha_y` denotes the same commission schedule evaluated at `y`.

The domain is a continuum. It is not replaced by a finite grid, sampled scenarios, or a truncated interval. All integrals use ordinary integration with respect to their real-valued argument. Probability weighting appears only where a density or probability function is explicitly specified.

## Parameters and derived functions

There are seven freely varying numerical inputs. Each must be finite.

- `p` is the retail price, `c` is the unit production cost, and `\overline w` is the fixed wholesale price. The retail price must exceed the wholesale price, which must exceed the strictly positive production cost. The general wholesale-price notation `w` denotes this same fixed price in the selected model.
- `\theta` is the prior mean market condition. It may have either sign.
- `\sigma^2` is the prior market variance, and `\widetilde\sigma^2` is the conditional signal variance. Both are strictly positive and represent variances rather than standard deviations.
- `k` is the agent’s efficiency parameter. It is strictly positive.

The remaining parameters and functions are fixed or derived, rather than independently chosen:

- `h` is the reciprocal of `\sigma^2`, and `\widetilde h` is the reciprocal of `\widetilde\sigma^2`. They are the prior and signal precisions.
- `\Phi` is the standard normal cumulative distribution function, and `\phi` is the standard normal probability density function. No alternative distribution or sampled probability table replaces these functions.
- `q_0` is the retailer-response quantile offset. To construct it, divide the difference between `p` and `\overline w` by `p`, take the standard normal quantile at that probability, and divide the result by the square root of the sum of `h` and `\widetilde h`. The price restrictions make this a unique finite real value. It need not be nonnegative.
- `0` denotes the fixed normalized reservation payoff. It is not a freely varying outside option.
- `s` is the marginal signal standard deviation, obtained by taking the square root of the sum of `\sigma^2` and `\widetilde\sigma^2`.
- `\lambda` is the posterior signal weight. Divide `\widetilde h` by the sum of `h` and `\widetilde h` to obtain it. Its value lies strictly between zero and one.
- `a` is the wholesale margin, obtained by subtracting `c` from `\overline w`.
- `A` is a precision-dependent coefficient used in the reported solution. Take the square root of the ratio whose numerator is `\widetilde h` and whose denominator is `h` multiplied by the sum of `h` and `\widetilde h`. Equivalently, multiply `\lambda` by `s`.
- `m(\psi)` is the posterior mean function. For each type, multiply `h` by `\theta` and multiply `\widetilde h` by `\psi`; add these contributions and divide by the sum of the two precisions.
- `f(\psi)` is the marginal signal density. Subtract `\theta` from `\psi`, divide by `s`, evaluate `\phi` at that standardized argument, and divide the density value by `s`. Equivalently, the multiplier on the standard normal density is the square root of the ratio of the product of the two precisions to their sum.
- `S(\psi)` is the marginal signal survival probability. Evaluate `\Phi` at the same standardized argument and subtract the result from one. For every finite type, this survival probability is strictly between zero and one, and `f(\psi)` is strictly positive.

The derived names `s`, `\lambda`, `a`, `A`, `m(\psi)`, `f(\psi)`, and `S(\psi)` describe the specification’s exact coefficients and functions; they introduce no additional free inputs. Zero variances, infinite precisions, and numerical underflow treated as a mathematical zero have no permitted convention.

## Demand, information, compensation, and responses

The market condition `\Theta` is normally distributed with mean `\theta` and variance `\sigma^2`. Conditional on a market realization `\widehat\theta`, the common downstream signal `\Psi` is normally distributed with mean `\widehat\theta` and variance `\widetilde\sigma^2`. Consequently, the marginal signal has mean `\theta` and variance given by the sum of those two variances. Given signal realization `\psi`, the posterior market condition is normal with mean `m(\psi)` and variance equal to the reciprocal of the sum of `h` and `\widetilde h`. The parameters and information structure are common knowledge; the signal realization is private.

Consumer demand `D` is the market condition `\Theta` increased by agent effort `e`. The effort cost `C(e)` is the square of effort divided by twice `k`. For a generic contract, `\alpha` is its commission and `\beta` its fixed salary. Payment `P(q)` consists of commission times retailer order quantity `q`, plus salary. The type-designated payment `P_\psi(q)` uses `\alpha_\psi` and `\beta_\psi` in the same way.

For realized demand `x`, retailer profit `\Pi_R` is retail price times the smaller of demand and order quantity, less wholesale expenditure. Manufacturer profit `\Pi_M` is wholesale margin times order quantity, less the agent’s payment. Supply-chain profit is the sum of these two profits. These definitions retain the untruncated demand and order quantities.

The retailer response `q^*(\psi,e)` adds `q_0`, effort `e`, and posterior mean `m(\psi)`. The conditional agent payoff `\pi_s`, conditioned on observing type `\psi` through `\Psi`, is commission times this retailer response, plus salary, less effort cost. The induced effort response `e^*(\alpha)` multiplies `k` by the commission. Thus the recovered effort `e_\psi` multiplies `k` by `\alpha_\psi`, and the recovered order `q_\psi` adds that effort to `q_0` and the posterior mean.

These responses are substituted into the selected manufacturer problem. No separate effort optimization or additional off-response effort domain is specified. Orders, demand, salaries, and payments are not clipped at zero.

## Decision variables and integral domain

The independent function-valued decision is `\alpha_\psi`, a finite real commission for every type in `\mathbb{R}`. The independent scalar decision is `L`, a finite real integration constant shared by all types. There is no separately imposed sign bound on `L` in the displayed optimization.

For the finite-payoff interpretation of the integral expressions, the commission schedule is measurable and nonnegative, and its integral from minus infinity to every finite upper endpoint must be finite. This ensures finite envelope payoffs and recovered salaries. It is a clarification of the integral domain, not a restriction to a computational family.

No continuity, differentiability, monotonicity, commission cap, finite basis, or global integrability requirement is imposed on candidate schedules. In particular, the integral of commissions over the entire real line need not be finite. The salary `\beta_\psi`, effort `e_\psi`, and order `q_\psi` are recovered outputs rather than independent decisions. Salaries have no sign restriction.

## Objective

Maximize the manufacturer’s expected profit. The type-independent contribution is the wholesale margin between `\overline w` and `c`, multiplied by the sum of `q_0` and `\theta`. Subtract `L` from that contribution.

Add an integral over every type `\psi` in `\mathbb{R}`. At each type, first multiply `k`, the wholesale margin, and `\alpha_\psi`. Deduct one half of `k` times the square of `\alpha_\psi`. Weight this entire difference by the marginal signal density `f(\psi)`. This contribution captures the effort-induced margin benefit and the quadratic commission-related deduction.

Within the same integral, deduct `\lambda` times `S(\psi)` times `\alpha_\psi`. This is the information-rent deduction. It contains the signal survival probability and has no additional density multiplier. The integral uses ordinary integration over the whole real line.

The positive part of the integrand is integrable: it is bounded by one half of `k` times the squared wholesale margin times `f(\psi)`. Accordingly, the integral is interpreted as either finite or negative infinity, without an undefined subtraction of infinite quantities. This interpretation does not impose an extra finite-objective constraint on candidates.

## Constraint families

### Nonnegative commission

For every `\psi` in `\mathbb{R}`, the commission `\alpha_\psi` must be at least zero. This is the explicit commission-domain restriction. It imposes neither an upper bound nor a relationship between commissions at different types.

### Participation

For every `\psi` in `\mathbb{R}`, the designated agent payoff `\pi_s`, evaluated at the effort induced by `\alpha_\psi` and with salary `\beta_\psi`, must be at least the normalized reservation payoff of zero. Evaluate this requirement using the integrated-envelope expression: start with `L` and add `\lambda` times the integral of `\alpha_y` from minus infinity to `\psi`. The resulting value must be nonnegative at every type, ensuring that participation is individually acceptable.

The displayed participation notation uses `\Theta_r` as its conditioning symbol at realization `\psi`. That symbol is undefined. The explicit envelope expression supplies the participation operator without assigning a probability law to `\Theta_r` or identifying it with `\Psi`.

### Printed integrated envelope definition

For every `\psi` in `\mathbb{R}`, define the designated payoff `\pi_s`, with the printed conditioning symbol `\Theta_r`, to be `L` plus `\lambda` times the integral of `\alpha_y` from minus infinity through `\psi`. The effort argument is obtained by multiplying `k` by `\alpha_\psi`, and the contract uses commission `\alpha_\psi` and salary `\beta_\psi`.

The integral uses ordinary length measure, without weighting by `f(\psi)` or any signal probability. This definition supplies the payoff used in Participation and determines how accumulated commissions affect information rent. It does not introduce another independent decision family.

### Salary recovery definition

For every `\psi` in `\mathbb{R}`, recover `\beta_\psi` from the decisions and the integrated-envelope payoff. Form the sum of `q_0`, posterior mean `m(\psi)`, and one half of `k` times `\alpha_\psi`. Multiply this sum by `\alpha_\psi` and subtract the result from the envelope payoff to obtain the salary.

Equivalently, the salary together with that commission contribution must reproduce the envelope payoff exactly. This is the substitution of the conditional agent payoff at its induced effort into the envelope definition. It does not create a salary sign restriction, an independent salary decision, or an identification of `\Theta_r` with `\Psi`.

## Construction qualifications and reported characterization

Within the stated integral domain, cumulative commissions tend to zero as the upper endpoint tends to minus infinity. Participation therefore implies that `L` is nonnegative; conversely, nonnegative `L` suffices for participation with a nonnegative schedule. Because the objective subtracts `L`, its reported optimizing value is zero. Zero is an optimizing conclusion, not an additional equality imposed on all feasible decisions.

The printed construction also claims strictly larger commissions for strictly larger types. That claim is not a constraint of the selected maximization and conflicts with the reported region of zero commissions. In the construction labeled A.1, both payoff terms use the contract and induced effort designated by `\psi`, while their conditioning types are `\psi` and `\psi'`. For every pair of types, its stated lower bound multiplies `\lambda`, the signed difference obtained by subtracting `\psi'` from `\psi`, and `\alpha_{\psi'}`. The subsequent ordered-type comparison instead compares each type’s own designated contract; for a larger `\psi`, its payoff difference is bounded using the same type difference and the commissions at the lower and upper types. These construction statements are not added as constraints or silently replaced by different incentive-compatibility conditions.

The derivative envelope statement labeled A.2 conditions on `\Psi` and describes the payoff derivative with respect to `\psi` as `\lambda` times `\alpha_\psi`. It is construction evidence, rather than a differentiability requirement for every candidate. The integrated definition labeled A.3 retains the different, undefined conditioning symbol `\Theta_r`.

For the reported solution, `H` denotes the standard normal hazard rate: at any real argument, divide the value of `\phi` by one minus the value of `\Phi` at that argument. To obtain the reported commission `\alpha_\psi^*`, standardize `\psi` using `\theta` and `s`, evaluate `H`, divide `A` by `k` times that hazard value, and subtract the result from the wholesale margin. Take the larger of this result and zero.

The standardized threshold `\underline\psi` is the unique real argument at which `k` times the wholesale margin times `H` reaches `A`. The actual signal threshold is obtained by multiplying `\underline\psi` by `s` and adding `\theta`. Treating the standardized threshold directly as an unstandardized signal mixes these scales. The reported representative is continuous and nondecreasing, has zero commission at and below the actual signal threshold, and has positive commission strictly below the wholesale margin above it. These are properties of that representative, not additional restrictions on competing schedules. Integral optimality determines commissions only up to changes on sets of zero ordinary measure, so those pointwise properties are not asserted for every optimizer. No equivalence of the entire envelope feasible set with the original incentive-compatible feasible set is asserted.

The decision structure remains one scalar plus a continuum-indexed commission function. Varying the seven free inputs does not change that structure. An exact finite native Gurobi encoding and an implemented analytic adapter are not established, and no numerical solve, test, or certified objective evaluation is reported.

Each published input specifies one continuous, fixed-wholesale-price menu on the entire real signal line. Submit a profit-maximizing commission rule, its shared payoff constant and the salary and information rent they imply. Report the expected manufacturer profit with a numerical enclosure. The ten files vary prices, costs, variances and efficiency while keeping the number of products, periods and contracts fixed.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `schema`, `status`, `input_sha256`, `instance_id`, `model_scope`, `objective_expression`, `objective_enclosure`, `commission_schedule`, `L`, `salary`, `rent`, `standardized_cutoff`, `physical_cutoff`, `q0`, `policy_evaluations`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

Continuous real-signal, fixed-wholesale-price menu on the full line. Checks the canonical maximizing commission schedule, zero common payoff constant, rent and salary recovery, threshold, three policy evaluations, and independent 52-digit integration of the source profit inside the reported Arb enclosure of width at most 1e-9. This benchmark supports the canonical expression representation and its ten fixed-dimension parameter sets.

Runtime requirements include python-flint==0.9.0, mpmath==1.3.0, scipy==1.16.3

Install this problem’s dependencies with `python -m pip install -r solver_code/source/requirements.txt`.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Neda Ebrahim Khanjari, Seyed Iravani, Hyoduk Shin (2014). The Impact of the Manufacturer-Hired Sales Agent on a Supply Chain with Information Asymmetry. *Manufacturing & Service Operations Management*. [DOI](https://doi.org/10.1287/msom.2013.0452) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## Large instances · feasible menus and global error

The original single contract has a commission and a salary for each real report. Each large case asks for an implementable monotone step menu on N positive-commission type bands plus the inactive tail. If a=w−c and u(ψ) is the original unconstrained marginal commission clipped at zero, band i consists of types with u(ψ)/a in [i/N,(i+1)/N). Every type in a band receives the same chosen rate. At u=0 the commission is zero. For every actual type, effort is k times its commission, rent is the integral of the published commission from the lower tail, multiplied by λ, and the original envelope gives its salary. Monotonicity, this common rent and L=0 enforce all-type reporting incentives and participation. The original analytic solver also certifies the unrestricted optimum. A sparse LP chooses all N posted rates to minimize their maximum deviation from u. Its exact midpoint solution has error a/(2N). Completing the square in the original objective bounds the whole menu's profit loss by k a²/(8N²). Objective intervals and native LP dimensions are supplied separately. These rates define actual contract alternatives over the entire real line.


## Empirical instance

[Data provenance, calibrated inputs, solution and independent verification](empirical_data/empirical_01/README.md)
