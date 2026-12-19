# Dynamic Pricing with Uncertain Capacities

**English** · [简体中文](README.md#chinese)

**P0496** · Finance and Business

Time-Dated Product Pricing by Two Firms over Two Selling Periods

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Each firm knows its own capacity. Both quote first-period prices simultaneously, then use the publicly observed prices and sale outcome to set second-period prices.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/5](assets/mathematical_model/page-01.svg)

![Mathematical model 2/5](assets/mathematical_model/page-02.svg)

![Mathematical model 3/5](assets/mathematical_model/page-03.svg)

![Mathematical model 4/5](assets/mathematical_model/page-04.svg)

![Mathematical model 5/5](assets/mathematical_model/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

## Scenario and formulation scope

Two firms sell a time-dated product, such as an airline ticket or hotel accommodation, over two selling periods. Each firm privately knows its initial capacity. A constrained firm can sell one unit in total; an unconstrained firm has enough capacity to serve demand in both periods. Prices can reveal information about capacity and thereby affect subsequent competition.

The core formulation is the complete baseline Perfect Bayesian Equilibrium, consisting of pricing strategies, beliefs, and sequential best-response requirements. The required metadata field `characterization` selects `baseline`, `symmetric_pooling`, or `semi_separating`. It has no mathematical symbol and is neither an economic parameter nor a decision variable. General equilibrium requirements always apply. The pooling and semi-separating sections below are conditional alternatives and must never be imposed together.

Before the first selling period, nature independently draws the firms’ capacity types, and each firm learns only its own type. Firms choose first-period prices simultaneously. One myopic consumer with unit demand arrives in each period. The consumer buys from the lowest-priced available firm when that price is no greater than one. Otherwise, the consumer leaves permanently. At an equal purchasable price, one firm receives the entire unit of demand, with each firm winning with probability one half. Demand is never divided into fractional sales.

After the first purchase opportunity, both first-period prices and the sale outcome are publicly observed. Firms update beliefs, and only firms retaining capacity choose second-period prices. The same purchasing and tie rules apply again. Production cost is zero, so profit equals sales revenue. There is no discount factor.

## Sets and indices

- `i` and `j` identify the two firms, numbered one and two. Whenever both indices appear, `j` denotes the rival of `i`.
- `t` identifies selling period one or two. Period zero denotes the initial capacity draw, rather than an additional selling period.
- `c` denotes the constrained capacity type, and `u` denotes the unconstrained type. The two firms therefore have four joint type profiles.
- `S` denotes the firm that sold in the first period, and `N` denotes the firm that did not. These roles are determined by the observed sale. They are not assigned when neither firm sold.

## Parameters and derived quantities

The required numerical economic input `\alpha` is the common prior probability of constrained capacity. It may range from zero through one in the general baseline. The probability of unconstrained capacity is one minus `\alpha`. Independence gives the square of `\alpha` as the probability that both firms are constrained, the product of `\alpha` and its complement for each mixed-type profile, and the square of that complement when both firms are unconstrained.

The source-fixed inputs have no separate mathematical symbols: constrained capacity permits exactly one total unit sale; unconstrained capacity is sufficient for both periods without specifying exactly two physical units; production cost is zero; demand is one unit in each period; willingness to pay is one; and each firm’s tie-winning probability is one half.

For `semi_separating`, `\bar p` is a required equilibrium-family index strictly greater than `\alpha` and no greater than one. It identifies an upper equilibrium support endpoint. Firms do not optimize this index, and it does not bound all admissible price actions.

The following quantities are derived rather than independently supplied or randomized:

- `\theta` is the local value of the endogenous posterior at a particular continuation history with an actual first-period sale. It is evaluated from the selling firm’s observed price and the equilibrium assessment. It is not another prior or a belief fixed across all histories.
- `p_1^{*}` is the symmetric pooling price, determined by `\alpha`.
- `Q(p)` is the semi-separating interior first-period sale probability, determined by the rival’s strategy distribution and the posterior characterization. `Q'` denotes its derivative on the differentiable interior; it is nonpositive. No derivative at the upper atom is imposed.
- `Q(\bar p)`, only in the appendix endpoint calculations below, denotes the full unconditional rival-price atom at the upper endpoint. It is a probability mass between zero and one, distinct from the actual sale probability there.
- `\pi_2^{N}(p_2)` is the nonseller’s expected second-period payoff. `\Pi^{c}(p)` and `\Pi^{u}(p)` are total expected payoffs conditional on capacity type and a first-period price. These functions and equilibrium profits are endogenous derived quantities.

The generic first-period price is `p`, the rival’s first-period price is `\tilde p`, and `p_1` denotes a first-period deviation price in the pooling discussion. The generic continuation price is `p_2`.

`W_{-1}` denotes the negative real branch of the Lambert function, and `e` denotes Euler’s number. For an argument from negative one divided by `e`, inclusive, to zero, exclusive, this branch returns a value no greater than negative one whose product with its own exponential equals the argument. No finite evaluation convention at zero is supplied.

## Decision variables and objective

For each firm `i`, `p_{i1}^{c}` and `p_{i1}^{u}` are possibly mixed first-period pricing strategies conditional on the privately known type. A pure price is a degenerate probability distribution. These are four strategy objects, not necessarily four scalar decisions. `p_{i1}` is the realized price drawn from the applicable strategy and is not an additional independent choice.

For each firm and every relevant first-period history, `p_{i2}(p_{i1},p_{j1})` is its possibly mixed continuation strategy when it retains capacity; `p_{i2}` denotes the realized continuation price. Although the displayed strategy name contains the two prices, the observed sale outcome also determines participation and the roles `S` and `N`.

`\theta(p_{j1})`, also written `\theta(p)` for a generic observed price, is the endogenous posterior probability that the rival is constrained. `\theta'` is its history-specific evaluation after a pooling undercut. All these belief values are probabilities. `F^{S}(p_2)` and `F^{N}(p_2)` are endogenous continuation-price cumulative distribution functions representing the corresponding continuation strategies. The seller’s distribution is conditional on retaining capacity.

No complete global admissible price-action domain, lower bound, upper bound, or sign restriction is specified. Equilibrium support intervals and willingness to pay do not supply such bounds. First-period deviations above one remain relevant.

The objective applies separately to each firm `i` and each capacity type. Through `p_{i1}^{c}` or `p_{i1}^{u}`, that type maximizes its own expected first-period profit plus expected second-period profit, holding the rival strategies `p_{j1}^{c}` and `p_{j1}^{u}` and equilibrium continuation reactions fixed. Expectations incorporate independent capacity uncertainty, mixed pricing, the tie lottery, capacity depletion, and continuation play. This is a decentralized equilibrium objective; profits are summed across periods for one firm, not across firms.

## General equilibrium and continuation requirements

### `bayesian_belief_consistency`

For each firm `i`, its rival `j`, and every relevant first-period observation, the nonselling firm updates `\theta(p_{j1})` at the beginning of period two using Bayes’ Rule whenever possible. At a positive-probability observed price atom, multiply the constrained-type atom by `\alpha`, then divide by the unconditional atom formed by weighting the constrained and unconstrained atoms by their respective prior probabilities. For continuous or mixed distributions, use the corresponding conditional probability law. A zero-probability observation does not justify dividing zero by zero or inventing a denominator convention.

### `continuation_sequential_optimality`

For every first-period price pair consisting of `p_{11}` and `p_{21}`, and every relevant observed sale outcome, each firm `i` retaining capacity chooses `p_{i2}` to maximize expected second-period profit given the rival’s `p_{j2}` and the updated belief `\theta(p_{j1})`. Mixed continuation strategies must also be best responses. This requirement includes off-path histories and histories in which neither firm sold. Deviations range over the admissible price actions, whose complete domain remains unspecified.

### `first_period_type_conditional_optimality`

For each firm `i` and each type separately, the applicable strategy `p_{i1}^{c}` or `p_{i1}^{u}` maximizes total expected profit over both periods, given `p_{j1}^{c}`, `p_{j1}^{u}`, and equilibrium reactions `p_{i2}(p_{i1},p_{j1})`. Every admissible deviation is compared using its induced continuation assessment. A characterization’s equilibrium support does not restrict the deviation set.

### `continuation_original_type_independence`

At every continuation history where firm `i` retains capacity, `p_{i2}(p_{i1},p_{j1})` does not depend on whether its original type was `c` or `u`. Remaining availability is the relevant own-capacity information for the final selling period.

### `mixed_strategy_probability_domains`

Every mixed pricing strategy is a probability law with total mass one. `F^{S}` and `F^{N}` take values from zero through one, are nondecreasing and right-continuous, and have the usual lower and upper tail limits of zero and one. Every applicable value of `\theta(p)` and `\theta'` also lies from zero through one. These requirements do not introduce a price grid or a restricted parametric strategy family.

### `interior_seller_continuation_cdf`

Following a first-period sale, suppose the local posterior `\theta` is strictly between zero and one. For `p_2` from `\theta`, inclusive, to one, exclusive, `F^{S}(p_2)` is one minus a fraction whose numerator is `\theta` multiplied by the difference between one and `p_2`, and whose denominator is the difference between one and `\theta` multiplied by `p_2`. This characterizes the selling firm’s mixed continuation price conditional on still having capacity.

### `interior_nonseller_continuation_cdf`

At the same sale histories and interior posteriors, for `p_2` from `\theta`, inclusive, to one, exclusive, `F^{N}(p_2)` is one minus the quotient of `\theta` divided by `p_2`. The nonselling firm is commonly known to retain capacity.

### `continuation_cdf_support_completion`

For every applicable history with `\theta` strictly between zero and one, both `F^{S}(p_2)` and `F^{N}(p_2)` are zero at prices below `\theta` and one at prices at least one. This completes the characterized distributions from their support and probability-law meaning; it does not establish a global price-action restriction.

### `continuation_endpoint_atoms`

For each applicable interior posterior, the left limit and the value of `F^{S}` at one are both one, so the available seller has no atom there. The left limit of `F^{N}` at one is one minus `\theta`, while its value at one is one. Thus the nonseller has an atom of size `\theta` at one.

### `nonseller_continuation_profit_definition`

For an interior posterior and any admissible `p_2` no greater than one in the characterized continuation, `\pi_2^{N}(p_2)` is the sum of two terms. The monopoly term multiplies `\theta` by `p_2`. The competition term multiplies the complement of `\theta`, the complement of `F^{S}(p_2)`, and `p_2`. These terms account for the rival being sold out or retaining capacity, respectively.

### `nonseller_continuation_indifference`

For every applicable interior posterior, `\pi_2^{N}(p_2)` equals `\theta` at every `p_2` from `\theta` through one, including one. The nonseller therefore receives the same expected continuation profit throughout its equilibrium support.

### `available_seller_continuation_indifference`

For every applicable interior posterior and `p_2` from `\theta`, inclusive, to one, exclusive, multiply the complement of `F^{N}(p_2)` by `p_2`; the result must equal `\theta`. This is the available seller’s constant expected continuation profit on its continuous support. The strict-tail expression is not extended to a tie at the nonseller’s atom at one.

### `fully_revealing_continuation_cases`

Following an actual first-period sale, a local `\theta` of zero means that the seller is known to retain capacity, producing competition at price zero. A local `\theta` of one means that the seller is known to be sold out, producing monopoly at price one. These are separate continuation cases; the interior CDF expressions are not evaluated at either posterior endpoint. At posterior one, the monopoly quote of one describes the nonseller acting on its belief. A seller that actually remains active would need its own best-response check. Every sale posterior in the ten supplied pooling assessments is strictly interior. Following no first-period sale, both firms quote zero in the chosen continuation.

## Conditional symmetric pooling characterization

All requirements in this section apply only when `characterization` selects `symmetric_pooling`. The displayed mixed-continuation construction requires `\alpha` strictly between zero and one, while the general equilibrium requirements remain applicable.

### `pooling_first_period_prices`

For both firms `i`, each of `p_{i1}^{c}` and `p_{i1}^{u}` is a degenerate distribution at `p_1^{*}`, and `p_1^{*}` equals `\alpha`. Both types therefore choose the same first-period price.

### `pooling_on_path_posterior`

`\theta(\alpha)` equals `\alpha`, because observing the pooling price conveys no type information. This remains the belief about a non-deviating rival charging its on-path price after the other firm deviates upward.

### `pooling_seller_continuation`

The continuation distributions below use the prior as their lower endpoint following a sale when both first-period quotes equal the pooling price. For a sale after a different quote, use the local posterior at that observed sale in both continuation distributions. For `p_2` from `\alpha`, inclusive, to one, exclusive, `F^{S}(p_2)` is one minus a fraction whose numerator is `\alpha` multiplied by the difference between one and `p_2`, and whose denominator is the difference between one and `\alpha` multiplied by `p_2`. The common support-completion and endpoint requirements also apply.

### `pooling_nonseller_continuation`

The continuation distributions below use the prior as their lower endpoint following a sale when both first-period quotes equal the pooling price. For a sale after a different quote, use the local posterior at that observed sale in both continuation distributions. For `p_2` from `\alpha`, inclusive, to one, exclusive, `F^{N}(p_2)` is one minus `\alpha` divided by `p_2`. At one, this CDF has an upward jump of size `\alpha`. Its remaining values follow the common support-completion requirements.

### `pooling_type_conditional_profits`

For each firm, total expected profit conditional on being constrained equals `\alpha`. Conditional on being unconstrained, it equals three halves of `\alpha`. These are derived equilibrium payoffs rather than additional input parameters.

### `pooling_ex_ante_profit`

For each firm before observing its own type, weight the constrained payoff by `\alpha` and the unconstrained payoff by the complement of `\alpha`, then add the results. Equivalently, take `\alpha` times the difference between three and `\alpha`, and divide by two. This is the per-firm ex-ante equilibrium profit.

### `pooling_undercut_deviation_payoff`

For an unconstrained firm choosing any admissible first-period deviation price `p_1` strictly below `\alpha`, its deviation payoff is `p_1` plus the induced off-path belief `\theta'`. The belief is determined at that deviation history rather than independently supplied.

### `pooling_sufficient_undercut_deterrence`

If `\theta'` is no greater than half of `\alpha` after an unconstrained-type undercut, then the sum of `p_1` and `\theta'` is no greater than three halves of `\alpha`, so the deviation does not improve on the equilibrium payoff. This is a sufficient implication. Its belief bound is not a necessary restriction on every pooling equilibrium; the general best-response requirements remain mandatory.

## Conditional semi-separating characterization

All requirements in this section apply only when `characterization` selects `semi_separating`, together with the general equilibrium requirements. The selected payoff construction uses the appendix interior rows with lower integration endpoint `\alpha`. The supplied analytic evaluations require positive `\alpha` where stated; no zero-argument convention is introduced.

### `semi_separating_first_period_support`

For both firms and both capacity types, first-period strategies randomize over prices from `\alpha`, inclusive, to `\bar p`, exclusive, with a mass point at `\bar p`. The index `\bar p` is strictly greater than `\alpha` and no greater than one. These are equilibrium support restrictions. The allowed endpoint of one and the stated both-type atom description are retained with the compatibility limitation described below.

### `semi_separating_second_period_range`

For participating firms in the characterized equilibrium, `p_{i2}` ranges from `\theta(\alpha)` through one, including both endpoints. This is the stated equilibrium continuation range. It neither bounds off-path deviations nor extends the interior continuation formulas to a posterior of one.

### `semi_separating_interior_sale_probability`

For each `p` from `\alpha`, inclusive, to `\bar p`, exclusive, `Q(p)` equals the probability that the rival’s first-period price `\tilde p` is strictly greater than `p`. The rival law is the mixture of its constrained and unconstrained strategies weighted by their prior probabilities. There are no atoms in this interior region, so the strict tail gives the sale probability. The derivative `Q'` comes from this same endogenous law.

### `semi_separating_constrained_payoff`

For each interior price `p` in the preceding range, obtain `\Pi^{c}(p)` by adding two components. The first is `Q(p)` multiplied by `p`. The second is the integral with respect to `\tilde p`, from `\alpha` to `p`, of the negative of `Q'(\tilde p)` multiplied by `\theta(\tilde p)`. The first component is expected immediate sales revenue; the second accounts for continuation profit when the rival sells first. The continuous density excludes the upper atom.

### `semi_separating_unconstrained_payoff`

For every such interior `p`, obtain `\Pi^{u}(p)` by multiplying `Q(p)` by the sum of `p` and `\theta(p)`, then adding the integral with respect to `\tilde p`, from `\alpha` to `p`, of the negative of `Q'(\tilde p)` multiplied by `\theta(\tilde p)`. An unconstrained firm can earn continuation profit even after making the first-period sale.

### `semi_separating_linked_payoffs`

For every interior `p` from `\alpha` up to but excluding `\bar p`, `\Pi^{u}(p)` equals `\Pi^{c}(p)` plus the product of `Q(p)` and `\theta(p)`. The difference between type-conditional payoffs is the continuation value available to the unconstrained seller.

### `semi_separating_constrained_indifference`

For every interior support price `p`, `\Pi^{c}(p)` equals `\alpha`. The constrained type is therefore indifferent across all prices in this part of its equilibrium support.

### `semi_separating_unconstrained_indifference`

For every interior support price `p`, `\Pi^{u}(p)` equals `\Pi^{u}(\alpha)`. The unconstrained type likewise receives a constant total expected payoff throughout this part of the support.

### `semi_separating_lower_tail_boundary`

`Q(\alpha)` equals one. This fixes the lower-support boundary of the interior sale-probability function and does not supply any definition at the upper atom.

### `semi_separating_positive_product_invariant`

For every interior support price `p`, the product of `Q(p)` and `\theta(p)` equals `\theta(\alpha)` and is strictly positive. Thus `Q(p)` can be evaluated by dividing `\theta(\alpha)` by `\theta(p)`, while still agreeing with the endogenous rival-price law. This invariant gives positive first-period sale probability at the unconstrained type’s interior prices and, together with the characterization, an increasing posterior as price rises.

### `semi_separating_upper_posterior`

At the upper atom, `\theta(\bar p)` equals `\bar p`. This is an endpoint posterior, distinct from the limit approached through interior prices.

### `semi_separating_posterior_left_limit`

As `p` approaches `\bar p` from below, the limit of `\theta(p)` equals half of `\theta(\bar p)`, and therefore half of `\bar p`. The endpoint posterior is not identified with this left limit.

### `semi_separating_interior_posterior`

For each positive `p` from `\alpha`, inclusive, to `\bar p`, exclusive, form an argument by dividing negative twice `p` by the product of the square of `e` and `\bar p`. Evaluate `W_{-1}` at that argument and negate the result. `\theta(p)` is `p` divided by that negated result. This fixes the interior shape of the endogenous belief function using the specified negative real branch.

### `semi_separating_lower_posterior`

For positive `\alpha`, form an argument by dividing negative twice `\alpha` by the product of the square of `e` and `\bar p`. `\theta(\alpha)` is negative `\alpha` divided by the value of `W_{-1}` at that argument. No evaluation or limiting convention at a zero value of `\alpha` is supplied.

### `semi_separating_below_support_beliefs`

At every admissible observed first-period price `p` strictly below `\alpha`, assign `\theta(p)` the value zero. This specifies the below-support off-path belief without defining the missing admissible action domain.

### `semi_separating_above_support_beliefs`

At every admissible observed first-period price `p` strictly above `\bar p`, assign `\theta(p)` the value one. At prices from `\alpha` through `\bar p`, beliefs instead remain tied to the equilibrium type-dependent strategies through Bayes’ Rule and the stated posterior restrictions.

### `semi_separating_unconstrained_equilibrium_profit`

`\Pi^{u}(\alpha)` equals `\alpha` plus the product of `Q(\alpha)` and `\theta(\alpha)`. Because the lower-tail boundary makes `Q(\alpha)` one, this is `\alpha` plus `\theta(\alpha)`. This retained payoff identity is not supplemented by either conflicting printed Lambert-function profit expression.

### `appendix_upper_atom_payoff_calculation`

Use `Q(\bar p)` exclusively as the full rival-price upper atom in this calculation. On one side, take the limit from below of the product of `Q(p)` and `p`, then add the integral with respect to `\tilde p`, from `\alpha` to `\bar p`, of the negative of `Q'(\tilde p)` multiplied by `\theta(\tilde p)`. Require this to equal one half of the sum of two products—`Q(\bar p)` multiplied by `\bar p`, and `Q(\bar p)` multiplied by `\theta(\bar p)`—plus the identical integral. The half factor applies the tie lottery to the endpoint terms.

### `appendix_upper_atom_product_calculation`

The limit, as `p` approaches `\bar p` from below, of the product of `Q(p)` and `\theta(p)` must equal one half of `Q(\bar p)` multiplied by `\theta(\bar p)`. Here again `Q(\bar p)` is the full rival-price atom before the tie-winning probability is applied.

### `appendix_full_upper_atom`

Under the appendix endpoint interpretation, `Q(\bar p)` equals twice `\theta(\alpha)` divided by `\bar p`. Its supplied analytic evaluation requires positive `\alpha`. The actual first-period sale probability at `\bar p` is half this mass, while the probability that the rival price strictly exceeds `\bar p` is zero. These three endpoint meanings must not be imposed as one function value, and the full-atom notation is not replaced by an interior limit.

### `semi_separating_bayesian_normalization`

For positive `\alpha`, integrate the negative of `Q'(p)` multiplied by `\theta(p)` with respect to `p` from `\alpha` to `\bar p`, and add the full atom `Q(\bar p)` multiplied by `\bar p`. Require this total to equal `\alpha`. Also require it to equal negative `\theta(\alpha)` multiplied by the value of `W_{-1}` at the argument obtained by dividing negative twice `\alpha` by the product of the square of `e` and `\bar p`. The atom term uses the endpoint posterior `\theta(\bar p)`, which equals `\bar p`. This is aggregate Bayesian normalization; it does not replace Bayesian consistency of the two type-dependent strategy laws.

## Retained distinctions and limitations

- The operative purchasing rule includes price one. A conflicting strict purchasing threshold is not imposed alongside it. Willingness to pay remains distinct from the unspecified global price-action domain.
- The main-text lower-limit symbol `\underline p` is described as a lowest second-period price. The selected appendix payoff rows instead use `\alpha` as the first-period lower support endpoint. These descriptions are not identified, and the alternative payoff systems are not imposed together.
- One printed unconstrained-profit form uses a positive argument for `W_{-1}`, incompatible with the specified negative real branch. Another adds to `\alpha` the quotient of `\alpha` and an unsubscripted `W` evaluation at the negative argument, conflicting with the retained payoff identity and posterior. Neither expression is enforced, and neither its sign nor its branch is silently repaired.
- The retained normalization weights the continuous rival-price density by `\theta(p)`. A distinct printed condition weights it by `p`; that price-weighted condition is not imposed additionally.
- The allowed case where `\bar p` is one makes `\theta(\bar p)` one. With an interior prior and a positive unconditional upper atom, Bayesian updating then requires zero unconstrained-type mass at that atom. This conflicts with interpreting the both-type atom statement as requiring strictly positive mass for each type. The allowed endpoint and stated atom description are retained without replacement atoms or an additional strict upper bound. Consistency of this case is not established.
- Baseline endpoint priors remain permitted. The displayed pooling continuation is restricted to interior priors, and the semi-separating analytic construction has no established evaluation at a zero prior. These limitations do not authorize changing the baseline parameter domain.
- The type-dependent first-period strategy laws remain part of the equilibrium. No additional type-specific density formulas are supplied, and the derived interior `Q(p)` alone does not specify both laws. Local posterior records or cached analytic values cannot replace the full history-dependent assessment.

The retained model has continuous-price strategy distributions, endogenous belief functions, and infinitely many history-specific optimality and deviation requirements. Its scalar decision and constraint dimensions are infinite; there is no supported finite size tier or finite history tree. No discretization, numerical integration tolerance, or approximate finite surrogate is specified. The absence of separating equilibria is a characterization result, not an added finite constraint.

The purchasing rule and capacity semantics imply an upper total profit of one for a constrained firm and two for an unconstrained firm; averaging by the prior gives an upper ex-ante profit of two reduced by `\alpha`. These are derived payoff bounds, not global price bounds, and do not establish lower bounds or well-defined expectations for every possible strategy.

The general paper leaves the full action domain implicit and prints conflicting forms for some semi-separating endpoint conditions. The instances specify symmetric pooling.

For each of the ten priors, give one symmetric pooling perfect Bayesian equilibrium. Supply both sellers’ type-dependent first prices, public-history continuation laws, and beliefs after deviations. If no first-period sale occurs, this assessment uses the continuation in which both sellers quote zero. Verify that neither seller can improve its own expected profit at any relevant history and report the resulting type-specific payoffs.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.en.md)

The shared [submission template](solution_template.json) uses the following decision fields. `status`, `solution_concept`, `characterization`, `a`, `actions`, `beliefs`, `bounds`, `certificate`, `instance_id`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

Each solution specifies one symmetric pooling perfect Bayesian equilibrium in a two-period capacity game. The checker verifies strategies and beliefs on the submitted equilibrium branch, including off-path continuations, tie lotteries and exact payoffs over all unilateral price deviations. The reported bounds belong to each seller facing the prescribed rival. The semi-separating branch remains a model alternative.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Garcia, Janssen, Shopova (2023). Dynamic Pricing with Uncertain Capacities. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2022.4613) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## Large instances · continuous mixed prices

The original model has two firms and two periods. At the on-path capacity posterior t=α, the second-period sellers choose entire continuous mixed-price distributions. Each large input specifies N disjoint price intervals covering [t,1]. Each firm freely assigns its sale-price probability across these intervals, with reciprocal-square conditional density within each interval. The non-selling firm also chooses an atom at the reservation price. These are variables of the two firms' actual pricing strategies. Their equilibrium is exactly representable in this family. For every price p below 1, the first-period winner earns p·Pr(P_N>p) and the non-seller earns p·[t+(1−t)Pr(P_S>p)]. Equating each payoff to t links a seller's probability weights to the rival's incentives. The sparse optimizer imposes both firms' adjacent-price indifference equations, the boundary atom and both probability totals. The checker verifies each exact mass and checks conservation by telescoping. The reciprocal-square conditional law guarantees indifference at every interior price. The original verifier continues to certify the off-path histories, the reservation-price tie and all first-period deviations.
