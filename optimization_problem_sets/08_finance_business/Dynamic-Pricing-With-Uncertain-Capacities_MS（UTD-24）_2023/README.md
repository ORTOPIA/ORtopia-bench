<a name="english"></a>

# Dynamic Pricing with Uncertain Capacities

[English](#english) · [简体中文](#chinese)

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

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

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

---

<a name="chinese"></a>

# Dynamic Pricing with Uncertain Capacities

[English](#english) · [简体中文](#chinese)

**P0496** · 金融与商业

两家企业的时效性产品两期定价问题

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

两家企业各自知道自己的容量。第一期同时报价后，双方观察公开价格和销售结果，再为第二期定价。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 5 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 5 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 5 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 5 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 5 页](assets/mathematical_model_zh/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景与模型范围

## 场景与模型范围

两家企业在两个销售期内销售具有时效性的产品，例如机票或酒店客房。每家企业私下知道自己的初始容量。容量受限企业总共只能销售一个单位；容量不受限企业能够满足两个时期的需求。价格可能透露容量信息，从而影响后续竞争。

核心模型是完整的基准完美贝叶斯均衡，由定价策略、信念和序贯最优响应要求共同构成。必填元数据字段 `characterization` 可选择 `baseline`、`symmetric_pooling` 或 `semi_separating`。该字段没有数学符号，既不是经济参数，也不是决策变量。一般均衡要求始终适用。下文的混同刻画和半分离刻画是有条件适用的替代分支，不能同时施加。

第一销售期之前，自然独立抽取两家企业的容量类型，每家企业只获知自己的类型。随后，两家企业同时选择第一期价格。每期有一名短视消费者到达，需求为一个单位。如果仍有容量的企业所报最低价格不超过一，消费者就向最低价企业购买；否则，消费者永久离开。当两家企业报出相同且可购买的价格时，其中一家获得全部一个单位的需求，每家获胜的概率均为二分之一。需求不会拆分成部分单位销售。

第一期购买机会结束后，两家企业的价格以及实际销售结果均公开可见。企业更新信念，只有仍有容量的企业才选择第二期价格。第二期继续使用相同的购买规则和平价抽签规则。生产成本为零，因此利润就是销售收入。模型不含折现因子。

## 集合与索引

- `i` 和 `j` 表示两家企业，编号为一和二。两个索引同时出现时，`j` 表示 `i` 的竞争对手。
- `t` 表示第一或第二销售期。时期零仅表示初始容量抽取时点，不是额外的销售期。
- `c` 表示容量受限类型，`u` 表示容量不受限类型。因此，两家企业共有四种联合类型组合。
- `S` 表示第一期完成销售的企业，`N` 表示第一期未完成销售的企业。这两个角色由实际销售结果决定；如果两家都未销售，就不赋予这两个角色。

## 参数与派生量

必需的数值经济输入 `\alpha` 是企业容量受限的共同先验概率。在一般基准模型中，它可以取零至一之间的值，包含两端。容量不受限的概率为一减去 `\alpha`。由于两家企业的类型独立，两家均受限的概率为 `\alpha` 的平方；每一种一方受限、另一方不受限的组合，其概率为 `\alpha` 与其补概率的乘积；两家均不受限的概率为该补概率的平方。

以下固定输入没有独立的数学符号：受限容量允许总共销售恰好一个单位；不受限容量足以满足两个时期的需求，但不规定实物库存恰好为两个单位；生产成本为零；每期需求为一个单位；消费者支付意愿为一；每家企业在平价抽签中的获胜概率为二分之一。

在 `semi_separating` 分支中，`\bar p` 是必需的均衡族索引，严格大于 `\alpha` 且不超过一。它确定均衡价格支撑集的上端点。企业不对该索引进行优化，它也不是所有可行价格行动的上界。

以下量均由模型推导，不能独立给定或随机生成：

- `\theta` 是某个第一期确实发生销售的后续历史中的局部后验值，由销售企业的已观察价格及均衡评估确定。它不是另一项先验，也不是对所有历史固定不变的信念。
- `p_1^{*}` 是由 `\alpha` 确定的对称混同价格。
- `Q(p)` 是半分离刻画中内部价格处的第一期销售概率，由竞争对手的策略分布和后验刻画共同确定。`Q'` 表示该函数在可微内部区域的导数，取值非正。上端点原子处不施加导数要求。
- `Q(\bar p)` 仅在下文的附录端点计算中表示竞争对手价格在上端点的完整无条件原子质量。它是零至一之间的概率质量，与该端点的实际销售概率不同。
- `\pi_2^{N}(p_2)` 表示未销售企业的第二期期望利润。`\Pi^{c}(p)` 和 `\Pi^{u}(p)` 表示给定容量类型及第一期价格后的两期总期望利润。这些函数及均衡利润均为内生派生量。

`p` 表示一般的第一期价格，`\tilde p` 表示竞争对手的第一期价格，`p_1` 表示混同讨论中的第一期偏离价格。`p_2` 表示一般的后续定价价格。

`W_{-1}` 表示 Lambert 函数的负实分支，`e` 表示自然常数。对于从负一除以 `e` 开始、包含该端点但不包含零的自变量，该分支返回不大于负一的实数；这个实数与其自身指数值的乘积等于输入自变量。模型没有给出在零处的有限取值约定。

## 决策变量与目标

对每家企业 `i`，`p_{i1}^{c}` 和 `p_{i1}^{u}` 分别表示给定其私有容量类型后的第一期定价策略，两者都允许为混合策略。纯价格对应退化概率分布。因此，这里有四个策略对象，不能直接视为四个标量决策。`p_{i1}` 是从相应策略中实现的价格，不是额外的独立选择。

对每家企业及每个相关第一期历史，`p_{i2}(p_{i1},p_{j1})` 表示企业仍有容量时采用的第二期策略，允许混合；`p_{i2}` 表示实现的第二期价格。虽然该策略的符号只显示两家企业的第一期价格，实际销售结果也决定企业能否参与第二期以及 `S` 和 `N` 的角色。

`\theta(p_{j1})` 表示竞争对手容量受限的内生后验概率，对一般观察价格也写作 `\theta(p)`。`\theta'` 表示混同均衡中降价偏离后的特定历史信念值。这些信念值都必须是概率。`F^{S}(p_2)` 和 `F^{N}(p_2)` 是内生的第二期价格累积分布函数，分别代表对应角色的后续策略。销售企业的分布以其仍有容量为条件。

模型没有完整规定全局可行价格行动域，也没有规定全局下界、上界或符号限制。均衡支撑区间和消费者支付意愿都不能充当这些界限。第一期高于一的价格偏离仍须纳入考虑。

目标分别适用于每家企业 `i` 的每一种容量类型。该类型通过 `p_{i1}^{c}` 或 `p_{i1}^{u}`，在竞争对手策略 `p_{j1}^{c}`、`p_{j1}^{u}` 以及均衡后续反应固定的条件下，最大化自身第一期期望利润与第二期期望利润之和。期望涵盖独立的容量不确定性、混合定价、平价抽签、容量消耗及后续行为。这是分散决策的均衡目标；利润在同一家企业的两个时期之间相加，而不是在两家企业之间相加。

## 一般均衡与后续博弈要求

### `bayesian_belief_consistency`

对每家企业 `i`、其竞争对手 `j` 以及每个相关第一期观察结果，未销售企业在第二期开始时，只要能够使用贝叶斯法则，就据此更新 `\theta(p_{j1})`。若观察价格具有正概率原子，先将受限类型在该价格的原子质量乘以 `\alpha`，再除以该价格的无条件原子质量；分母由两种类型的原子质量按照各自先验概率加权形成。对于连续或混合分布，应使用相应的条件概率分布。零概率观察不允许使用零除以零，也不允许自行添加分母处理约定。

### `continuation_sequential_optimality`

对于由 `p_{11}` 和 `p_{21}` 构成的每一对第一期价格，以及每个相关的已观察销售结果，每家仍有容量的企业 `i` 都必须在给定竞争对手价格 `p_{j2}` 和更新后的信念 `\theta(p_{j1})` 时，选择使第二期期望利润最大的 `p_{i2}`。混合后续策略也必须是最优响应。这一要求涵盖均衡路径外历史和两家企业第一期均未销售的历史。偏离范围是可行价格行动域，但该行动域尚未完整规定。

### `first_period_type_conditional_optimality`

对每家企业 `i` 的每种类型，适用策略 `p_{i1}^{c}` 或 `p_{i1}^{u}` 必须在给定 `p_{j1}^{c}`、`p_{j1}^{u}` 以及均衡反应 `p_{i2}(p_{i1},p_{j1})` 时，使两期总期望利润最大。所有可行偏离都应结合其诱导的后续均衡评估进行比较。某项均衡刻画的支撑集不能限制偏离集合。

### `continuation_original_type_independence`

在企业 `i` 仍有容量的每个后续历史中，`p_{i2}(p_{i1},p_{j1})` 不依赖该企业最初是 `c` 类型还是 `u` 类型。最后一个销售期中，与企业自身容量有关的信息是它是否仍能供货。

### `mixed_strategy_probability_domains`

每个混合定价策略都必须是总质量为一的概率分布。`F^{S}` 和 `F^{N}` 的取值介于零和一之间，必须单调不减、右连续，并具有通常的下尾极限零和上尾极限一。所有适用的 `\theta(p)` 和 `\theta'` 也必须取零至一之间的值。这些要求不引入价格网格，也不限定某个额外的参数化策略族。

### `interior_seller_continuation_cdf`

第一期发生销售后，若局部后验 `\theta` 严格介于零和一之间，则对从 `\theta` 开始、包含该下端点但不包含一的 `p_2`，`F^{S}(p_2)` 等于一减去一个分数。该分数的分子为 `\theta` 与一减去 `p_2` 所得差值的乘积，分母为一减去 `\theta` 所得差值与 `p_2` 的乘积。这刻画销售企业在仍有容量条件下的混合后续价格。

### `interior_nonseller_continuation_cdf`

在相同的销售历史和内部后验条件下，对从 `\theta` 开始、包含该下端点但不包含一的 `p_2`，`F^{N}(p_2)` 等于一减去 `\theta` 除以 `p_2` 所得的商。未销售企业仍有容量是共同知识。

### `continuation_cdf_support_completion`

在每个 `\theta` 严格介于零和一之间的适用历史中，价格低于 `\theta` 时，`F^{S}(p_2)` 和 `F^{N}(p_2)` 都取零；价格至少为一时，两者都取一。这依据支撑集和概率分布的含义补全了后续分布，并不构成全局价格行动限制。

### `continuation_endpoint_atoms`

对于每个适用的内部后验，`F^{S}` 在一处的左极限和值都为一，因此仍有容量的销售企业在该处没有原子。`F^{N}` 在一处的左极限为一减去 `\theta`，而在一处的值为一。因此，未销售企业在一处具有大小为 `\theta` 的原子。

### `nonseller_continuation_profit_definition`

对于内部后验及所刻画后续博弈中不超过一的任意可行 `p_2`，`\pi_2^{N}(p_2)` 是两部分之和。垄断部分为 `\theta` 与 `p_2` 的乘积。竞争部分为 `\theta` 的补概率、`F^{S}(p_2)` 的补概率以及 `p_2` 三者的乘积。两部分分别对应竞争对手已经售罄和仍有容量的情况。

### `nonseller_continuation_indifference`

对于每个适用的内部后验，当 `p_2` 从 `\theta` 变化至一并包含两端时，`\pi_2^{N}(p_2)` 始终等于 `\theta`，在价格一处也如此。因此，未销售企业在整个均衡支撑集上获得相同的期望后续利润。

### `available_seller_continuation_indifference`

对于每个适用的内部后验及从 `\theta` 开始、包含下端点但不包含一的 `p_2`，将 `F^{N}(p_2)` 的补概率乘以 `p_2`，所得结果必须等于 `\theta`。这表示仍有容量的销售企业在其连续支撑集上的期望后续利润保持不变。该严格尾概率表达不能扩展到价格一处与未销售企业的原子发生平价的情况。

### `fully_revealing_continuation_cases`

在第一期确实发生销售的历史中，局部 `\theta` 为零表示销售企业确定仍有容量，后续形成价格为零的竞争；局部 `\theta` 为一表示销售企业确定已经售罄，后续形成价格为一的垄断。这是两个单独规定的后续情形，不能在这两个后验端点代入内部累积分布表达。在后验为一的端点，垄断价格一是未销售企业根据其信念作出的选择。若另一企业实际仍有容量，则须另查它的最优响应。十个给定混同算例的出售后验均严格介于零和一之间。两家在首期均未售出的延续历史中，本组均衡选择两家在第二期均报零。

## 有条件适用的对称混同刻画

本节要求仅在 `characterization` 选择 `symmetric_pooling` 时适用。所给混合后续构造要求 `\alpha` 严格介于零和一之间，一般均衡要求仍然适用。

### `pooling_first_period_prices`

对两家企业 `i`，`p_{i1}^{c}` 和 `p_{i1}^{u}` 都是集中在 `p_1^{*}` 的退化分布，而 `p_1^{*}` 等于 `\alpha`。因此，两种类型选择相同的第一期价格。

### `pooling_on_path_posterior`

`\theta(\alpha)` 等于 `\alpha`，因为观察混同价格不会提供类型信息。一家企业向上偏离后，对于仍报出路径内价格的未偏离竞争对手，这一后验仍然成立。

### `pooling_seller_continuation`

以下以先验为支撑下端的价格分布适用于双方均按混同价格报价并成交的历史，此时对销售企业的后验等于先验。其他报价成交时，两条后续分布均使用该次实际销售历史的局部后验。对于从 `\alpha` 开始、包含下端点但不包含一的 `p_2`，`F^{S}(p_2)` 等于一减去一个分数。分子为 `\alpha` 与一减去 `p_2` 所得差值的乘积，分母为一减去 `\alpha` 所得差值与 `p_2` 的乘积。共同的支撑补全要求和端点要求也同时适用。

### `pooling_nonseller_continuation`

以下以先验为支撑下端的价格分布适用于双方均按混同价格报价并成交的历史，此时对销售企业的后验等于先验。其他报价成交时，两条后续分布均使用该次实际销售历史的局部后验。对于从 `\alpha` 开始、包含下端点但不包含一的 `p_2`，`F^{N}(p_2)` 等于一减去 `\alpha` 除以 `p_2` 所得的商。该累积分布函数在一处向上跳跃 `\alpha`。其余取值遵循共同的支撑补全要求。

### `pooling_type_conditional_profits`

对每家企业，给定容量受限时的两期总期望利润为 `\alpha`；给定容量不受限时，为 `\alpha` 的三分之二倒数倍，即三倍 `\alpha` 再除以二。这些都是派生的均衡利润，不是额外输入参数。

### `pooling_ex_ante_profit`

对尚未获知自身类型的每家企业，用 `\alpha` 对受限类型利润加权，用 `\alpha` 的补概率对不受限类型利润加权，然后将两部分相加。等价地，将 `\alpha` 乘以三减去 `\alpha` 所得的差值，再除以二。这给出每家企业的事前均衡利润。

### `pooling_undercut_deviation_payoff`

对于选择任意可行第一期偏离价格 `p_1` 且该价格严格低于 `\alpha` 的不受限企业，偏离收益为 `p_1` 加上诱导的路径外信念 `\theta'`。该信念由相应偏离历史确定，不能独立给定。

### `pooling_sufficient_undercut_deterrence`

如果不受限类型降价偏离后的 `\theta'` 不超过 `\alpha` 的一半，那么 `p_1` 与 `\theta'` 之和不超过三倍 `\alpha` 再除以二，因此该偏离不会提高均衡收益。这是一个充分条件的蕴含关系。其信念界限并非所有混同均衡都必须满足的必要限制；一般最优响应要求仍然必须满足。

## 有条件适用的半分离刻画

本节要求仅在 `characterization` 选择 `semi_separating` 时适用，并与一般均衡要求共同施加。选定的收益构造采用附录中以下积分端点为 `\alpha` 的内部收益条目。下文注明的解析求值要求正的 `\alpha`，不额外引入零自变量处理约定。

### `semi_separating_first_period_support`

对两家企业和两种容量类型，第一期策略在从 `\alpha` 开始、包含该下端点但不包含 `\bar p` 的价格区间内随机化，并在 `\bar p` 处具有原子。索引 `\bar p` 严格大于 `\alpha` 且不超过一。这些限制描述均衡支撑集。允许上端点为一的范围以及两种类型均有原子的表述都予以保留，其兼容性限制见下文。

### `semi_separating_second_period_range`

在所刻画均衡中，对参与第二期的企业，`p_{i2}` 从 `\theta(\alpha)` 取到一，并包含两端。这是规定的均衡后续价格范围，既不限制路径外偏离，也不将内部后续表达扩展到后验为一的情况。

### `semi_separating_interior_sale_probability`

对于从 `\alpha` 开始、包含该下端点但不包含 `\bar p` 的每个 `p`，`Q(p)` 等于竞争对手第一期价格 `\tilde p` 严格大于 `p` 的概率。竞争对手的价格分布由其受限和不受限策略按各自先验概率混合形成。该内部区域没有原子，因此严格尾概率就是销售概率。导数 `Q'` 必须来自同一个内生分布。

### `semi_separating_constrained_payoff`

对上述范围内的每个内部价格 `p`，`\Pi^{c}(p)` 由两部分相加得到。第一部分为 `Q(p)` 与 `p` 的乘积。第二部分以 `\tilde p` 为积分变量，从 `\alpha` 积分到 `p`，被积函数是 `Q'(\tilde p)` 的相反数与 `\theta(\tilde p)` 的乘积。第一部分是预期当期销售收入，第二部分对应竞争对手先销售后本企业获得的后续利润。该连续密度不包含上端点原子。

### `semi_separating_unconstrained_payoff`

对每个这样的内部价格 `p`，先将 `Q(p)` 乘以 `p` 与 `\theta(p)` 之和，再加上以 `\tilde p` 为积分变量、从 `\alpha` 到 `p` 的积分，得到 `\Pi^{u}(p)`。被积函数是 `Q'(\tilde p)` 的相反数与 `\theta(\tilde p)` 的乘积。不受限企业即使在第一期完成销售，仍然能够获得后续利润。

### `semi_separating_linked_payoffs`

对于从 `\alpha` 开始但不包含 `\bar p` 的每个内部价格 `p`，`\Pi^{u}(p)` 等于 `\Pi^{c}(p)` 加上 `Q(p)` 与 `\theta(p)` 的乘积。两种类型的条件收益差额，是不受限企业在完成第一期销售后仍可获得的后续价值。

### `semi_separating_constrained_indifference`

对每个内部支撑价格 `p`，`\Pi^{c}(p)` 都等于 `\alpha`。因此，受限类型在其均衡支撑集的这一部分内对所有价格无差异。

### `semi_separating_unconstrained_indifference`

对每个内部支撑价格 `p`，`\Pi^{u}(p)` 都等于 `\Pi^{u}(\alpha)`。因此，不受限类型在该部分支撑集上也获得不变的两期总期望利润。

### `semi_separating_lower_tail_boundary`

`Q(\alpha)` 等于一。这固定了内部销售概率函数的下支撑边界，并没有给出上端点原子处的定义。

### `semi_separating_positive_product_invariant`

对每个内部支撑价格 `p`，`Q(p)` 与 `\theta(p)` 的乘积等于 `\theta(\alpha)`，并且严格为正。因此，可以将 `\theta(\alpha)` 除以 `\theta(p)` 来求取 `Q(p)`，同时仍须保证结果与内生的竞争对手价格分布一致。该不变量使不受限类型采用的内部价格具有正的第一期销售概率，并结合其余刻画给出随价格上升而增加的后验。

### `semi_separating_upper_posterior`

在上端点原子处，`\theta(\bar p)` 等于 `\bar p`。这是端点处的后验，与通过内部价格逼近时的极限不同。

### `semi_separating_posterior_left_limit`

当 `p` 从下方趋近 `\bar p` 时，`\theta(p)` 的极限为 `\theta(\bar p)` 的一半，因此也为 `\bar p` 的一半。不能将端点后验与这个左极限视为同一个值。

### `semi_separating_interior_posterior`

对从 `\alpha` 开始、包含该下端点但不包含 `\bar p` 的每个正价格 `p`，先将负的两倍 `p` 除以 `e` 的平方与 `\bar p` 的乘积，得到一个自变量。计算 `W_{-1}` 在该自变量处的值，再取其相反数。用 `p` 除以这个相反数，即得到 `\theta(p)`。这使用规定的负实分支确定内生信念函数在内部区域的形状。

### `semi_separating_lower_posterior`

当 `\alpha` 为正时，先将负的两倍 `\alpha` 除以 `e` 的平方与 `\bar p` 的乘积，得到一个自变量。以负的 `\alpha` 除以 `W_{-1}` 在该自变量处的值，即得到 `\theta(\alpha)`。模型没有给出 `\alpha` 为零时的求值或极限约定。

### `semi_separating_below_support_beliefs`

对于每个严格低于 `\alpha` 的可行第一期观察价格 `p`，将 `\theta(p)` 设为零。这规定了支撑集下方的路径外信念，但不补充缺失的可行价格行动域。

### `semi_separating_above_support_beliefs`

对于每个严格高于 `\bar p` 的可行第一期观察价格 `p`，将 `\theta(p)` 设为一。对于从 `\alpha` 到 `\bar p` 并包含两端的价格，信念仍通过贝叶斯法则及所列后验限制，与均衡中的类型相关策略相联系。

### `semi_separating_unconstrained_equilibrium_profit`

`\Pi^{u}(\alpha)` 等于 `\alpha` 加上 `Q(\alpha)` 与 `\theta(\alpha)` 的乘积。由于下尾边界要求 `Q(\alpha)` 为一，该收益也就是 `\alpha` 加上 `\theta(\alpha)`。保留这一收益恒等关系，不再额外施加两条相互冲突的 Lambert 函数利润表达。

### `appendix_upper_atom_payoff_calculation`

本项计算中的 `Q(\bar p)` 仅表示竞争对手价格在上端点的完整原子质量。一侧先取 `Q(p)` 与 `p` 的乘积在 `p` 从下方趋近 `\bar p` 时的极限，再加上以 `\tilde p` 为积分变量、从 `\alpha` 到 `\bar p` 的积分，被积函数是 `Q'(\tilde p)` 的相反数与 `\theta(\tilde p)` 的乘积。另一侧先将两个乘积相加：一个为 `Q(\bar p)` 与 `\bar p` 的乘积，另一个为 `Q(\bar p)` 与 `\theta(\bar p)` 的乘积；取该和的一半，再加上完全相同的积分。要求两侧相等。二分之一因子对端点项应用平价抽签规则。

### `appendix_upper_atom_product_calculation`

当 `p` 从下方趋近 `\bar p` 时，`Q(p)` 与 `\theta(p)` 的乘积之极限，必须等于 `Q(\bar p)` 与 `\theta(\bar p)` 乘积的一半。此处 `Q(\bar p)` 同样是在应用平价获胜概率之前的完整竞争对手价格原子质量。

### `appendix_full_upper_atom`

按附录端点解释，`Q(\bar p)` 等于两倍 `\theta(\alpha)` 除以 `\bar p`。所给解析求值要求 `\alpha` 为正。企业在 `\bar p` 处的实际第一期销售概率是该质量的一半，而竞争对手价格严格高于 `\bar p` 的概率为零。这三种端点含义不能同时施加为同一个函数值，也不能用内部极限替换完整原子记号。

### `semi_separating_bayesian_normalization`

当 `\alpha` 为正时，以 `p` 为积分变量，从 `\alpha` 到 `\bar p` 对 `Q'(p)` 的相反数与 `\theta(p)` 的乘积积分，再加上完整原子 `Q(\bar p)` 与 `\bar p` 的乘积，要求总和等于 `\alpha`。该总和还必须等于负的 `\theta(\alpha)` 乘以某个 `W_{-1}` 函数值；其自变量由负的两倍 `\alpha` 除以 `e` 的平方与 `\bar p` 的乘积得到。原子项使用端点后验 `\theta(\bar p)`，该后验等于 `\bar p`。这是一项总体贝叶斯归一化要求，不能替代两种类型策略分布各自必须满足的贝叶斯一致性。

## 保留的区别与限制

- 实际购买规则包含价格恰好为一的情况，不同时施加与之冲突的严格购买门槛。消费者支付意愿与尚未规定完整的全局价格行动域是不同概念。
- 正文中的下限符号 `\underline p` 被描述为第二期最低价格。选定的附录收益条目则使用 `\alpha` 作为第一期支撑下端点。两种描述不能直接等同，两套收益表达也不同时施加。
- 一条印出的不受限类型利润表达向 `W_{-1}` 输入正自变量，与指定的负实分支不相容。另一条表达将 `\alpha` 除以未标明分支的 `W` 在负自变量处的值，再把所得商加到 `\alpha` 上，与保留的收益恒等关系及后验表达冲突。两者均不施加，也不暗中修正符号或分支。
- 保留的归一化要求用 `\theta(p)` 对连续的竞争对手价格密度加权。另一个印出的条件改用 `p` 加权；不额外施加该价格加权条件。
- 允许 `\bar p` 为一意味着 `\theta(\bar p)` 为一。当先验严格介于零和一之间，且上端点无条件原子为正时，贝叶斯更新要求不受限类型在该原子处的质量为零。这与把两类型原子表述理解为每种类型都必须具有严格正质量相冲突。保留允许的端点及原子表述，不添加替代原子，也不增加严格的上界限制。该情形的一致性尚未确立。
- 基准模型仍允许先验取两个端点。所展示的混同后续构造只适用于内部先验，半分离解析构造则没有先验为零时的既定求值方式。这些限制不授权改变基准参数域。
- 两种类型各自的第一期策略分布仍是均衡的一部分。没有额外给定类型专属密度，仅有派生的内部 `Q(p)` 不能完整确定两种分布。局部后验记录或缓存的解析数值也不能替代完整的历史相关均衡评估。

保留的模型包含连续价格上的策略分布、内生信念函数，以及无限多项针对不同历史的最优性和偏离要求。其标量决策维数和约束数量均为无限，未建立有限规模分档或有限历史树。模型没有指定离散化、数值积分容差或有限近似替代模型。不存在分离均衡是一项均衡刻画结论，并不是额外的有限约束。

购买规则和容量含义可以推出：受限企业的总利润至多为一，不受限企业的总利润至多为二；按先验加权后，事前利润至多为二减去 `\alpha`。这些是派生的收益界限，并非全局价格界限，也不能据此确定所有可能策略的收益下界或保证其期望均有定义。

论文一般模型对完整行动域的界定是隐式的，半分离分支的部分端点条件存在不同印刷形式。本批实例指定对称混同分支。

对十个先验分别给出一个对称混同完美贝叶斯均衡。列出两家卖方各类型的首期价格、各公开历史下的续期报价分布以及偏离后的信念。首期未成交时，这组均衡选取双方续期均报价为零。验证任一卖方在各相关历史下单方面改变策略均不能提高自身期望利润，并报告各类型的均衡收益。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`status`, `solution_concept`, `characterization`, `a`, `actions`, `beliefs`, `bounds`, `certificate`, `instance_id`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

结果是两期容量博弈的一个对称混同完美贝叶斯均衡。分别核验两家企业的策略、信念、偏离收益以及均衡路径以外的应对。

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## 论文来源

Garcia, Janssen, Shopova (2023). Dynamic Pricing with Uncertain Capacities. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2022.4613) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## 大实例 · 原博弈的连续混合报价

原题保留两家企业、两个销售期。到达均衡路径上的容量后验 t=α 时，两家企业都选择连续的第二期混合报价。每个大实例将 [t,1] 划为 N 个互斥的报价区间，每家企业可自由配置在各区间报价的概率，区间内连续密度与价格平方的倒数成正比。第一期未成交的企业还可在保留价处设置原子概率。这些概率属于企业实际的定价策略，原均衡恰能在此族中精确表达。对于 p<1，第一期赢家的收益为 p·Pr(P_N>p)，另一方的收益为 p·[t+(1−t)Pr(P_S>p)]。把二者在支撑上的收益约束为 t，一方的混合概率就与另一方的偏离收益相联。原生稀疏模型施加两家企业相邻价格的无差异方程、边界原子和两条概率守恒。验解器逐项验证精确概率及其望远镜求和；区间内给定的连续密度保证每个内部价格均无差异。原验解器仍认证离轨历史、保留价平局及两家企业第一期的全部单边偏离。
