<a name="english"></a>

# Incentives for Retailer Forecasting: Rebates vs. Returns

[English](#english) · [简体中文](#chinese)

**P0471** · Warehousing, Logistics and Supply Chains

Manufacturer Rebate Contract Design and Retailer Forecasting Decisions

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

After the manufacturer offers a rebate contract or menu, the retailer may pay for a private demand signal before accepting or rejecting an offer. The manufacturer pays the retailer a rebate on units actually sold.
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

## Scenario and modeling scope

A manufacturer supplies one product to a retailer for one selling period. Demand is exogenous and uncertain. Before ordering, the retailer can pay for forecasting that privately reveals either a favorable or an unfavorable demand signal. Forecasting can improve the match between production and demand, but the manufacturer cannot observe whether the retailer forecasts or which signal she receives. A rebate contract therefore influences both information acquisition and the retailer’s subsequent contract choice.

The manufacturer chooses the quantity, the rebate paid per unit actually sold to consumers, and the total transfer paid by the retailer upon acceptance. Production occurs before the selling season. Unsold inventory has negligible salvage value, and rejecting the offer provides a reservation profit of zero.

The complete model consists of two alternative optimization problems. The no-forecasting problem offers one contract and induces acceptance without forecasting. The forecasting problem offers two contracts and induces forecasting followed by signal-dependent contract selection. Each problem is optimized separately, and their optimal manufacturer profits determine the final regime. Their constraints must not be imposed simultaneously on a single menu.

The sequence of events is:

1. The manufacturer offers the contract or menu.
2. The retailer decides whether to forecast and, if she does, privately observes the signal.
3. The retailer chooses an offered contract or rejects the offer.
4. Upon acceptance, the manufacturer produces the contracted quantity and receives the total transfer.
5. Demand is realized, sales occur, and the manufacturer pays the sales rebate.

The selected formulation retains both complete optimization problems and their endogenous comparison. Analytical optimal-contract characterizations are not substituted for these problems. Returns contracts, linear-transfer restrictions, additional signals, multiple products, multiple periods, and continuous forecasting effort are outside the scope.

## Sets and indices

- `S` identifies the retailer’s demand information. Its possible labels are `H`, `L`, and `N`.
- `H` denotes the favorable forecasting signal, and `L` denotes the unfavorable forecasting signal.
- `N` denotes unconditional demand information when forecasting is not used. It is not a third forecasting signal.
- `C` identifies an offered contract. In the no-forecasting problem, its only label is `N`. In the forecasting problem, its labels are `H` and `L`.
- `x` is a nonnegative demand threshold used when describing distributions. The symbol `q` denotes a generic nonnegative quantity when describing a quantity-dependent function; it is not an additional contract decision.

Both conditional signals and all required cross-contract payoffs remain in the model even when a signal has zero probability.

## Parameters and demand information

- `p` is the fixed retail revenue per unit sold.
- `c` is the production cost per contracted unit, incurred before demand is realized.
- `k` is the forecasting cost. It is deducted once from the retailer’s ex ante profit when she forecasts. It is already sunk when she makes a post-signal acceptance or contract-selection decision.
- `\lambda` is the probability of signal `H`. It can range from zero through one, inclusive. The probability of signal `L` is the complement of `\lambda`.
- `D_H` and `D_L` are nonnegative random demands conditional on the respective signals. Their cumulative distribution functions are `F_H` and `F_L`.
- `D_N` is nonnegative unconditional random demand, with cumulative distribution function `F_N`. Its law is derived from the conditional laws rather than specified independently.
- `F_S` denotes the distribution corresponding to information label `S`. The survival function `\bar F_S` gives one minus the corresponding cumulative distribution value at each threshold.
- `E` denotes expectation under the distribution of the demand random variable being evaluated.
- The retailer’s reservation and rejection profit is fixed at zero, not a variable benchmark parameter.

At every nonnegative threshold `x`, `F_N` is the weighted average of `F_H` and `F_L`, using `\lambda` for the high-signal weight and its complement for the low-signal weight. At every such threshold, `F_H` must be no greater than `F_L`. Thus favorable-signal demand first-order stochastically dominates unfavorable-signal demand.

The conditional distributions and `k` are common knowledge. Only the retailer observes her forecasting decision and any realized signal. No joint coupling or independence assumption between `D_H` and `D_L` is required. Strictly increasing distribution functions are not a universal restriction; discrete distributions are admissible.

The scalar inputs `p`, `c`, and `k` are finite real numbers. No additional universal sign bounds or strict price-cost ordering are imposed. In particular, numerical restrictions used to generate convenient instances must not become restrictions of the general model. The probability endpoints for `\lambda` remain admissible in the original optimization problems, even where an analytical characterization would involve an undefined division.

## Decision variables and defined quantities

For each contract label `C` in the applicable regime:

- `q_C` is the manufacturer-chosen order and production quantity.
- `r_C` is the manufacturer-chosen rebate per unit actually sold to consumers.
- `t_C` is the manufacturer-chosen total transfer paid by the retailer upon acceptance. It is not a per-unit wholesale price.

These are continuous, nonnegative variables without supplied finite upper bounds. The no-forecasting decisions are `q_N`, `r_N`, and `t_N`. The forecasting decisions are `q_H`, `r_H`, `t_H`, `q_L`, `r_L`, and `t_L`.

For each conditional information label and each applicable contract, a continuous nonnegative expected-sales auxiliary records expected realized sales. Realized sales are the smaller of the contract quantity and realized demand. These auxiliaries are defined functions of the contract quantities, not fixed input expectations or independent economic choices. Unconditional expected sales are obtained from the conditional auxiliaries using the signal probabilities.

`R^r(S,C)` denotes the retailer’s expected profit under information label `S` when choosing contract `C`, before deducting any forecasting cost. The superscript `r` identifies the rebate-contract form. These profit auxiliaries are continuous and unrestricted in sign unless a participation constraint below imposes nonnegativity.

In the no-forecasting problem only, a nonnegative acceptance-payoff auxiliary is retained separately for each of `H` and `L`. It records the better of accepting the single contract and rejecting it after that signal. Its exact definition appears below.

## Objectives and regime selection

### OBJ--N

Choose `q_N`, `r_N`, and `t_N` to maximize the manufacturer’s expected profit under unconditional demand `D_N`. Begin with the transfer `t_N`; subtract production cost, calculated by multiplying `c` by `q_N`; then subtract the expected rebate payment, calculated by multiplying `r_N` by expected sales under `D_N` at quantity `q_N`.

This objective is subject only to the no-forecasting incentive and participation constraints and the applicable definitions and domains. Its optimal value is `\mathcal M_N^r`.

### OBJ--F

Choose the two contracts indexed by `H` and `L` to maximize the manufacturer’s expected profit when the retailer forecasts and selects the intended contract after each signal.

For signal `H`, take `t_H`, subtract production cost based on `c` and `q_H`, and subtract the rebate payment based on `r_H` and expected sales under `D_H` at quantity `q_H`. Weight that profit by `\lambda`. For signal `L`, calculate the corresponding profit using `t_L`, `q_L`, `r_L`, and `D_L`, and weight it by the complement of `\lambda`. Maximize the total of these two weighted profits.

This objective is subject only to the forecasting incentive and participation constraints and the applicable definitions and domains. Its optimal value is `\mathcal M_F^r`. The manufacturer does not directly pay `k`; forecasting cost affects this problem through retailer incentives and participation.

### Endogenous regime comparison

`\mathcal M^r` denotes the larger available optimized manufacturer profit. When the forecasting problem has a solution, induce forecasting only if `\mathcal M_F^r` is strictly greater than `\mathcal M_N^r`. Equality selects the no-forecasting contract. If the forecasting problem has no solution, do not induce forecasting.

A time limit, numerical failure, or unresolved optimality gap does not establish that a problem has no solution. Separate feasibility and optimization status must be retained for the two problems. A regime decision requires certified optimal values or bounds sufficient to establish the specified comparison. Overlapping numerical value intervals do not justify an invented tie tolerance. If a finite attained optimum is not established, report that limitation rather than assign an artificial profit.

## No-forecasting constraints

### IC

This constraint applies only to the single contract indexed by `N`. The unconditional acceptance profit `R^r(N,N)` must be at least the retailer’s expected payoff from forecasting and then optimally accepting or rejecting that same contract.

To calculate the forecasting alternative, take the larger of `R^r(H,N)` and zero and weight it by `\lambda`. Take the larger of `R^r(L,N)` and zero and weight it by the complement of `\lambda`. Add the weighted acceptance payoffs and deduct `k` once. Requiring unconditional acceptance profit to be no smaller discourages private forecasting while preserving the retailer’s ability to reject after either signal.

### IR

This constraint applies only to the single contract indexed by `N`. Require `R^r(N,N)` to be nonnegative. It ensures that the retailer prefers accepting without forecasting to taking the zero reservation profit.

## Forecasting constraints

### IC1

In the forecasting problem, require `R^r(H,H)` to be at least `R^r(H,L)`. After observing `H`, the retailer must weakly prefer the intended high-signal contract to the low-signal contract. Forecasting cost is already sunk and is not deducted in this comparison.

### IC2

In the forecasting problem, require `R^r(L,L)` to be at least `R^r(L,H)`. After observing `L`, the retailer must weakly prefer the intended low-signal contract to the high-signal contract. Forecasting cost is already sunk and is not deducted in this comparison.

### IR1

In the forecasting problem, require `R^r(H,H)` to be nonnegative. After observing `H`, the retailer must weakly prefer accepting the intended contract to rejection. This is interim participation before any additional deduction of forecasting cost, because that cost has already been incurred.

### IR2

In the forecasting problem, require `R^r(L,L)` to be nonnegative. After observing `L`, the retailer must weakly prefer accepting the intended contract to rejection. The already-incurred forecasting cost is not deducted again.

### IC3

In the forecasting problem, form the retailer’s ex ante net forecasting payoff by weighting `R^r(H,H)` by `\lambda`, weighting `R^r(L,L)` by the complement of `\lambda`, adding the weighted profits, and deducting `k` once. Require this payoff to be at least `R^r(N,H)`.

This comparison prevents the retailer from bypassing forecasting and accepting contract `H` under unconditional demand information.

### IC4

In the forecasting problem, use the same ex ante net forecasting payoff: the probability-weighted total of `R^r(H,H)` and `R^r(L,L)`, with `k` deducted once. Require it to be at least `R^r(N,L)`.

This comparison prevents the retailer from bypassing forecasting and accepting contract `L` under unconditional demand information.

### IR3

In the forecasting problem, require the probability-weighted total of `R^r(H,H)` and `R^r(L,L)`, after deducting `k` once, to be nonnegative. The weights are `\lambda` for `H` and its complement for `L`.

This is ex ante participation: before paying for information, the retailer must weakly prefer forecasting and subsequent intended contract selection to rejecting the offer outright.

## Exact definitions and domain constraints

### Exact conditional expected-sales definitions

For each `S` labeled `H` or `L`, and every contract `C` in the applicable problem, require the expected-sales auxiliary to equal the expectation of the smaller of `q_C` and `D_S`. Equivalently, it is the area under `\bar F_S` from zero to `q_C`. This binds the auxiliary to the exact expected-sales function at the endogenous quantity.

For finite discrete demand, use every support value and its probability. At any quantity, calculate expected sales by taking the smaller of that quantity and each support value, weighting each result by its probability, and adding the results. The graph is exactly piecewise linear, with a constant right tail after the largest support value. An exact encoding can use zero, every support value, and one point one unit beyond the largest support value as knots; coincident knots are retained only once. The quantity itself remains unbounded above.

For exponential demand, the rate is strictly positive. Exact expected sales are calculated by taking one minus the exponential of the negative rate multiplied by the quantity, and dividing the result by the rate. This requires the exact nonlinear function, not a fitted or static piecewise-linear approximation.

Unconditional expected sales under `D_N` are the `\lambda`-weighted high-signal expected sales plus the low-signal expected sales weighted by its complement. No independently specified unconditional expected-sales function is permitted.

### Retailer expected-profit definitions

For every `S` labeled `H`, `L`, or `N`, and every applicable contract `C`, define `R^r(S,C)` as follows: add the retail price `p` and rebate `r_C`; multiply that combined per-unit revenue by expected sales under `D_S` at quantity `q_C`; then deduct the total transfer `t_C`.

These definitions exclude `k`. When `S` is `N`, expected sales must use the conditional mixture described above. Consequently, `R^r(N,C)` is also the probability-weighted average of `R^r(H,C)` and `R^r(L,C)`. These are exact profit definitions, not additional participation requirements; off-path or cross-contract profits may be negative.

### Exact acceptance-payoff definitions

For each `S` labeled `H` or `L`, in the no-forecasting problem only, require the acceptance-payoff auxiliary to equal the larger of `R^r(S,N)` and zero. It equals the profit from accepting whenever that profit is nonnegative and equals zero otherwise.

This exact maximum represents the retailer’s optimal post-signal acceptance decision. Merely requiring the auxiliary to exceed both candidate payoffs would not be the stated definition.

### Nonnegative quantities

For every applicable contract `C`, require `q_C` to be nonnegative and continuous. No finite quantity upper bound is supplied. This excludes negative orders without imposing an integrated-system quantity bound or an ordering between the two forecasting quantities.

### Nonnegative rebates

For every applicable contract `C`, require `r_C` to be nonnegative and continuous. No finite rebate upper bound is supplied. Rebates remain decisions in both regimes; neither `r_N` nor `r_L` is fixed to zero as a feasibility restriction.

### Nonnegative transfers

For every applicable contract `C`, require `t_C` to be nonnegative and continuous. Each chosen transfer is a finite total payment, with no supplied finite upper bound. There is no requirement that the transfer be proportional to quantity or ordered across contracts.

## Fidelity and exact-representation qualifications

The general mathematical model allows nonnegative demand laws satisfying the stated mixture and stochastic-order requirements. Finite discrete and exponential laws provide particular exact computational representations, not a restriction that all demand must belong to those classes. Discrete distributions must be normalized and validated using all atoms. Stochastic order must hold at every nonnegative threshold; for two finite discrete laws it can be checked at the union of their support points. For two exponential laws, the high-signal rate must be no greater than the low-signal rate. Mixed encodings require checking values and one-sided limits at discrete support points and the limit at infinity.

An unsupported demand law must not silently be replaced by sampling, quadrature, tail truncation, or a fitted graph. For finite discrete demand, exact piecewise-linear expected-sales graphs, exact maximum constraints, and quadratic profit relationships preserve the complete problems. Exponential demand requires an exact nonlinear representation. Any solver-version limitation must be reported rather than concealed by an approximation.

No monotonic ordering of contract quantities, rebates, or transfers is added. No upper bound tying a rebate to `p`, no linear wholesale-price restriction, and no requirement of negative low-signal profit under the single offer is imposed.

The quantities `q_N^I`, `q_H^I`, and `q_L^I`, the functions `\Gamma` and `\Delta`, and starred optimal-contract coordinates belong to analytical characterizations, not additional decision restrictions in this formulation. Those characterizations are not used to fix decisions or replace either optimization block. Ambiguous denominator grouping and unspecified inverse or zero-denominator conventions therefore receive no invented interpretation.

The transfer-function notation `T^r` has a finite nonnegative codomain but also an off-menu description using infinity. These descriptions are not reconciled by introducing an infinite transfer variable. The selected complete optimization blocks use the finite nonnegative contract coordinates described above.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `selected_regime`, `objective`, `actions`, `regimes`, `certificate`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

Both the forecasting menu and the single no-forecast contract are evaluated under incentive and participation constraints before comparing manufacturer profits.

Runtime requirements include Python 3.10+ (standard library)

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Terry A. Taylor, Wenqiang Xiao (2009). Incentives for Retailer Forecasting: Rebates vs. Returns. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.1090.1045) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## Million-variable large instances

The high and low forecast signals each have a discrete demand distribution. An offered contract sets one order quantity q across all outcomes. Its realized sale at demand D equals min(q,D). The large instances represent each of these conditional sales explicitly. Dimensions cover the chosen contract regime. The checker reconciles each sale, incentive compatibility, participation and expected profit.

```bash
python generator.py --scale large --out generated
python generator.py --solve --instance generated/large/I001/instance.json --time-limit 3600 --output generated/large/I001/solution.json
python generator.py --check --instance generated/large/I001/instance.json --solution generated/large/I001/solution.json
```

---

<a name="chinese"></a>

# Incentives for Retailer Forecasting: Rebates vs. Returns

[English](#english) · [简体中文](#chinese)

**P0471** · 仓储、物流、供应链

制造商销售返利合同设计与零售商预测决策问题

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

制造商提供销售返利合同后，零售商可自费获取私人需求信号，再选择接受或拒绝合同。制造商按实际售出的数量向零售商支付返利。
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

制造商在一个销售期内向零售商供应一种产品。市场需求外生且不确定。零售商在订货前可以付费进行预测，私下获得有利或不利的需求信号。预测有助于使产量更好地匹配需求，但制造商无法观察零售商是否进行了预测，也无法观察其获得的信号。因此，销售返利合同不仅影响信息获取，还影响零售商随后选择哪份合同。

制造商决定合同数量、按实际终端销量支付的单位返利，以及零售商接受合同后支付的总转移支付。生产在销售季开始前完成。未售库存的残值可忽略，零售商拒绝合同的保留利润标准化为零。

完整模型包含两个相互替代的优化问题。不预测问题只提供一份合同，促使零售商不预测而直接接受。不预测问题之外的另一个问题是预测问题，它提供两份合同，促使零售商先预测，再依据信号选择合同。两个问题必须分别优化，然后比较制造商的最优利润以确定最终制度，不能把两个问题的约束同时施加在同一个菜单上。

事件顺序如下：

1. 制造商提供单份合同或合同菜单。
2. 零售商决定是否预测；若预测，则私下观察预测信号。
3. 零售商选择一份合同，或者拒绝整个报价。
4. 若合同被接受，制造商按合同数量生产，并收取总转移支付。
5. 需求实现，产品销售，制造商支付销售返利。

本模型保留两个完整优化问题及其内生比较，不用解析最优合同刻画替代这些问题。退货合同、线性转移支付限制、更多信号、多产品、多期以及连续预测努力均不在模型范围内。

## 集合与索引

- `S` 表示零售商掌握的需求信息，其标签可以是 `H`、`L` 或 `N`。
- `H` 表示有利预测信号，`L` 表示不利预测信号。
- `N` 表示未使用预测时的无条件需求信息，不是第三种预测信号。
- `C` 表示所提供合同的索引。在不预测问题中，它只有标签 `N`；在预测问题中，它的标签为 `H` 和 `L`。
- `x` 是描述分布时使用的非负需求阈值。`q` 是描述数量相关函数时使用的一般非负数量，不是额外的合同决策变量。

即使某个信号的概率为零，两个条件信号及全部必要的跨合同收益仍须保留。

## 参数与需求信息

- `p` 是固定的单位零售收入。
- `c` 是每单位合同数量对应的生产成本，在需求实现之前发生。
- `k` 是预测成本。零售商预测时，该成本只从事前利润中扣除一次。在观察信号后决定是否接受合同或选择哪份合同时，它已经是沉没成本。
- `\lambda` 是信号 `H` 的概率，可以取零至一之间的任意值，包括两个端点。信号 `L` 的概率是 `\lambda` 的补概率。
- `D_H` 和 `D_L` 分别是在对应信号下的非负随机需求，其累积分布函数分别为 `F_H` 和 `F_L`。
- `D_N` 是无条件非负随机需求，其累积分布函数为 `F_N`。无条件需求分布必须由两个条件分布导出，不能独立指定。
- `F_S` 表示信息标签 `S` 对应的分布。生存函数 `\bar F_S` 在每个阈值处的值，是一减去对应累积分布函数在该处的值。
- `E` 表示按照所涉及需求随机变量的分布取期望。
- 零售商的保留利润和拒绝收益固定为零，不是可以改变的基准参数。

对每一个非负阈值 `x`，`F_N` 的值都是 `F_H` 与 `F_L` 的加权平均，高信号权重为 `\lambda`，低信号权重为其补概率。在每个这样的阈值处，`F_H` 的值不得大于 `F_L` 的值。因此，有利信号下的需求一阶随机占优于不利信号下的需求。

两个条件分布及 `k` 是双方的共同知识。只有零售商能够观察自己的预测行为和实现的信号。不要求为 `D_H` 与 `D_L` 指定联合耦合关系，也不要求二者独立。累积分布函数严格递增不是普遍限制，离散需求分布也可以使用。

标量输入 `p`、`c` 和 `k` 为有限实数，不额外施加普遍的符号限制或严格的价格成本排序。特别是，为生成方便求解的实例而选择的数值范围，不得变成一般模型的限制。即使某些解析刻画会出现未定义的除法，原始优化问题仍允许 `\lambda` 取概率区间的两个端点。

## 决策变量与定义量

对当前制度中的每个合同标签 `C`：

- `q_C` 是制造商决定的订货量和生产量。
- `r_C` 是制造商决定的、按实际终端销量支付的单位返利。
- `t_C` 是零售商接受合同后向制造商支付的总转移支付，不是单位批发价。

这些变量均为非负连续变量，未规定有限上界。不预测问题的决策为 `q_N`、`r_N` 和 `t_N`。预测问题的决策为 `q_H`、`r_H`、`t_H`、`q_L`、`r_L` 和 `t_L`。

对每个条件信息标签和每份适用合同，设置一个非负连续的期望销量辅助量，用于表示实际销量的期望。实际销量取合同数量与实现需求中的较小者。这些辅助量是合同数量的确定函数，不是固定的输入期望，也不是独立的经济决策。无条件期望销量由条件期望销量按信号概率加权得到。

`R^r(S,C)` 表示零售商在信息标签 `S` 下选择合同 `C` 时、尚未扣除预测成本的期望利润。上标 `r` 表示销售返利合同形式。这些利润辅助量为连续变量；除下文参与约束明确要求非负的情况外，允许取正值或负值。

仅在不预测问题中，分别为 `H` 和 `L` 设置非负的接受收益辅助量，表示零售商观察该信号后，在接受单份合同与拒绝合同之间所能取得的较高收益。其精确定义见下文。

## 目标与制度选择

### OBJ--N

选择 `q_N`、`r_N` 和 `t_N`，使制造商在无条件需求 `D_N` 下的期望利润最大。计算时，以转移支付 `t_N` 为收入，扣除由 `c` 与 `q_N` 相乘得到的生产成本，再扣除由 `r_N` 与数量 `q_N` 下、需求 `D_N` 对应的期望销量相乘得到的期望返利支出。

该目标仅受不预测制度的激励约束、参与约束，以及适用的定义约束和变量定义域约束限制。其最优值记为 `\mathcal M_N^r`。

### OBJ--F

选择分别由 `H` 和 `L` 索引的两份合同，使零售商预测并在观察信号后选择预定合同时，制造商的期望利润最大。

对信号 `H`，以 `t_H` 为收入，扣除由 `c` 和 `q_H` 确定的生产成本，再扣除由 `r_H` 与数量 `q_H` 下、需求 `D_H` 对应的期望销量确定的返利支出，然后用 `\lambda` 对这一利润加权。对信号 `L`，使用 `t_L`、`q_L`、`r_L` 和 `D_L` 进行相同计算，并用 `\lambda` 的补概率加权。目标是使两项加权利润之和最大。

该目标仅受预测制度的激励约束、参与约束，以及适用的定义约束和变量定义域约束限制。其最优值记为 `\mathcal M_F^r`。制造商不直接支付 `k`；预测成本通过零售商的激励和参与要求影响该问题。

### 内生制度比较

`\mathcal M^r` 表示可用制度中较高的制造商最优利润。当预测问题有解时，只有 `\mathcal M_F^r` 严格大于 `\mathcal M_N^r` 才诱导预测。两者相等时，选择不预测合同。如果预测问题无解，则不诱导预测。

达到时间限制、发生数值失败或最优性间隙尚未消除，都不能证明问题无解。必须分别保留两个问题的可行性和优化状态。制度选择应基于经过认证的最优值，或足以确定规定比较结果的有效界。数值区间重叠时，不能自行设置平局容差。如果尚未确认存在有限且能够达到的最优值，应报告这一限制，而不是人为指定制度利润。

## 不预测制度的约束

### IC

该约束只适用于标签为 `N` 的单份合同。无条件接受利润 `R^r(N,N)` 不得低于零售商先预测、再对同一合同作出最优接受或拒绝决策所得到的期望收益。

计算预测这一备选行为的收益时，先取 `R^r(H,N)` 与零中的较大者，并以 `\lambda` 加权；再取 `R^r(L,N)` 与零中的较大者，并以 `\lambda` 的补概率加权。将两项加权接受收益相加，再扣除一次 `k`。要求无条件接受利润不低于该结果，可以抑制私下预测，同时保留零售商在任一信号后拒绝合同的权利。

### IR

该约束只适用于标签为 `N` 的单份合同。要求 `R^r(N,N)` 非负，保证零售商不预测而接受合同的收益不低于零保留利润。

## 预测制度的约束

### IC1

在预测问题中，要求 `R^r(H,H)` 不低于 `R^r(H,L)`。观察到 `H` 后，零售商对预定的高信号合同的偏好不得弱于对低信号合同的偏好。预测成本已经沉没，因此不在这一比较中扣除。

### IC2

在预测问题中，要求 `R^r(L,L)` 不低于 `R^r(L,H)`。观察到 `L` 后，零售商对预定的低信号合同的偏好不得弱于对高信号合同的偏好。预测成本已经沉没，因此不在这一比较中扣除。

### IR1

在预测问题中，要求 `R^r(H,H)` 非负。观察到 `H` 后，零售商接受预定合同的收益不得低于拒绝收益。这是信号实现后的参与要求，不能再次扣除已经支付的预测成本。

### IR2

在预测问题中，要求 `R^r(L,L)` 非负。观察到 `L` 后，零售商接受预定合同的收益不得低于拒绝收益。已经发生的预测成本不再重复扣除。

### IC3

在预测问题中，先计算零售商预测的事前净收益：用 `\lambda` 对 `R^r(H,H)` 加权，用其补概率对 `R^r(L,L)` 加权，将二者相加，再扣除一次 `k`。要求这一收益不低于 `R^r(N,H)`。

该比较防止零售商跳过预测，直接在无条件需求信息下接受合同 `H`。

### IC4

在预测问题中，使用同一个预测事前净收益，即 `R^r(H,H)` 与 `R^r(L,L)` 按信号概率加权后的总额，再扣除一次 `k`。要求这一收益不低于 `R^r(N,L)`。

该比较防止零售商跳过预测，直接在无条件需求信息下接受合同 `L`。

### IR3

在预测问题中，要求 `R^r(H,H)` 与 `R^r(L,L)` 的概率加权总额在扣除一次 `k` 后仍然非负。`H` 的权重为 `\lambda`，`L` 的权重为其补概率。

这是事前参与约束：在支付信息获取成本之前，零售商选择预测并随后接受预定合同的收益，不得低于直接拒绝整个报价的收益。

## 精确定义与定义域约束

### Exact conditional expected-sales definitions

对标签为 `H` 或 `L` 的每个 `S`，以及当前问题中的每个合同 `C`，要求期望销量辅助量精确等于 `q_C` 与 `D_S` 中较小者的期望。等价地，该量是从零到 `q_C` 范围内，生存函数 `\bar F_S` 下方的面积。这一要求将辅助量绑定到内生合同数量对应的精确期望销量函数。

对于有限离散需求，必须使用全部支撑点及其概率。在任一数量处，分别取该数量与各支撑值中的较小者，按相应概率加权，然后求和。所得函数精确地分段线性，并在超过最大支撑值后保持常数。一种精确表示可把零、所有支撑值，以及比最大支撑值大一个单位的点作为节点；重合节点只保留一次。合同数量本身仍不设有限上界。

对于指数需求，分布率参数必须严格为正。精确期望销量的计算方法是：先取数量与率参数之积的负值，计算其指数函数值，再用一减去该值，最后除以率参数。必须使用精确非线性函数，不能用拟合的或静态分段线性近似替代。

`D_N` 下的无条件期望销量，是高信号期望销量按 `\lambda` 加权，再加上低信号期望销量按其补概率加权的结果。不得独立指定另一套无条件期望销量函数。

### Retailer expected-profit definitions

对标签为 `H`、`L` 或 `N` 的每个 `S`，以及每个适用合同 `C`，按以下方式定义 `R^r(S,C)`：先将零售价格 `p` 与单位返利 `r_C` 相加，再用这一单位总收入乘以数量 `q_C` 下、需求 `D_S` 对应的期望销量，最后扣除总转移支付 `t_C`。

这些定义不扣除 `k`。当 `S` 为 `N` 时，期望销量必须使用上述条件混合。因此，`R^r(N,C)` 也是 `R^r(H,C)` 与 `R^r(L,C)` 按信号概率加权的平均值。这些是精确的利润定义，不是额外的参与要求；偏离预定行为或跨合同选择产生的利润可以为负。

### Exact acceptance-payoff definitions

仅在不预测问题中，对标签为 `H` 或 `L` 的每个 `S`，要求接受收益辅助量精确等于 `R^r(S,N)` 与零中的较大者。当接受利润非负时，它取接受利润；否则取零。

这一精确最大值表示零售商观察信号后的最优接受决策。仅要求辅助量不低于两个候选收益，并不能替代规定的精确定义。

### Nonnegative quantities

对每个适用合同 `C`，要求 `q_C` 为非负连续变量，不规定有限数量上界。该要求排除负订货量，但不施加一体化系统数量上界，也不规定两份预测合同数量之间的大小顺序。

### Nonnegative rebates

对每个适用合同 `C`，要求 `r_C` 为非负连续变量，不规定有限返利上界。两个制度中的返利都保留为决策变量；不得把 `r_N` 或 `r_L` 固定为零作为可行性限制。

### Nonnegative transfers

对每个适用合同 `C`，要求 `t_C` 为非负连续变量。每个选定的转移支付都是有限的总支付额，但不规定有限上界。不要求转移支付与数量成比例，也不要求不同合同之间的转移支付具有特定大小顺序。

## 模型保真与精确表示的限制说明

一般数学模型允许满足上述混合关系和随机占优要求的非负需求分布。有限离散分布与指数分布只是具有特定精确计算表示的输入类别，并不意味着所有需求必须属于这两类。离散分布必须使用全部原子进行概率归一性与分布有效性验证。随机占优必须在所有非负阈值处成立；对两个有限离散分布，可以在双方支撑点的并集上检查。对两个指数分布，高信号分布的率参数不得大于低信号分布的率参数。混合使用两种编码时，需要检查离散支撑点处的函数值、单侧极限以及无穷远处的极限。

对于尚无支持的需求分布，不得静默地用抽样、数值积分、尾部截断或拟合函数替代。有限离散需求可以使用精确的分段线性期望销量图、精确最大值约束及二次利润关系，保留完整问题。指数需求需要精确非线性表示。若求解器版本不支持所需功能，必须报告限制，不能用近似掩盖。

不额外规定合同数量、返利或转移支付的单调顺序。不增加以 `p` 为依据的返利上界，不施加线性批发价限制，也不要求单份合同在低信号下必然产生负利润。

`q_N^I`、`q_H^I`、`q_L^I`、函数 `\Gamma` 与 `\Delta`，以及带星号的最优合同坐标，属于解析解刻画，不是本模型的额外决策限制。不用这些刻画固定决策或替代任何一个优化问题。因此，对于分母分组歧义以及未指定的逆函数或零分母约定，不作自行解释。

转移支付函数符号 `T^r` 的陪域描述为有限非负值，但菜单外的描述又使用了无穷大。本模型不通过引入无穷大转移支付变量来调和这一不一致。所保留的完整优化问题使用的，是上述有限、非负的合同坐标。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `selected_regime`, `objective`, `actions`, `regimes`, `certificate`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

在激励及参与约束下分别求解预测菜单和无预测合约，再比较制造商利润。

运行依赖包括 Python 3.10+ (standard library)

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## 论文来源

Terry A. Taylor, Wenqiang Xiao (2009). Incentives for Retailer Forecasting: Rebates vs. Returns. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.1090.1045) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## 百万变量大实例

高、低预测信号各有一组离散需求结果。每份合同的订货量 q 对所有结果共同生效，需求为 D 时，实际销量为 min(q,D)。大实例将各份合同在各需求结果下的销量显式建模。规模只统计最终选用的合同方案。验解器逐项核对销量、激励相容条件、参与条件和期望利润。

```bash
python generator.py --scale large --out generated
python generator.py --solve --instance generated/large/I001/instance.json --time-limit 3600 --output generated/large/I001/solution.json
python generator.py --check --instance generated/large/I001/instance.json --solution generated/large/I001/solution.json
```
