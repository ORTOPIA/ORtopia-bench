<a name="english"></a>

# Provision of Incentives for Information Acquisition: Forecast-Based Contracts vs. Menus of Linear Contracts

[English](#english) · [简体中文](#chinese)

**P0472** · Finance and Business

Producer Contract-Menu Design and Seller Information-Acquisition Decisions

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The producer first offers a commission contract menu. The seller chooses how precisely to acquire information and reports it. Initial production and sales effort precede demand realization, after which emergency production can cover a shortfall.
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

## Scenario and background

A risk-neutral producer delegates selling to a risk-neutral seller who also has access to customers and can acquire market information. Better information helps the producer plan initial production, while selling effort increases demand. Both activities are costly to the seller, and neither effort nor the seller's private signal is observable to the producer.

The producer offers a menu of linear compensation contracts before information acquisition. Each contract specifies a commission on realized sales and a fixed transfer. After accepting the menu, the seller chooses information precision, observes a private signal, and selects a contract by reporting a posterior mean. The producer then chooses initial production. Subsequently, the seller exerts sales effort, demand is realized, excess demand is met through emergency production or leftover inventory is salvaged, and compensation is paid. Rejection ends the relationship. After acceptance, the seller cannot renege, regardless of the signal received.

The selected formulation is the complete global P2 with functional menus and induced seller decisions. Production and the seller's effort response are optimized analytically, but global reporting and information-acquisition incentives remain part of the model.

## Sets, domains, and indices

- `\mathbb{R}` is the domain of actual posterior means `\mu_{ps}` and reported posterior means `\widehat{\mu}_{ps}`. Both range over the entire real line. There is no truncation, report grid, or finite menu cardinality.
- `\sigma` and the alternative information choice `\sigma'` range over real values strictly greater than zero and no greater than one. Zero is excluded and one is included. No positive numerical lower bound replaces the open endpoint.
- `I` denotes the producer's information at the production stage under truthful reporting. It contains `\mu_{ps}` and `\sigma`. It is an information collection, not an allocation index set or an additional constraint.
- The subscript ps in `\mu_{ps}` and `\sigma_{ps}^2` denotes posterior quantities, not an index over components.
- There are no finite abstract index sets. Menu values are indexed by real reports, and reporting incentive comparisons cover every pair of real actual types and reports.

## Parameters and fixed functions

### Demand and uncertainty parameters

- `\mu_\theta` is the finite real prior mean of market conditions. It is also the ex ante mean of the posterior mean at every admissible information choice. No sign restriction is imposed.
- `\sigma_\theta^2` is the finite, nonnegative prior market-condition variance. Strict positivity is not universally imposed.
- `\sigma_\varepsilon^2` is the finite, nonnegative variance of independent demand noise. Zero is permitted.

### Operations parameters

- `c` is the initial-production unit cost.
- `c'` is the emergency-production unit cost.
- `v` is the unit salvage value.

These three parameters are finite real scalars. The salvage value must be strictly below the initial-production cost, which must be strictly below the emergency-production cost. The emergency-production cost must be strictly below the sales price, which is one plus `c`. This normalizes the sales margin to one. No separate nonnegativity requirement is imposed on these cost primitives.

- `\phi(\cdot)` is the standard normal density.
- `\Phi^{-1}(\cdot)` is the inverse standard normal cumulative distribution function.
- `\rho` is a derived operations mismatch-cost coefficient. To obtain it, divide the difference between `c'` and `c` by the difference between `c'` and `v`, evaluate `\Phi^{-1}(\cdot)` at that ratio, evaluate `\phi(\cdot)` at the resulting quantile, and multiply that density value by the difference between `c'` and `v`. The strict cost ordering puts the ratio strictly between zero and one and makes `\rho` strictly positive. It is not an independent input, and the quantile argument must not be clipped.

### Effort costs and reservation income

- `\Gamma(\cdot)` is the fixed information-acquisition cost function on the information-choice domain. It is nonnegative, is zero at one, has a strictly negative first derivative, and has a strictly positive second derivative throughout the printed domain, including its stated endpoint interpretation. Its general functional form remains abstract.
- `k` is an optional finite, strictly positive coefficient for a reciprocal information-cost family. In that family, evaluate `\Gamma(\cdot)` by taking the reciprocal of the information choice, subtracting one, and multiplying by `k`. This is an optional choice of input function, not a restriction on general P2 or a replacement formulation.
- `V(a)` is the fixed sales-effort cost: one half of the square of `a`. Its coefficient is not adjustable.
- The seller's reservation expected net income is normalized to zero. This is an ex ante reservation value, not a lower bound on each realized type's profit.

## Decision variables and dependent quantities

### Producer decision variables

- `\alpha(\cdot)` is the commission function. The producer chooses a finite, real, nonnegative commission at every real report. No finite parameterization or pointwise upper bound is specified.
- `\beta(\cdot)` is the fixed-transfer function. The producer chooses a signed real transfer at every real report. There is no sign restriction, limited-liability condition, or finite parameterization.

These two functions constitute the contract menu and are the producer's only maximization variables in P2.

### Seller decision variables

- `\sigma` is the seller's information choice before observing the signal. It is induced by IC2 and is not an independently optimized producer variable.
- `\sigma'` is the dummy alternative choice in the nested global information maximization. It has the same domain as `\sigma` and is not an additional leader variable.
- `\widehat{\mu}_{ps}` is the seller's report after observing the actual type `\mu_{ps}`. Every real report is available for every real type.
- `a` is the seller's nonnegative sales effort after contract selection. It has no finite upper bound. Its optimal value can be substituted analytically.

### Random and derived quantities

`\theta` is the market condition, `\varepsilon` is demand noise, `\eta` is signal noise, `s` is the private signal, and `x` is realized demand. They are not independently chosen producer variables or fixed sampled input values. The seller may select the signal-noise scale `\sigma_\eta`, or equivalently the information choice `\sigma`, subject to the boundary qualifications below.

`\mu_{ps}` and `\sigma_{ps}^2` are the posterior mean and variance. `w(x,\mu_{ps})` denotes compensation indexed by demand and the reported posterior mean. `\pi(\mu_{ps},\widehat{\mu}_{ps})` denotes optimized seller profit for an actual type and a selected report; `\pi(\mu_{ps})` denotes truthful profit; and `\widehat{\pi}(\sigma)` denotes ex ante expected net seller profit. These are dependent quantities, not independent input parameters. `\Pi` denotes the producer's objective value.

## Demand, signal, and posterior definitions

The market condition `\theta` is normally distributed with mean `\mu_\theta` and variance `\sigma_\theta^2`. Demand noise `\varepsilon` is normally distributed with zero mean and variance `\sigma_\varepsilon^2`, independently of `\theta`. Demand `x` is obtained by adding `\theta`, `a`, and `\varepsilon`. Demand is not truncated at zero.

Signal noise `\eta` is normally distributed with zero mean and variance `\sigma_\eta^2`, independently of both `\theta` and `\varepsilon`. The signal `s` is obtained by adding `\theta` and `\eta`. A larger `\sigma_\eta` means less informative market information.

The square of `\sigma` is defined as the ratio of `\sigma_\eta^2` to the sum of `\sigma_\eta^2` and `\sigma_\theta^2`. Conditional on `s`, the market condition is normal with mean `\mu_{ps}` and variance `\sigma_{ps}^2`. The posterior mean is the weighted average of `\mu_\theta` and `s`, with the square of `\sigma` as the prior-mean weight and one minus that square as the signal weight. The posterior variance is `\sigma_\theta^2` multiplied by the square of `\sigma`.

Before observing the signal, `\mu_{ps}` is normal with mean `\mu_\theta` and variance obtained by multiplying `\sigma_\theta^2` by one minus the square of `\sigma`. This directly stated distribution governs P2 expectations. When its variance is zero, an expectation is evaluated at `\mu_\theta`, rather than against a density with a zero denominator.

Conditional on `\mu_{ps}` and effort `a`, demand is normal. Its mean is the sum of `\mu_{ps}` and `a`; its variance is the sum of `\sigma_\varepsilon^2` and the product of `\sigma_\theta^2` with the square of `\sigma`.

Zero information-choice value is described as revealing the exact market condition but is excluded. As `\sigma` approaches one, the posterior approaches the prior and the signal contains no useful information; one remains admissible. No additional finite-signal construction at one or zero-denominator convention for degenerate signal-variance ratios is imposed. Allowing zero prior variance does not by itself resolve those signal-level issues.

## Compensation definition

For every real report and realized demand `x`, compensation `w(x,\mu_{ps})` is calculated by multiplying `x` by the commission at the reported posterior mean and adding the fixed transfer at that report. When the seller reports `\widehat{\mu}_{ps}`, both `\alpha(\cdot)` and `\beta(\cdot)` are evaluated at that report. Compensation itself has no sign restriction.

For actual type `\mu_{ps}` and effort `a`, expected compensation uses the same reported commission and transfer, with realized demand replaced by the sum of the actual posterior mean and effort. Reporting does not change the actual conditional demand mean except through the seller's ensuing effort choice.

## Objective

The producer chooses `\alpha(\cdot)` and `\beta(\cdot)` to maximize `\Pi`. Evaluate the objective at the seller-induced `\sigma`, using the corresponding posterior-mean distribution over `\mathbb{R}`.

First take the expectation of the actual posterior mean plus the truthful commission. From this amount subtract the expectation of one half of the squared truthful commission, the information-acquisition cost `\Gamma(\sigma)`, the optimized operations mismatch cost, and the seller's ex ante net profit `\widehat{\pi}(\sigma)`.

The optimized operations mismatch cost is `\rho` multiplied by the square root of the conditional demand variance. That variance is obtained by adding `\sigma_\varepsilon^2` to `\sigma_\theta^2` multiplied by the square of `\sigma`. The first expectation represents normalized expected sales revenue, the second represents induced sales-effort cost, and the remaining deductions account for information acquisition, production mismatch, and the income retained by the seller. The fixed-transfer function affects the objective through seller profits and induced behavior, even though it is not displayed as a separate deduction.

## Constraints and defining relationships

### IC1

For every actual `\mu_{ps}` in `\mathbb{R}` and every report `\widehat{\mu}_{ps}` in `\mathbb{R}`, truthful optimized profit `\pi(\mu_{ps})` must be at least as large as deviation profit `\pi(\mu_{ps},\widehat{\mu}_{ps})`. Both profits incorporate optimal subsequent sales effort. This is global reporting incentive compatibility, not a local or first-order condition. It continues to cover all real types and reports when the actual type distribution is degenerate.

### IC2

With `\alpha(\cdot)` and `\beta(\cdot)` held fixed, `\sigma` is specified as the argmax of `\widehat{\pi}(\sigma')` over every strictly positive `\sigma'` no greater than one. Each alternative changes both the posterior-mean distribution used in the expectation and the acquisition cost. This is one global information-acquisition condition and determines the information choice entering the producer's objective.

The printed equality-to-argmax convention is retained. No uniqueness assumption, first-order replacement, or rule for selecting among multiple maximizers is added. In particular, the producer is not granted the right to select a favorable seller maximizer.

### IR

At the induced `\sigma`, `\widehat{\pi}(\sigma)` must be at least zero. This ensures participation before information acquisition. It does not require nonnegative profit for every realized posterior mean and does not impose interim participation or post-acceptance reneging rights.

### Commission domain

For every `\mu_{ps}` in `\mathbb{R}`, `\alpha(\mu_{ps})` must be nonnegative. The same pointwise restriction applies when the function is evaluated at any report `\widehat{\mu}_{ps}`. There is no upper bound. This ensures a nondecreasing linear compensation schedule and makes the unconstrained quadratic effort optimum feasible under nonnegative effort.

### Optimized seller profit definition

For every actual `\mu_{ps}` and report `\widehat{\mu}_{ps}` in `\mathbb{R}`, define `\pi(\mu_{ps},\widehat{\mu}_{ps})` by maximizing over all nonnegative `a`. The maximized quantity is the reported commission multiplied by the sum of the actual posterior mean and effort, plus the reported fixed transfer, less one half of squared effort. The already-incurred information-acquisition cost is excluded.

The quadratic effort problem is strictly concave and has a unique maximizer: `a` takes the value of `\alpha(\widehat{\mu}_{ps})`. Consequently, optimized profit is calculated by multiplying the reported commission by the actual posterior mean, adding one half of the square of that commission, and adding the reported fixed transfer. This is an exact dependent-profit definition, not an extra producer restriction.

### Truthful seller profit definition

For every `\mu_{ps}` in `\mathbb{R}`, `\pi(\mu_{ps})` is the optimized seller profit when the report is the actual posterior mean. Calculate it by adding half of `\alpha(\mu_{ps})` to `\mu_{ps}`, multiplying the resulting amount by `\alpha(\mu_{ps})`, and adding `\beta(\mu_{ps})`. This excludes sunk information cost and need not be nonnegative for each type.

### Truthful effort identity

For every `\mu_{ps}` in `\mathbb{R}`, truthful effort `a(\mu_{ps})` takes the value of `\alpha(\mu_{ps})`. This is the derived seller best response, not an independently chosen producer effort or an additional restriction on a new producer variable.

### Ex ante seller profit definition

For every admissible `\sigma`, `\widehat{\pi}(\sigma)` is calculated by taking the expectation of `\pi(\mu_{ps})` under the precision-dependent posterior-mean distribution and subtracting `\Gamma(\sigma)`. The distribution has mean `\mu_\theta` and variance obtained by multiplying `\sigma_\theta^2` by one minus the square of `\sigma`.

Apply the identical procedure at every alternative `\sigma'` when evaluating IC2, holding the menu fixed. If posterior-mean variance is zero, evaluate truthful profit at `\mu_\theta`. This definition measures expected seller income net of both optimally incurred selling cost and information-acquisition cost.

## Operations and the eliminated production decision

`q` denotes initial production in the underlying operations calculation. For an inventory imbalance `z`, `L(z)` charges the difference between `c` and `v` on the positive part of `z`, and the difference between `c'` and `c` on the positive part of its negative. Add these two charges to obtain mismatch loss. The producer's profit before seller compensation is demand `x` less this loss evaluated at initial production minus demand.

For a signal `s` and signal-contingent effort `a(s)`, conditional demand has mean equal to the posterior mean plus that effort and the same conditional variance described above. Optimized production `q(s)` is this conditional mean plus the conditional standard deviation multiplied by the standard normal quantile used in defining `\rho`. Its conditional expected mismatch loss is the conditional standard deviation multiplied by `\rho`.

Under truthful reporting, `I` contains the posterior mean and the precision inferred from seller optimization, and effort follows the truthful effort identity. The same optimized mismatch cost therefore enters P2. Production has already been eliminated: there is no additional production optimization, nonnegativity restriction on `q`, or inventory constraint on the menu.

## Formulation scope and unresolved implementation issues

This is an infinite-dimensional functional optimization with global reporting comparisons and a nested global information choice. No finite menu representation, truncated type space, quadrature replacement, sampled incentive constraints, or first-order relaxation is part of the formulation.

A complete admissible function space, general measurability and integrability requirements, conditions ensuring attainment of the information maximum, and outcome selection when maximizers are multiple remain unspecified. They must not be supplied as invented constraints. An exact finite-dimensional Gurobi representation is therefore not established. The directly stated degenerate posterior-mean expectation rule does not resolve the separate signal-level boundary issues.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `mathematical_model_sha256`, `status`, `parameters`, `actions`, `objective`, `certificate`, `page_18`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The P2 menu optimizes truthful reports, acquisition precision and seller effort. Each input also includes a shard of the paper’s 675 parameter settings.

Runtime requirements include Python 3.10+ (standard library)

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Fangruo Chen, Guoming Lai, Wenqiang Xiao (2016). Provision of Incentives for Information Acquisition: Forecast-Based Contracts vs. Menus of Linear Contracts. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2015.2193) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## Large instances · continuous commissions and rents

P2 offers a menu of commissions and salaries to one seller with a continuous private posterior report. Each large case publishes a complete continuous piecewise-linear commission contract. Its N market-report bands span [h,h+S], where h is the clipping threshold of the optimal contract and S is the prior standard deviation. Each endpoint commission is a contract coordinate; rent at each endpoint is a state linked by the integral of the same schedule. Inside each band the commission interpolates linearly and the rent is its exact integral. The inactive left tail is flat, and the final slope extends across the right tail. The source optimum α(r)=b(r−h)₊ belongs exactly to this contract class. The native sparse system imposes the original optimality condition at each knot and the rent envelope between adjacent knots. All real type reports and possible acquisition choices continue to satisfy global IC1, IC2 and participation under the original independent proof. Counts refer only to the primary contract. The separate historical 675-parameter study does not contribute variables.

Each positive report knot has its own selectable commission. Rates interpolate linearly between adjacent knots. Rent follows by integrating the common schedule, and the original certificate verifies incentives and participation over the continuous report domain. The direct decision counts for I001, I002 and I003 are at least 1,000,118, 1,000,227 and 1,000,336, respectively.

---

<a name="chinese"></a>

# Provision of Incentives for Information Acquisition: Forecast-Based Contracts vs. Menus of Linear Contracts

[English](#english) · [简体中文](#chinese)

**P0472** · 金融与商业

生产商合同菜单设计与销售商信息获取决策问题

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

生产商事先提供佣金合同菜单，销售商决定获取信息的精度并报告信号。生产商随后安排初始生产，销售商投入销售努力，实际需求揭晓后可通过应急生产补足。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 3 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 3 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 3 页](assets/mathematical_model_zh/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景与模型范围

## 场景与背景

风险中性的生产商将销售工作委托给风险中性的销售商。销售商接近终端客户，既可以获取市场信息，也可以通过销售努力提高需求。更准确的信息有助于生产商安排初始生产，但信息获取和销售努力都会使销售商承担成本。生产商无法观察这两类努力，也无法观察销售商获得的私人信号。

生产商在信息获取之前提供线性报酬合同菜单，每份合同包含按实际销量支付的佣金和固定转移支付。销售商接受菜单后，先选择信息精度，再观察私人信号，并通过报告后验均值选择合同。随后，生产商决定初始产量，销售商投入销售努力，需求实现，生产商通过应急生产满足超额需求或对剩余库存进行残值处理，最后支付报酬。销售商拒绝菜单则关系终止；接受后，无论收到何种信号，都不能退出。

这里采用的完整模型是包含函数型菜单和销售商内生决策的全局 P2。生产决策和销售努力反应已经通过解析优化处理，但全局报告激励和全局信息获取激励仍完整保留。

## 集合、定义域与索引

- `\mathbb{R}` 是真实后验均值 `\mu_{ps}` 和报告后验均值 `\widehat{\mu}_{ps}` 的定义域，两者均覆盖整个实数轴。模型没有截断正态分布尾部，没有报告网格，也没有规定菜单只能包含有限份合同。
- `\sigma` 及备选信息选择 `\sigma'` 均取严格大于零且不超过一的实数。零不属于定义域，一属于定义域。不得用一个正的数值下界替代开放端点。
- `I` 表示如实报告时生产商在生产阶段掌握的信息，包含 `\mu_{ps}` 和 `\sigma`。它是信息集合，不是配置问题的索引集，也不是额外约束。
- `\mu_{ps}` 和 `\sigma_{ps}^2` 中的下标 ps 表示后验，不是分量索引。
- 模型没有有限的抽象索引集。菜单按实数报告取值，报告激励比较覆盖每一对实数真实类型和实数报告。

## 参数与固定函数

### 需求与不确定性参数

- `\mu_\theta` 是市场状况的先验均值，为有限实数。对于每个允许的信息选择，它也是后验均值在事前的期望。模型不限制其符号。
- `\sigma_\theta^2` 是市场状况的先验方差，为有限非负数。模型没有普遍要求它严格为正。
- `\sigma_\varepsilon^2` 是独立需求噪声的方差，为有限非负数，可以为零。

### 运营参数

- `c` 是初始生产的单位成本。
- `c'` 是应急生产的单位成本。
- `v` 是单位残值。

这三个参数均为有限实数。单位残值必须严格低于初始生产单位成本，初始生产单位成本必须严格低于应急生产单位成本，而应急生产单位成本必须严格低于销售价格。销售价格设为一加 `c`，因此单位销售利润率归一化为一。模型没有对这些成本参数另加非负限制。

- `\phi(\cdot)` 是标准正态密度函数。
- `\Phi^{-1}(\cdot)` 是标准正态累积分布函数的反函数。
- `\rho` 是由运营参数推导出的供需失配成本系数。计算时，先用 `c'` 与 `c` 的差除以 `c'` 与 `v` 的差，再对所得比值应用 `\Phi^{-1}(\cdot)`，对得到的分位数应用 `\phi(\cdot)`，最后将该密度值乘以 `c'` 与 `v` 的差。严格成本顺序保证分位数的输入严格位于零和一之间，并保证 `\rho` 严格为正。它不是独立输入，不得对分位数输入进行端点裁剪。

### 努力成本与保留收入

- `\Gamma(\cdot)` 是固定的信息获取成本函数，定义在信息选择的完整定义域上。它非负，在一处取零，在给定定义域上具有严格为负的一阶导数和严格为正的二阶导数，并保留给定的端点解释。一般模型不指定其具体函数形式。
- `k` 是可选倒数型信息成本函数中的有限严格正系数。在该函数族中，先取信息选择的倒数，减去一，再乘以 `k`，即可得到 `\Gamma(\cdot)` 的值。这只是可选的输入函数族，不是一般 P2 的附加限制，也不是替代模型。
- `V(a)` 是固定销售努力成本，其数值为 `a` 的平方的一半。该系数不可调节。
- 销售商的保留预期净收入归一化为零。这是事前保留收入，不是每个实现类型的利润下界。

## 决策变量与依赖量

### 生产商决策变量

- `\alpha(\cdot)` 是佣金函数。生产商为每个实数报告选择一个有限、非负的实数佣金。模型没有指定有限参数化方式，也没有规定逐点上界。
- `\beta(\cdot)` 是固定转移支付函数。生产商为每个实数报告选择一个可正可负的实数转移支付。没有符号限制、有限责任条件或有限参数化方式。

这两个函数共同组成合同菜单，也是 P2 中生产商仅有的最大化决策变量。

### 销售商决策变量

- `\sigma` 是销售商在观察信号之前作出的信息选择，由 IC2 内生确定，不是生产商可以独立优化的变量。
- `\sigma'` 是嵌套全局信息优化中的备选决策符号，与 `\sigma` 具有相同定义域，不是额外的上层变量。
- `\widehat{\mu}_{ps}` 是销售商观察真实类型 `\mu_{ps}` 后提交的报告。每个真实类型都可以选择任意实数报告。
- `a` 是合同选定之后的非负销售努力，没有有限上界。其最优值可以通过解析方式代入。

### 随机量与推导量

`\theta` 表示市场状况，`\varepsilon` 表示需求噪声，`\eta` 表示信号噪声，`s` 表示私人信号，`x` 表示实际需求。它们不是生产商独立选择的变量，也不是预先抽样后固定的输入值。销售商可以选择信号噪声尺度 `\sigma_\eta`，或等价地选择信息变量 `\sigma`，但须保留下文说明的边界问题。

`\mu_{ps}` 和 `\sigma_{ps}^2` 分别是后验均值和后验方差。`w(x,\mu_{ps})` 表示按需求和报告后验均值确定的报酬。`\pi(\mu_{ps},\widehat{\mu}_{ps})` 表示给定真实类型和所选报告时的最优销售商利润，`\pi(\mu_{ps})` 表示如实报告利润，`\widehat{\pi}(\sigma)` 表示销售商的事前预期净利润。这些都是依赖于决策的量，不是独立输入参数。`\Pi` 表示生产商目标值。

## 需求、信号与后验定义

市场状况 `\theta` 服从正态分布，均值为 `\mu_\theta`，方差为 `\sigma_\theta^2`。需求噪声 `\varepsilon` 服从均值为零、方差为 `\sigma_\varepsilon^2` 的正态分布，并与 `\theta` 独立。需求 `x` 由 `\theta`、`a` 和 `\varepsilon` 相加得到。需求不在零处截断。

信号噪声 `\eta` 服从均值为零、方差为 `\sigma_\eta^2` 的正态分布，并与 `\theta` 和 `\varepsilon` 均独立。私人信号 `s` 由 `\theta` 与 `\eta` 相加得到。`\sigma_\eta` 越大，市场信息越不准确。

`\sigma` 的平方定义为 `\sigma_\eta^2` 占 `\sigma_\eta^2` 与 `\sigma_\theta^2` 之和的比例。给定 `s` 后，市场状况服从均值为 `\mu_{ps}`、方差为 `\sigma_{ps}^2` 的正态分布。后验均值是 `\mu_\theta` 与 `s` 的加权平均，其中先验均值的权重为 `\sigma` 的平方，信号的权重为一减去该平方。后验方差为 `\sigma_\theta^2` 乘以 `\sigma` 的平方。

在观察信号之前，`\mu_{ps}` 服从正态分布，其均值为 `\mu_\theta`，方差为 `\sigma_\theta^2` 乘以一减去 `\sigma` 的平方所得的数值。P2 中的期望直接使用这一分布。当该方差为零时，期望通过在 `\mu_\theta` 处取值计算，而不是使用含零分母的密度积分。

给定 `\mu_{ps}` 和销售努力 `a`，需求服从正态分布。其均值为 `\mu_{ps}` 与 `a` 之和；其方差为 `\sigma_\varepsilon^2` 加上 `\sigma_\theta^2` 与 `\sigma` 平方的乘积。

信息选择为零被描述为完全揭示市场状况，但零不在允许的定义域内。随着 `\sigma` 趋近一，后验趋近先验，信号不再包含有用信息；一仍是允许的选择。模型没有额外构造取值为一时的有限噪声信号，也没有为退化信号方差比值指定零分母约定。允许先验方差为零并不自动解决这些信号层面的问题。

## 报酬定义

对于每个实数报告和实际需求 `x`，报酬 `w(x,\mu_{ps})` 的计算方式是：将 `x` 乘以该报告后验均值对应的佣金，再加上该报告对应的固定转移支付。当销售商报告 `\widehat{\mu}_{ps}` 时，`\alpha(\cdot)` 和 `\beta(\cdot)` 都在该报告处取值。报酬本身没有符号限制。

给定真实类型 `\mu_{ps}` 和努力 `a`，预期报酬仍使用所报告合同的佣金和转移支付，但将实际需求替换为真实后验均值与努力之和。除通过后续努力选择产生影响之外，报告不会改变真实条件需求的均值。

## 目标函数

生产商选择 `\alpha(\cdot)` 和 `\beta(\cdot)`，使 `\Pi` 最大。目标在销售商内生选择的 `\sigma` 处计算，并使用该信息选择对应、定义在 `\mathbb{R}` 上的后验均值分布。

首先，计算真实后验均值与如实报告佣金之和的期望。然后依次扣除如实报告佣金平方的一半的期望、信息获取成本 `\Gamma(\sigma)`、最优运营失配成本，以及销售商的事前净利润 `\widehat{\pi}(\sigma)`。

最优运营失配成本为 `\rho` 乘以条件需求方差的平方根。该方差由 `\sigma_\varepsilon^2` 加上 `\sigma_\theta^2` 与 `\sigma` 平方的乘积得到。第一个期望表示归一化后的预期销售收益，第二个期望表示内生销售努力的成本，其余扣减分别对应信息获取、供需失配和销售商保留的收入。固定转移支付函数虽然没有作为单独的扣减项出现，但会通过销售商利润及其内生行为影响目标。

## 约束与定义关系

### IC1

对于 `\mathbb{R}` 中每个真实 `\mu_{ps}` 和每个报告 `\widehat{\mu}_{ps}`，如实报告的最优利润 `\pi(\mu_{ps})` 必须不低于偏离报告的利润 `\pi(\mu_{ps},\widehat{\mu}_{ps})`。两种利润都包含后续销售努力的最优选择。这是全局报告激励相容条件，不是局部条件或一阶条件。即使真实类型分布退化，也必须对所有实数类型和报告保留该条件。

### IC2

保持 `\alpha(\cdot)` 和 `\beta(\cdot)` 不变，`\sigma` 按给定约定取为 `\widehat{\pi}(\sigma')` 在全部严格大于零且不超过一的 `\sigma'` 上的 argmax。每个备选信息选择都会改变用于计算期望的后验均值分布，也会改变信息获取成本。这是一个全局信息获取条件，决定生产商目标中使用的信息选择。

保留原有的“等于 argmax”约定，不增加唯一性假设，不用一阶条件替代，也不补充多个最大化选择之间的取舍规则。尤其不能默认赋予生产商选择对自己最有利的销售商最优解的权利。

### IR

在内生选择的 `\sigma` 处，`\widehat{\pi}(\sigma)` 必须不低于零。这保证销售商在信息获取之前愿意参与，但不要求每个实现后验均值下的利润都非负，也不引入中期参与条件或接受合同之后的退出权。

### Commission domain

对于 `\mathbb{R}` 中每个 `\mu_{ps}`，`\alpha(\mu_{ps})` 必须非负。同一逐点限制也适用于函数在任意报告 `\widehat{\mu}_{ps}` 处的取值。佣金没有上界。该条件保证线性报酬随销量不下降，并保证无约束二次努力问题的最优值满足努力非负要求。

### Optimized seller profit definition

对于 `\mathbb{R}` 中每个真实 `\mu_{ps}` 和报告 `\widehat{\mu}_{ps}`，通过在所有非负 `a` 上最大化来定义 `\pi(\mu_{ps},\widehat{\mu}_{ps})`。被最大化的收入是所报告佣金乘以真实后验均值与努力之和，再加上所报告固定转移支付，最后减去努力平方的一半。已经发生的信息获取成本不包含在内。

该二次努力问题严格凹，具有唯一最优努力，即 `a` 取 `\alpha(\widehat{\mu}_{ps})` 的值。因此，最优利润也可以按以下方式计算：将所报告佣金乘以真实后验均值，加上该佣金平方的一半，再加上所报告固定转移支付。这是精确的依赖利润定义，不是对生产商增加的限制。

### Truthful seller profit definition

对于 `\mathbb{R}` 中每个 `\mu_{ps}`，`\pi(\mu_{ps})` 是报告真实后验均值时的最优销售商利润。计算时，先将 `\alpha(\mu_{ps})` 的一半加到 `\mu_{ps}` 上，再将结果乘以 `\alpha(\mu_{ps})`，最后加上 `\beta(\mu_{ps})`。该利润不包含沉没的信息获取成本，也不要求对每个类型都非负。

### Truthful effort identity

对于 `\mathbb{R}` 中每个 `\mu_{ps}`，如实报告时的努力 `a(\mu_{ps})` 取 `\alpha(\mu_{ps})` 的值。这是推导得到的销售商最优反应，不是生产商独立选择的努力，也不是对某个新增生产商变量施加的约束。

### Ex ante seller profit definition

对于每个允许的 `\sigma`，先按照该信息选择对应的后验均值分布计算 `\pi(\mu_{ps})` 的期望，再扣除 `\Gamma(\sigma)`，得到 `\widehat{\pi}(\sigma)`。该分布的均值为 `\mu_\theta`，方差为 `\sigma_\theta^2` 乘以一减去 `\sigma` 的平方所得的数值。

在 IC2 中评估每个备选 `\sigma'` 时，保持菜单不变，并使用完全相同的计算规则。如果后验均值方差为零，则在 `\mu_\theta` 处计算如实报告利润。该定义衡量扣除最优销售努力成本和信息获取成本后的销售商预期净收入。

## 运营成本与已消去的生产决策

`q` 表示基础运营计算中的初始产量。对于库存偏差 `z`，`L(z)` 对 `z` 的正部按 `c` 与 `v` 的差计费，对 `z` 相反数的正部按 `c'` 与 `c` 的差计费，两项相加即为失配损失。支付销售商报酬之前，生产商的利润是需求 `x` 减去以初始产量与需求之差为输入的失配损失。

给定信号 `s` 和随信号变化的努力 `a(s)`，条件需求均值为后验均值与该努力之和，条件方差与前述定义相同。最优产量 `q(s)` 为该条件均值加上条件标准差与定义 `\rho` 时所用标准正态分位数的乘积。对应的条件预期失配损失为条件标准差乘以 `\rho`。

在如实报告下，`I` 包含后验均值，以及由销售商最优化推断的信息精度，销售努力满足如实报告努力恒等关系。因此，相同的最优失配成本进入 P2。生产决策已经消去，不再增加生产优化问题，不对 `q` 另加非负限制，也不对菜单增加库存约束。

## 模型范围与尚未解决的实现问题

这是一个无限维函数优化模型，包含全局报告比较和嵌套全局信息选择。有限菜单表示、类型空间截断、数值求积替代、抽样激励约束和一阶松弛都不是本模型的一部分。

完整的可行函数空间、一般可测性和可积性要求、信息最大值取得的条件，以及多个最大化选择下的结果选取规则均未明确给出，不得将自行补充的条件作为模型约束。因此，尚未建立精确的有限维 Gurobi 表示。直接给定的退化后验均值期望规则，也不能解决信号层面独立存在的边界问题。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `mathematical_model_sha256`, `status`, `parameters`, `actions`, `objective`, `certificate`, `page_18`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

按 P2 核验如实报告、信息精度、销售努力及菜单收益；十个输入另共同覆盖论文的 675 组参数。

运行依赖包括 Python 3.10+ (standard library)

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## 论文来源

Fangruo Chen, Guoming Lai, Wenqiang Xiao (2016). Provision of Incentives for Information Acquisition: Forecast-Based Contracts vs. Menus of Linear Contracts. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2015.2193) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## 大实例 · 原合同的连续佣金和租金

P2 向一个掌握连续私有后验报告的销售者提供佣金与薪资菜单。大例发布完整的分段线性连续佣金合同。N 个报告区间覆盖 [h,h+S]，其中 h 为最优合同的截断阈值，S 为先验标准差。区间端点佣金是真实的合同坐标，端点信息租金由同一菜单的积分逐段关联。区间内部对佣金作线性插值，租金取其精确积分。低端非激活区域佣金为零，高端沿最后一段斜率延伸。原最优策略 α(r)=b(r−h)₊ 恰能由这一合同族精确表达。原生稀疏系统逐个施加最优佣金条件及相邻端点之间的租金包络；原独立证明继续在整条实数轴上认证所有报告、信息获取偏离与参与约束。变量仅统计主合同，另附的原历史 675 参数实验不计入规模。

每个正报告端点可以选择不同的佣金，在相邻端点间线性插值。相同佣金函数积分得到租金，连续范围内的激励和参与条件由原模型证书验证。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,000,118、1,000,227、1,000,336 个。


## 实证校准实例

[真实数据来源、模型输入、解与独立验证](empirical_data/empirical_01/README.md)
