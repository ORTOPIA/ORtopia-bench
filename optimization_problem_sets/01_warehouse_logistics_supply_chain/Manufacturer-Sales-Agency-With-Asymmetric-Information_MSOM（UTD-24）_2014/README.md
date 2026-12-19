<a name="english"></a>

# The Impact of the Manufacturer-Hired Sales Agent on a Supply Chain with Information Asymmetry

[English](#english) · [简体中文](#chinese)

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

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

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

---

<a name="chinese"></a>

# The Impact of the Manufacturer-Hired Sales Agent on a Supply Chain with Information Asymmetry

[English](#english) · [简体中文](#chinese)

**P0474** · 仓储、物流、供应链

固定批发价格下的销售代理合同菜单设计问题

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

代理与零售商共享制造商无法观察的市场信号。代理选约并开展促销后，零售商按固定批发价订货，制造商按照订货量计算代理佣金。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 4 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 4 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 4 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 4 页](assets/mathematical_model_zh/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景与模型范围

## 场景与模型范围

制造商在单个销售期内向零售商供应一种产品，并聘请销售代理促进消费者需求。代理主要在零售端开展销售或营销活动，通过努力提高需求。零售商决定订货量，制造商设计代理的报酬合同菜单。批发价格是给定参数。

零售商与代理先观察到同一个私人市场信号，随后制造商提供合同菜单。制造商无法观察该信号。代理选择合同或拒绝参与，然后付出努力；零售商观察努力后订货；制造商向代理支付报酬并交付产品，最后消费者需求实现。零售商能够观察代理的努力，但制造商无法将努力写入可执行合同。代理报酬取决于零售商的订货量，而不是实际消费者需求。未售出产品的残值为零，代理的保留收益也归一化为零。

所选模型是对佣金函数和包络积分常数进行优化的完整积分最大化模型，工资由这两个决策恢复得到。批发价格内生决策以及其他信息结构或行动时序不属于本模型。

## 集合与索引

集合 `\mathbb{R}` 表示完整的实数信号域。类型索引 `\psi` 和 `\psi'` 遍历所有有限实数。`y` 是积分变量；在包络构造中，其积分范围从负无穷延伸至当前类型 `\psi`。`\alpha_y` 表示同一个佣金函数在 `y` 处的取值。

类型域是连续统，不以有限网格、抽样情景或截断区间替代。所有积分均对相应实数变量采用普通积分；只有明确出现密度或概率函数的地方才进行概率加权。

## 参数与派生函数

模型有七个可自由变化的数值输入，所有输入都必须有限。

- `p` 是零售价格，`c` 是单位生产成本，`\overline w` 是固定批发价格。零售价格必须高于批发价格，批发价格必须高于严格为正的生产成本。一般模型中的批发价格记号 `w` 在所选模型中指同一个固定价格。
- `\theta` 是市场状况的先验均值，可以为正、为零或为负。
- `\sigma^2` 是市场状况的先验方差，`\widetilde\sigma^2` 是信号的条件方差。两者都必须严格为正，且存储的是方差而非标准差。
- `k` 是销售代理的效率参数，必须严格为正。

其余参数和函数均为固定项或派生项，不能独立选择：

- `h` 是 `\sigma^2` 的倒数，`\widetilde h` 是 `\widetilde\sigma^2` 的倒数，分别表示先验精度和信号精度。
- `\Phi` 是标准正态累积分布函数，`\phi` 是标准正态概率密度函数。不能用其他分布或抽样概率表替代。
- `q_0` 是零售商订货响应中的分位数偏移量。构造时，先用 `p` 减去 `\overline w`，再除以 `p`，得到一个概率；取该概率对应的标准正态分位数，然后除以 `h` 与 `\widetilde h` 之和的平方根。价格条件保证该值是唯一的有限实数，但不保证其非负。
- `0` 表示固定的归一化保留收益，不是可以自由变化的外部机会收益。
- `s` 是信号边际分布的标准差，由 `\sigma^2` 与 `\widetilde\sigma^2` 之和开平方得到。
- `\lambda` 是后验中的信号权重，由 `\widetilde h` 除以 `h` 与 `\widetilde h` 之和得到，其值严格介于零与一之间。
- `a` 是批发单位毛利，由 `\overline w` 减去 `c` 得到。
- `A` 是已给出解的刻画中使用的精度相关系数。其构造方式是对一个比值开平方：分子为 `\widetilde h`，分母为 `h` 乘以 `h` 与 `\widetilde h` 之和。等价地，也可将 `\lambda` 与 `s` 相乘得到该系数。
- `m(\psi)` 是后验均值函数。对每个类型，分别将 `h` 与 `\theta` 相乘、将 `\widetilde h` 与 `\psi` 相乘，把两项相加后除以两种精度之和。
- `f(\psi)` 是信号的边际密度。先从 `\psi` 中减去 `\theta`，再除以 `s`，得到标准化取值；在该取值处计算 `\phi`，并将结果除以 `s`。等价地，标准正态密度前的系数是两种精度之积除以两种精度之和所得比值的平方根。
- `S(\psi)` 是信号的边际生存概率。对同一个标准化取值计算 `\Phi`，再用一减去所得结果。对每个有限类型，该生存概率严格介于零与一之间，且 `f(\psi)` 严格为正。

派生记号 `s`、`\lambda`、`a`、`A`、`m(\psi)`、`f(\psi)` 和 `S(\psi)` 表示模型规范中的精确系数和函数，不引入额外的自由输入。模型没有为零方差、无限精度或将数值下溢视为数学上的零提供约定。

## 需求、信息、报酬与响应

市场状况 `\Theta` 服从正态分布，其均值为 `\theta`，方差为 `\sigma^2`。给定市场状况实现值 `\widehat\theta`，下游共同观察的信号 `\Psi` 服从均值为 `\widehat\theta`、方差为 `\widetilde\sigma^2` 的正态分布。因此，信号的边际均值为 `\theta`，边际方差为上述两个方差之和。观察到信号实现值 `\psi` 后，市场状况的后验分布仍为正态分布，均值为 `m(\psi)`，方差为 `h` 与 `\widetilde h` 之和的倒数。参数和信息结构是共同知识，信号实现值是私人信息。

消费者需求 `D` 是市场状况 `\Theta` 加上代理努力 `e`。努力成本 `C(e)` 为努力的平方除以两倍的 `k`。对一般合同，`\alpha` 表示佣金率，`\beta` 表示固定工资。报酬 `P(q)` 由佣金率乘以零售商订货量 `q`，再加上工资构成。指定给类型的报酬 `P_\psi(q)` 以相同方式使用 `\alpha_\psi` 和 `\beta_\psi`。

对于实际需求 `x`，零售商利润 `\Pi_R` 为零售价格乘以需求与订货量中较小者，再减去批发采购支出。制造商利润 `\Pi_M` 为批发单位毛利乘以订货量，再减去支付给代理的报酬。供应链利润为这两项利润之和。这些定义保留未作截断的需求和订货量。

零售商的响应 `q^*(\psi,e)` 是 `q_0`、努力 `e` 与后验均值 `m(\psi)` 三者之和。代理条件收益 `\pi_s` 以通过 `\Psi` 观察到类型 `\psi` 为条件，由佣金率乘以该零售商响应，加上工资，再减去努力成本得到。诱导努力响应 `e^*(\alpha)` 由 `k` 乘以佣金率得到。因此，恢复得到的努力 `e_\psi` 为 `k` 乘以 `\alpha_\psi`，恢复得到的订货量 `q_\psi` 则是在 `q_0` 与后验均值之和上增加该努力。

所选制造商模型直接代入这些响应，不另设努力优化问题，也不补充响应之外的努力取值域。订货量、需求、工资和报酬均不在零处截断。

## 决策变量与积分定义域

独立的函数型决策是 `\alpha_\psi`，即为 `\mathbb{R}` 中每个类型指定一个有限实数佣金率。独立的标量决策是 `L`，即所有类型共用的有限实数积分常数。所列优化问题没有对 `L` 单独施加符号限制。

为了使积分表达式对应有限收益，佣金函数须可测且非负，并且从负无穷到任意有限上端点的佣金积分都须有限。这保证包络收益和恢复得到的工资均有限。这是对积分定义域的澄清，不是将佣金限制在某个计算用函数族中。

候选佣金函数不必连续、可微、单调，也没有佣金上限、有限基函数表示或全局可积要求。特别是，佣金在整条实数轴上的积分不必有限。工资 `\beta_\psi`、努力 `e_\psi` 和订货量 `q_\psi` 都是恢复得到的输出，而非独立决策。工资没有符号限制。

## 目标函数

最大化制造商的期望利润。与类型无关的部分由 `\overline w` 与 `c` 之间的批发单位毛利，乘以 `q_0` 与 `\theta` 之和得到，再从该部分中减去 `L`。

随后加上覆盖 `\mathbb{R}` 中所有类型 `\psi` 的积分。在每个类型处，先将 `k`、批发单位毛利和 `\alpha_\psi` 相乘，再减去 `k` 的一半乘以 `\alpha_\psi` 的平方。将整个差额乘以信号边际密度 `f(\psi)`。这一部分体现努力带来的毛利增加以及与佣金有关的二次扣减。

在同一个积分内，还须减去 `\lambda`、`S(\psi)` 与 `\alpha_\psi` 三者的乘积。这一项是信息租金扣减项，其中使用信号生存概率，不额外乘以密度。整个积分采用覆盖完整实数轴的普通积分。

被积函数的正部可积，因为其上界可由 `k` 的一半、批发单位毛利的平方以及 `f(\psi)` 相乘得到。因此，该积分解释为有限值或负无穷，不涉及未定义的无穷量相减。这一解释不额外要求所有候选决策的目标值都必须有限。

## 约束族

### Nonnegative commission（佣金非负）

对 `\mathbb{R}` 中每个 `\psi`，佣金 `\alpha_\psi` 都必须非负。这是明确给出的佣金定义域限制。它既不设置佣金上限，也不规定不同类型的佣金之间应满足何种关系。

### Participation（参与约束）

对 `\mathbb{R}` 中每个 `\psi`，代理在采用指定佣金 `\alpha_\psi`、工资 `\beta_\psi` 及该佣金诱导的努力时，其收益 `\pi_s` 必须不低于归一化为零的保留收益。该要求通过积分包络表达式计算：在 `L` 的基础上，加上 `\lambda` 乘以从负无穷到 `\psi` 的 `\alpha_y` 积分。对每个类型，所得数值都必须非负，以保证参与对该类型的代理是可以接受的。

所列参与条件使用 `\Theta_r` 作为实现值为 `\psi` 时的条件记号，但该记号没有定义。参与要求由明确给出的包络表达式确定，不为 `\Theta_r` 指定概率分布，也不将其认定为 `\Psi`。

### Printed integrated envelope definition（印列的积分包络定义）

对 `\mathbb{R}` 中每个 `\psi`，将保留条件记号 `\Theta_r` 的指定收益 `\pi_s` 定义为 `L`，再加上 `\lambda` 乘以从负无穷到 `\psi` 的 `\alpha_y` 积分。收益中的努力参数由 `k` 乘以 `\alpha_\psi` 得到，合同使用佣金 `\alpha_\psi` 和工资 `\beta_\psi`。

该积分采用普通长度测度，不使用 `f(\psi)` 或任何信号概率加权。此定义提供 Participation 所使用的收益，并确定累积佣金如何影响信息租金。它不引入另一组独立决策。

### Salary recovery definition（工资恢复定义）

对 `\mathbb{R}` 中每个 `\psi`，根据决策和积分包络收益恢复工资 `\beta_\psi`。先将 `q_0`、后验均值 `m(\psi)`，以及 `k` 的一半乘以 `\alpha_\psi` 所得的数值相加；再将这个和乘以 `\alpha_\psi`；最后从包络收益中扣除该乘积，得到工资。

等价地，工资与上述佣金贡献相加后必须精确还原包络收益。这一定义将诱导努力下的代理条件收益代入包络定义，不增加工资符号限制，不把工资变成独立决策，也不把 `\Theta_r` 与 `\Psi` 认定为同一对象。

## 构造说明与已给出的解的刻画

在所述积分定义域内，当积分上端点趋向负无穷时，累积佣金趋向零。因此，所有类型的参与要求蕴含 `L` 非负；反过来，对于非负佣金函数，非负的 `L` 足以保证参与。由于目标函数扣除 `L`，已给出的最优选择将其取为零。取零是优化结论，不是对所有可行决策附加的等式要求。

印列构造还声称，严格更高的类型应有严格更高的佣金。这不是所选最大化问题的约束，而且与已给出的零佣金区域冲突。在标记为 A.1 的构造中，两项收益都使用指定给 `\psi` 的合同和诱导努力，但条件类型分别为 `\psi` 和 `\psi'`。对每一对类型，该构造声称的下界由 `\lambda`、从 `\psi` 中减去 `\psi'` 得到的带符号类型差，以及 `\alpha_{\psi'}` 相乘构成。随后针对有序类型给出的比较则使用各类型自己的指定合同；当 `\psi` 较大时，收益差的上下界使用相同的类型差，分别配以较低类型和较高类型的佣金。这些构造陈述不作为新增约束，也不被暗中替换为其他激励相容条件。

标记为 A.2 的导数包络陈述以 `\Psi` 为条件，将收益对 `\psi` 的导数描述为 `\lambda` 乘以 `\alpha_\psi`。它属于构造依据，不要求每个候选函数都可微。标记为 A.3 的积分定义则保留不同且未定义的条件记号 `\Theta_r`。

在已给出的解的刻画中，`H` 表示标准正态风险率：对任意实数取值，将该处的 `\phi` 值除以一减去该处的 `\Phi` 值。计算所报告的佣金 `\alpha_\psi^*` 时，先用 `\theta` 和 `s` 对 `\psi` 标准化，再计算 `H`；将 `A` 除以 `k` 与该风险率之积，然后从批发单位毛利中扣除所得结果，最后在该差额与零之间取较大者。

标准化阈值 `\underline\psi` 是使 `k`、批发单位毛利和 `H` 三者的乘积达到 `A` 的唯一实数取值。实际信号阈值由 `\underline\psi` 乘以 `s`，再加上 `\theta` 得到。把标准化阈值直接当作未经标准化的信号值会混淆两种尺度。所报告的代表性解连续且单调不减，在实际信号阈值及其以下取零佣金，在阈值以上取严格为正且严格低于批发单位毛利的佣金。这些是该代表性解的性质，不是对其他候选函数增加的限制。积分意义下的最优性只能确定忽略普通测度为零的集合之后的佣金函数，因此不能声称每个最优解都具有这些逐点性质。也不声称整个包络模型可行集与原激励相容模型可行集完全等价。

模型的决策结构始终是一个标量加一个由连续类型索引的佣金函数。改变七个自由输入不会改变这一结构。现有说明未确立精确的有限维原生 Gurobi 编码或已实现的解析适配器，也未报告数值求解、测试或经认证的目标值计算。

每个实例给出一套固定批发价下的连续合同菜单，信号的取值范围为全体实数。给出使制造商期望利润最大的佣金规则及共享支付常数，恢复工资和信息租，并报告期望利润的数值包围区间。十组数据改变价格、成本、方差和效率，产品数、期数及合同结构保持一致。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`schema`, `status`, `input_sha256`, `instance_id`, `model_scope`, `objective_expression`, `objective_enclosure`, `commission_schedule`, `L`, `salary`, `rent`, `standardized_cutoff`, `physical_cutoff`, `q0`, `policy_evaluations`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

信号取整个实数轴。核验固定批发价下的佣金函数、工资、信息租和切换阈值，并独立积分检验利润是否落入报告的数值区间。

运行依赖包括 python-flint==0.9.0, mpmath==1.3.0, scipy==1.16.3

本题依赖安装命令为 `python -m pip install -r solver_code/source/requirements.txt`.

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## 论文来源

Neda Ebrahim Khanjari, Seyed Iravani, Hyoduk Shin (2014). The Impact of the Manufacturer-Hired Sales Agent on a Supply Chain with Information Asymmetry. *Manufacturing & Service Operations Management*. [DOI](https://doi.org/10.1287/msom.2013.0452) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## 大实例 · 原模型可行菜单及最优差距

原题的一张合同对任意实数报告给出佣金与薪资。大例要求给出可执行的单调阶梯菜单，向 N 个正佣金类型区间及一个零佣金尾部报价。记 a=w−c，u(ψ) 为由原式得到并在零处截断的边际佣金。第 i 个条款覆盖 u(ψ)/a∈[i/N,(i+1)/N) 的全部报告，区间内支付同一条款佣金。u=0 时佣金为零。对任意真实类型，努力等于 k 乘以佣金，信息租金为从下尾到该类型的已发布佣金积分再乘 λ，薪资按原包络公式恢复。单调性、共同租金包络与 L=0 保证所有类型的报告激励及参与约束。原解析求解器认证无约束连续菜单最优值，另建稀疏 LP 联合选择全部条款佣金，使最大偏差最小。中点解的最大误差为 a/(2N)，在原目标下配方可得整张菜单利润损失不超过 k a²/(8N²)。结果分别给出原目标区间和原生 LP 规模。


## 实证校准实例

[真实数据来源、模型输入、解与独立验证](empirical_data/empirical_01/README.md)
