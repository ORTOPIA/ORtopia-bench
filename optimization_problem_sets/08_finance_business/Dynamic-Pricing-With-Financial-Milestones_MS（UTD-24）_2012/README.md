<a name="english"></a>

# Dynamic Pricing with Financial Milestones: Feedback-Form Policies

[English](#english) · [简体中文](#chinese)

**P0486** · Finance and Business

Product pricing with sales and revenue milestone penalties

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The seller posts a price before observing the current customer’s purchase decision. At scheduled milestones, cumulative unit sales and cumulative revenue are checked separately, with penalties for each shortfall.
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

## The selling decision

A seller starts with a fixed inventory of a homogeneous good and chooses prices throughout a finite selling horizon. Such a problem arises in residential development, where presales help finance construction and a lender may review both the number of units sold and the receipts collected by particular dates. A higher price earns more on a completed sale. A lower price increases the chance that the next customer buys, but a unit sold today is unavailable for a later sale.

Potential customers arrive according to a homogeneous Poisson process with a known rate. Each customer's willingness to pay for one unit is an independent draw from a known distribution, independent of arrival times. The seller commits to the quote **before learning the customer's willingness to pay or purchase decision**. If a whole unit is available and the customer is willing to pay at least the quote, the customer buys one unit at that price. Otherwise there is no transaction.

The seller can use the clock, past demand observations and past prices to set subsequent quotes. All time processes, including the posted price, cumulative sales and cumulative revenue, are right continuous with left limits. If a sale triggers an immediate price change, the buyer pays the quote already offered. The updated price applies to subsequent buyers. Milestones determine when penalties are assessed. The seller can change prices between those dates.

## Inventory, receipts and milestones

The sales ledger counts units sold. The revenue ledger adds the actual quote paid on each sale. Both start at zero. The last available unit earns its pre-sale quote before sales stop. Both ledgers then keep their closing balances for any assessments still to come. Inventory is a hard limit throughout the selling horizon with probability one. The seller may finish with unsold stock.

Sales and revenue have separate dated target lists. Either list may be empty. Dates increase strictly and cumulative targets do not decrease within each original list. Targets are nonnegative. A sales target can be fractional and cannot exceed initial capacity. Combine the lists with the start and end of the selling period, merging dates only when they are equal. The starting targets are zero. At a shared date assess both targets. Enter zero for a target type absent on that date and retain the original lists to distinguish absence from an expressly scheduled zero. Either terminal target is optional.

At each positive date on the combined calendar, charge a fixed positive amount per unit of cumulative sales shortfall and a separately specified positive amount per unit of cumulative revenue shortfall. Meeting or exceeding a target gives zero shortfall for that target. A miss incurs its charge and the policy remains feasible. Later revenue reviews still use all gross transaction receipts, including receipts earned before an earlier penalty. The seller seeks the supremum, over feasible pricing policies, of expected terminal gross receipts less all milestone charges. Sales, receipts and the purchase rate result from pricing and customer behavior.

## Demand conditions in the paper

Willingness to pay lies between zero and a finite positive upper endpoint. Its survival probability is continuously differentiable on that interval and has the ordinary inverse used to recover a price from its purchase probability. Expected revenue per unit time is strictly concave as a function of the purchase rate. The price that maximizes this revenue rate and its corresponding purchase rate serve as references. The average pace needed to sell the stock by the end and the pace needed to meet each dated sales target must lie below the reference purchase rate by a common positive margin. Each revenue target divided by its date must leave the same margin below the reference revenue rate. The density has positive lower and upper bounds from the reference price through the upper endpoint. The revenue-rate slope has a positive lower bound at the reference purchase rate reduced by half the margin.

The inventory-depletion and target-tracking prices describe what average rates imply for prices. The printed stochastic formulation leaves the initial quote and pointwise quote range unspecified. It retains both shortfall terms at each common date. For example, a policy that has accumulated negative receipts can incur a shortfall against a zero revenue target. The paper separately studies a deterministic problem with hard targets and a feedback policy for initially unknown demand. The known-demand stochastic formulation appears in Section 2 of Besbes and Maglaras, *Dynamic Pricing with Financial Milestones: Feedback-Form Policies*, Management Science 58(9), 2012, pp. 1717–1719.

## Finite benchmark and reported bounds

The cases use an integer initial inventory and uniform willingness to pay. Reconstruct the combined milestone calendar from the two source calendars. Submit a price policy that can be executed from past sales, revenue and the current time, and a certified lower bound on its expected net receipts. Also give an upper bound applicable to every admissible nonanticipating policy. If the two endpoints differ, report their gap as the maximum possible improvement. When the terminal revenue target exceeds all realizable revenue, the terminal shortfall simplifies to a linear expression.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `objective`, `absolute_gap_upper`, `policy`, `certificate`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

A complete executable pricing policy and a rational all-policy global interval with the actual certified gap for each instance.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

Large instances increase the inventory of one selling horizon. For each time block, units sold and accumulated grid revenue, the existing 32-level policy assigns one quote and has one policy evaluation equation. The reported bounds enclose the optimum over continuous prices.

<!-- benchmark:paper-citation:start -->
## Paper reference

Omar Besbes, Costis Maglaras (2012). Dynamic Pricing with Financial Milestones: Feedback-Form Policies. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.1110.1513) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

---

<a name="chinese"></a>

# Dynamic Pricing with Financial Milestones: Feedback-Form Policies

[English](#english) · [简体中文](#chinese)

**P0486** · 金融与商业

商品定价与销量及收入里程碑罚金问题

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

销售者在得知当前顾客的购买决定前报价，并在固定考核日期分别核对累计销量和累计收入；两项指标各自未达标的部分产生罚金。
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

## 销售者的决策

销售者持有一定数量的同质商品，并在有限销售期内持续选择销售价格。例如，住宅开发项目可能用预售收入支付建设费用，贷款方也可能在指定日期考核已售套数和已收房款。提高价格可以增加每笔成交的收入。降低价格可以提高下一位顾客购买的机会，但今天每售出一套，可供日后销售的库存就少一套。

潜在顾客按照到达率已知的齐次泊松过程到达。每位顾客对一单位商品的支付意愿都独立抽自同一已知分布，也独立于到达时间。销售者必须**在获知该顾客的支付意愿或购买决定之前确定报价**。尚有完整一单位可售且支付意愿不低于报价时，顾客按该报价购买一单位商品，否则没有交易。

销售者可以根据当前时间、过去观察到的需求和过去采用的价格调整后续报价。所有时间过程均右连续且具有左极限，包括标价、累计销量和累计销售收入。若成交触发立即调价，本笔交易仍按成交前已报给这位顾客的价格入账，更新后的标价用于后续顾客。里程碑规定考核日期，两次考核之间也可以调价。

## 库存、销售收入与考核

销量账记录累计售出的单位数，收入账按每笔交易实际支付的报价累加，两项账目均从零开始。最后一单位先按成交前的报价计入收入，随后停止销售。余下的考核照常进行，采用售罄时保留下来的累计销量和收入。库存是硬限制，整个销售期以概率一不会超售。期末允许留有未售库存。

销量和收入各有一份目标日程，任一日程均可为空。每份原始日程内的日期严格递增，累计目标非负且不下降。销量目标可以是小数，且不得超过初始库存。将两份日程与销售期起点、终点合并，仅合并完全相同的日期。起点的两项目标均为零。同一天可以同时考核销量和收入。某日缺少一类目标时，该类目标在共同日程上记零。保留原始日程，即可区分缺失目标与明确安排的零目标。期末的两类目标均可选。

在每个正考核日期，分别计算累计销量和累计销售收入距离相应目标还差多少。达到或超过目标时，该项缺口为零。将两项缺口分别乘以该日期规定的正罚金单价。目标允许未完成，销售者承担罚金后仍可继续执行策略。罚金从销售期的财务结果中扣除。后续收入考核仍按截至当日取得的累计实际销售收入进行，先前支付的罚金不冲减收入账。销售者选择定价策略，使期末总销售收入扣除历次罚金后的期望值尽可能高。优化值取所有可行策略所获期望值的上确界。销量、收入和购买强度均由报价与顾客行为共同决定。

## 论文对需求的要求

支付意愿介于零与有限正上端点之间。顾客接受报价的概率在该区间上随价格连续可微，并具有可由购买概率求出对应价格的普通反函数。按购买率计算的期望收入率严格凹。以期望收入率最高时的价格和购买率为参照，在销售期内售完库存所需的平均销售速度、各日期销量目标所需的平均销售速度，均须比参考购买率至少低一个共同的正余量。各收入目标除以相应日期所得的收入率，也须比参考收入率至少低同一余量。从参考价格到支付意愿上端点，密度受正的上下界约束。购买率取参考购买率减去一半余量时，收入率曲线的斜率还须达到给定正下界。

按期耗尽库存以及达到各项目标所对应的价格都是参考量。论文的随机模型未另行规定初始报价或逐时点报价区间，每个共同日期均保留两项缺口罚金。例如，一般实值策略若累计取得负收入，即使收入目标填零也可能产生罚金。论文另行研究了必须满足目标的确定性问题，以及需求起初未知时的反馈策略。需求已知的随机模型见 Besbes 与 Maglaras 的论文 *Dynamic Pricing with Financial Milestones: Feedback-Form Policies*，2012 年《Management Science》58 卷第 9 期，第 2 节，第 1717 至 1719 页。

## 有限实例与收益界

实例采用整数初始库存和均匀分布的顾客支付意愿。根据两张原始日历合并考核时点。提交一项仅凭当前时间、既有销售和累计收入即可执行的定价策略，证明其期望净收益的下界，同时给出对所有允许的非预见策略有效的上界。两者有差距时，报告其差作为可改进收益的上限。若终端收入目标超过任何可实现的收入，终端短缺可以化为线性表达式。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `objective`, `absolute_gap_upper`, `policy`, `certificate`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

核验完整可执行定价策略和所有允许策略的全局价值区间。结果保留策略价值与全局上界之间的实际差距。

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

大实例用单一销售期的库存容量扩展原有 32 档报价策略。每个时间块、已售数量和累计销售收入对应一个报价及一条策略估值方程。求解器对连续价格模型返回经验证的全局收益区间。

<!-- benchmark:paper-citation:start -->
## 论文来源

Omar Besbes, Costis Maglaras (2012). Dynamic Pricing with Financial Milestones: Feedback-Form Policies. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.1110.1513) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->


## 实证校准实例

[真实数据来源、模型输入、解与独立验证](empirical_data/empirical_01/README.md)
