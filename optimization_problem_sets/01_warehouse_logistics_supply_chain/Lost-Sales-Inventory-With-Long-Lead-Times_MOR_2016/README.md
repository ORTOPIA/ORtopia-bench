<a name="english"></a>

# Asymptotic Optimality of Constant-Order Policies for Lost Sales Inventory Models with Large Lead Times

[English](#english) · [简体中文](#chinese)

**P0490** · Warehousing, Logistics and Supply Chains

Finite-horizon lost-sales inventory policy optimization

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Each period starts with the next shipment arriving. The retailer orders before demand is known and incurs costs for leftover stock and lost sales.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/2](assets/mathematical_model/page-01.svg)

![Mathematical model 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

## The planner’s decision

A retailer reviews one item at the start of each period. An order takes a fixed number of periods to arrive. If a customer wants more than the retailer can supply, the retailer loses the unfilled part of the sale. Stock left on the shelf carries into the next period and incurs a holding charge. The planner needs an ordering rule that minimizes the expected total of these two costs over the periods charged by the contract described below.

The inputs are the positive holding charge per unit per period, the positive penalty per unit of lost demand, the number of ordering periods, the delivery lead time, and the demand distribution. The ordering horizon and lead time are positive whole numbers of periods, with the horizon longer than the lead time. Demand is nonnegative, varies at random, and has a finite third moment. Each period’s demand is an independent draw from the same distribution.

## What happens in a period

At the start of the period the planner knows the stock carried over and the quantities due in each of the next delivery slots, including the slot due now. There is one slot per period of lead time. The retailer first receives the front shipment. Before seeing demand, the planner places an order, removes the received shipment from the schedule, advances the other shipments one slot, and puts the new order at the back. An order placed today arrives exactly one lead time later. The planner can use the horizon, current period, opening stock, opening delivery schedule, lead time, unit costs, and demand law. The rule may randomize. It has no access to the current demand realization or to future realizations.

Demand then arrives independently of the stock available after receipt. Sales use that stock up to the quantity requested. The retailer carries forward any surplus and loses any shortfall. At period end it charges holding cost on the surplus and the lost-sales penalty on the shortfall. At most one of the two amounts is positive. Under a given rule, the stock, outstanding deliveries, losses, and costs are jointly defined on the same probability space.

Ordering starts in period one and ends in the last ordering period. Operations continue for one full lead time after that period, with a zero order in each of those final periods. The last permitted order arrives in the last operating period. Costs are recorded in every period. The objective excludes the first lead time’s worth of costs, which the paper says are determined by the initial pipeline and demand. It includes every period from the following period through the final delivery period, inclusive. The expectation covers demand and any random ordering decisions. The objective is the infimum over all rules with this information and timing. These conventions come from Section 2, physical pages 4–5.

## Where the source leaves a decision for implementation

The paper prints zero on-hand stock and an all-zero delivery schedule at **index zero**. Its operating equations and decisions start at **period one**. The general transition between these indices is unspecified. The paper describes orders and shipments as quantities of goods and leaves their algebraic domain and any integrality requirement implicit. Its later comparison of constant-order rules and its bound on the size of orders under one optimal rule leave the full policy choice in place.

## What the ten generated cases establish

In these synthetic cases delivery takes one period. Demand is equally likely to be zero or one specified positive quantity. An empty first operating state follows here from the paper’s additional statements. For its zero-rate rule the stationary inventory is zero, so inventory at period three is zero almost surely. Any positive stock available after receipt would survive a zero-demand period with positive probability. Applying this observation at periods two and one shows that the zero-rate rule opens empty. Its first-period cost is consequently the lost-sales penalty on all of first-period demand. The paper makes this cost policy-independent. On a zero-demand first period every rule must therefore incur zero holding cost. Independence and the positive holding charge imply that both the opening stock and first delivery vanish almost surely. This argument retains the printed index-zero conditions. Its premises occur on physical pages 5, 6, and 8.

Choose the order using only the current inventory, outstanding shipment and time. A certificate of optimality must cover the full nonnegative continuous order domain. Report the policy and the expected sum of holding and lost-sales costs from the stated first operating state, including the post-ordering lead-time period.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `objective`, `objective_exact`, `exact_encoding`, `inputs`, `indices`, `demand_process`, `printed_initial`, `operating_root`, `optimality_certificate`, `state_policy_and_bellman_table`, `off_table_order`, `dimensions`, `backward_iteration_trace`, `forward_replay_trace`, `policy_tree`, `scope`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The finite-horizon policy is checked against the paper’s lost-sales and lead-time recursions and an attaining cost bound on the generated family.

Runtime requirements include Python 3.10+ (standard library)

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


One item is replenished across 1,001, 1,002 or 1,003 periods with a one-period lead time. Orders depend on actual opening stock and outstanding deliveries. Bellman recursion over the reachable states gives the policy and verifies its initial expected holding and lost-sales cost. The direct decision counts for I001, I002 and I003 are at least 1,001,001, 1,003,003 and 1,005,007, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

David A. Goldberg, Dmitriy A. Katz-Rogozhnikov, Yingdong Lu, Mayank Sharma, Mark S. Squillante (2016). Asymptotic Optimality of Constant-Order Policies for Lost Sales Inventory Models with Large Lead Times. *Mathematics of Operations Research*. [DOI](https://doi.org/10.1287/moor.2015.0760) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

---

<a name="chinese"></a>

# Asymptotic Optimality of Constant-Order Policies for Lost Sales Inventory Models with Large Lead Times

[English](#english) · [简体中文](#chinese)

**P0490** · 仓储、物流、供应链

有限期失销库存系统的订货策略优化

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

每期先接收队首货物，再决定新订货量。需求随后实现，剩余库存产生持有成本，未满足的需求产生缺货损失。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 2 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 2 页](assets/mathematical_model_zh/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景与模型范围

## 经营决策

一家零售商按固定周期盘点一种商品。每笔订单都要经过相同的提前期才能到货。顾客所需的数量超过现货时，未满足的部分当期流失；期末剩下的货可以留到下期，但每留存一个单位就要承担一期持有成本。计划人员要制定补货规则，使核算期内持有成本与失销损失之和的期望尽可能低。

已知条件有单位持有成本、单位失销罚成本、可下单的期数、到货提前期和需求分布。两项单位成本均为正。订货期限和提前期均按正整数个周期计算，且订货期限长于提前期。各期需求相互独立、服从同一分布。需求量非负，有随机性，三阶矩有限。

## 一期的业务流程

每期期初，计划人员知道上期结存以及各个到货时点的在途数量。在途表的栏数等于提前期的期数，首栏就是本期应到的货。零售商先收下这批货，再在本期需求揭晓之前下单。从在途表移去首栏，其余各栏向前移动一格，新订单排在末栏。该订单经过一个完整提前期才入库。订货规则可使用订货期限、当前期次、期初结存、期初在途表、提前期、两项单位成本及需求分布，也可作随机选择。作决定时尚不知道本期及未来各期的实际需求。

随后顾客需求实现，与本期收货后的可售库存独立。零售商在现货范围内供货。余货结转，缺口当期计作失销，不再补交。期末按余货计持有成本，按缺口计失销罚成本，两者至多一项为正。对给定策略，各期库存、在途量、失销量和成本均定义在同一概率空间上。

从第一期到订货期限的最后一期可以下单。随后继续经营一个提前期，这段时间各期订货量均为零。最后一笔允许下达的订单恰在最后一个经营期到货。每一期都要计算结存、失销和成本。原文说明，最初一个提前期内的成本由初始在途量和需求决定，因此从这段时间结束后的第一期起计入目标，一直计到最后到货的当期，含首尾两期。目标是在所有符合上述时序与信息要求的策略中，求这段期间总成本期望的下确界。期望同时涵盖需求和策略自身的随机性。上述业务规则见原文第 2 节，物理页第 4–5 页。

## 原文给出的边界

原文明确把现货为零、整张在途表为零写在**下标零**，而经营方程与订货从**第一期**开始。一般情形下，这两个时点怎样衔接，原文留有空缺。原文将订货量和运输量描述为货物数量，未单列代数取值域或整数限制。后文讨论固定订货量策略，并给出某个最优策略的订货量界，这两项结果均未缩小原问题允许选择的策略范围。

## 十个生成算例的经营结果

这批合成算例的到货提前期均为一期。每期有一半概率需求为零，另一半概率需求等于该例给定的一个正数量。在这个需求族上，可以推出第一期期初为空。按论文的零订货速率策略，平稳库存为零，故第三期期初库存几乎必然为零。如果某期到货后存货为正，遇上独立的零需求就会留下余货。依次向前推到第二期和第一期，可知该策略第一期的结存和到货均为零，第一期成本就是全部需求的失销罚成本。原文又说明这期成本对各策略相同。因此，第一期需求为零时，每种策略的持有成本都为零。结合需求独立、单位持有成本为正及货量非负，可知每种策略的期初结存和首批到货都几乎必然为零。这一推导保留了印在下标零的初值，依据见物理页第 5、6、8 页。

根据当前库存、在途订货和时段选择订货量。最优性证书须覆盖整个非负连续订货域。提交订货策略，以及从给定的首个运行状态起计算的期望持有成本与缺货成本总和，包括停止订货后的交付期。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `objective`, `objective_exact`, `exact_encoding`, `inputs`, `indices`, `demand_process`, `printed_initial`, `operating_root`, `optimality_certificate`, `state_policy_and_bellman_table`, `off_table_order`, `dimensions`, `backward_iteration_trace`, `forward_replay_trace`, `policy_tree`, `scope`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

逐期核验失销、提前期、在途库存和终端订单，并检查策略成本是否达到给定实例的下界。

运行依赖包括 Python 3.10+ (standard library)

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```


同一种商品在 1,001、1,002、1,003 个经营期内连续补货，交货提前期为一。每次按实际期初库存和在途订单选择订货量。求解器在可达状态上计算贝尔曼表，并以期初状态的精确持有和缺货成本核对策略。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,001,001、1,003,003、1,005,007 个。

<!-- benchmark:paper-citation:start -->
## 论文来源

David A. Goldberg, Dmitriy A. Katz-Rogozhnikov, Yingdong Lu, Mayank Sharma, Mark S. Squillante (2016). Asymptotic Optimality of Constant-Order Policies for Lost Sales Inventory Models with Large Lead Times. *Mathematics of Operations Research*. [DOI](https://doi.org/10.1287/moor.2015.0760) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
