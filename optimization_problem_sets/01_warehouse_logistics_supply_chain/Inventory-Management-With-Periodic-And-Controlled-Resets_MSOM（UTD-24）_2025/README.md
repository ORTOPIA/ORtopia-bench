<a name="english"></a>

# Optimal Policy for Inventory Management with Periodic and Controlled Resets

[English](#english) · [简体中文](#chinese)

**P0489** · Warehousing, Logistics and Supply Chains

Discounted water inventory control with a flushing deadline

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Each morning, the household keeps or drains its existing water, then purchases within the remaining capacity before demand is observed. The age limit forces a drain, and topping up alone does not reset the time since the last drain.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/2](assets/mathematical_model/page-01.svg)

![Mathematical model 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

A household without continuous water service buys potable water in bulk from a communal source at the beginning of the day. Its storage tank needs to be emptied periodically for cleaning. The person managing the tank must decide when to discard water already paid for and how much to buy for the day ahead. Keeping water can save a purchase, but the health cost of drinking it rises with the time since the last flush. Buying too little can leave household demand unmet. This is the residential water problem in Section 2.1 of Lee et al., *Optimal Policy for Inventory Management with Periodic and Controlled Resets*, physical PDF pages 9–11.

## The morning decision

The manager knows how much water is in the tank, the number of days since it was last emptied, and the outcomes of previous days. First the manager either keeps all the water or flushes the entire tank. A flush incurs a charge per unit discarded and immediately sets both the amount in storage and the elapsed time to zero. The manager then chooses any nonnegative real purchase quantity up to the remaining capacity. Both decisions are made before learning today's demand. A flush leaves the full capacity available for a purchase that same morning.

Demand is a nonnegative quantity drawn independently each day from the same distribution. The household consumes the smaller of demand and the amount available after purchase. Unmet demand incurs a penalty per unit and is lost. Unused water becomes the next morning's inventory. Consumed water incurs a health cost per unit at the age in effect after the flushing decision. Topping up the tank leaves that age in effect. Tomorrow's age is one day greater, so the morning after a flush has age one, whatever the demand was. Flushing is optional before the maximum permitted age and compulsory upon reaching it, even if the tank is empty.

## What the manager minimizes

Starting from a given morning inventory and age, choose a rule for successive mornings that minimizes the expected discounted sum of purchase costs, shortage penalties, health costs on water consumed, and charges for water flushed. The first day receives full weight. Each following day's weight is the preceding day's weight times a fixed factor from zero up to, but excluding, one. The horizon extends indefinitely. All three unit charges for purchase, shortage and flushing are nonnegative. The health rate is a nonnegative, nondecreasing function of elapsed time. Inventory, demand and purchases are water quantities that can take fractional values. Age is a nonnegative whole number of days.

Section 2.1 leaves the initial conditions, numerical capacity, reset interval, rates, health-cost schedule and demand distribution to the application. Initial inventory is the water found before the first decision. If it exceeds capacity, the household can flush it and buy within capacity. Starting with stored water can therefore have a different cost from starting fresh, even when the best purchase after every future flush is known.

## Ten synthetic operating cases

The supplied computation assigns each of ten households a precisely specified starting state and a synthetic demand distribution with finitely many rational amounts and probabilities. Each distribution governs every day of its own case. The calculation compares keeping and buying with flushing and buying fresh, including at all demand outcomes that can follow the chosen action. Exact rational dynamic programming gives both the expected cost from the specified morning and the cost from a fresh tank over the full discounted horizon.

In small_01, the tank holds 21 units and must be flushed at age five. Daily demand is 0, 8, 16 or 28 units with probabilities 2/15, 4/15, 2/5 and 1/5. Compare the eligible actions starting with 3.5 units at age four and those starting with a fresh, empty tank. The paper separately illustrates the model with a truncated-normal demand law and a weekly deadline on physical page 25.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `objective`, `fresh_value`, `initial_bounds`, `fresh_bounds`, `daily_flush_zero_purchase_initial_bound`, `initial_decision`, `fresh_decision`, `dimensions`, `cycle_iteration_trace`, `certificate`, `policy_interpretation`, `scope`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The infinite-horizon discounted cost is checked at the supplied starting state and at a fresh reset. The inputs use finite rational demand laws.

The solver requires Python 3.10+. Install NumPy for the exact large-instance dynamic program and its checker.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Yoon Lee, Yonatan Mintz, Anil Aswani, Zuo-Jun Max Shen, Cong Yang (2025). Optimal Policy for Inventory Management with Periodic and Controlled Resets. *Manufacturing & Service Operations Management*. [DOI](https://doi.org/10.1287/msom.2022.0318) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

---

<a name="chinese"></a>

# Optimal Policy for Inventory Management with Periodic and Controlled Resets

[English](#english) · [简体中文](#chinese)

**P0489** · 仓储、物流、供应链

带排空期限的储水库存折现成本最小化问题

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

每天先决定保留还是排空存水，再在剩余容量内购水，之后才观察需求。达到规定水龄时必须排空，单纯补水不会重置排空计时。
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

一个没有连续供水的家庭每天早晨从公共水源集中购买饮用水，储存在自家的水箱里。为便于清洗，水箱必须定期排空。提前排空意味着倒掉已经付费购买的水。继续留用可以省下一部分购水费，但距上次排空越久，饮用这些水的单位健康代价就可能越高。买得太少还会产生缺水损失。这是 Lee 等人在《Optimal Policy for Inventory Management with Periodic and Controlled Resets》第 2.1 节讨论的居民储水问题，见 PDF 实际第 9 至 11 页。

## 每天早晨怎样决策

管理者知道当前存水量、距上次排空的天数以及以往各日的情况。先决定保留全部存水，还是把水箱彻底排空。排空时按倒掉的水量付费，购水前的存水量和计时随即归零。然后决定当天的购水量。可以不买，也可以买入剩余容量容得下的任意水量，包括小数数量。两项决定都要在当天需求揭晓前做出。当天排空，当天就能用全部容量购入新水。

每日需求非负，各天相互独立，服从同一分布。实际用水量取当天需求量与购水后可用水量中的较小值。未满足的需求按量产生损失，缺口不结转。剩水成为次晨的存水。健康代价只按实际饮用量计收，费率取决于排空决策生效后的计时。补水不会重新计时。次晨的计时在当天有效天数上加一，因此排空后的次晨计为一天，无论前一天用了多少水。期限届满前可以主动排空，达到期限当天必须排空，即使水箱碰巧已经用空。

## 管理目标与待定数据

从给定的首晨存水量和天数出发，制定可以每天根据已有信息执行的规则，使无限期内购水费、缺水损失、饮用水的健康代价和排空费用的期望折现总和最小。首日成本全额计入，此后每过一天，权重乘以一个大于等于零且小于一的固定折现系数。购水、缺水和排空的单位费用均非负。单位健康代价随距上次排空的时间单调不减，也可以在一段时间内保持不变。水量可以连续取值，天数为非负整数。

论文第 2.1 节没有给出统一的初始状态、容量、排空间隔、费率、健康代价曲线或需求分布。初始存水是第一次决策前水箱里已有的水。即使初始存水超过容量，也可以先将其全部排空，再按容量限制购水。因此，从实际首晨开始的最优成本需要单独计算，不能直接套用从刚排空的水箱开始的成本。

## 十个人工算例

所附计算为十个算例分别指定了初始状态和需求分布。每个分布只含有限个需求量，水量和概率都用有理数精确表示，每天独立按本例的分布取值。计算比较保留并补水与排空后购水的成本，同时计入各需求结果引出的后续决策。精确有理数动态规划分别给出从指定首晨和从空箱零日龄出发的无限期最优期望折现成本。

在 small_01 中，水箱容量为 21 个单位，储水满五天时必须排空。每日需求为 0、8、16 或 28 个单位，概率依次为 2/15、4/15、2/5 和 1/5。比较从已有 3.5 个单位、储存四天的水开始时可选的操作，以及从新排空的水箱开始时可选的操作。原论文在 PDF 第 25 页另举了截断正态需求和一周期限的算例。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `objective`, `fresh_value`, `initial_bounds`, `fresh_bounds`, `daily_flush_zero_purchase_initial_bound`, `initial_decision`, `fresh_decision`, `dimensions`, `cycle_iteration_trace`, `certificate`, `policy_interpretation`, `scope`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

分别核验给定初态和重置初态的无限期折现成本，并验证重置与订货策略。实例需求服从有限离散有理数分布。

运行依赖为 Python 3.10+。大实例的有理数动态规划和独立验解还需要 NumPy。

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## 论文来源

Yoon Lee, Yonatan Mintz, Anil Aswani, Zuo-Jun Max Shen, Cong Yang (2025). Optimal Policy for Inventory Management with Periodic and Controlled Resets. *Manufacturing & Service Operations Management*. [DOI](https://doi.org/10.1287/msom.2022.0318) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
