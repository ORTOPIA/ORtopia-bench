<a name="english"></a>

# Learning to Order for Inventory Systems with Lost Sales and Uncertain Supplies

[English](#english) · [简体中文](#chinese)

**P0488** · Warehousing, Logistics and Supply Chains

Finite-horizon inventory ordering with delayed random supply and lost sales

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Orders have a fixed lead time and uncertain delivered quantities. New orders are placed after receipts and before demand is known. Leftovers carry forward, while unmet demand is lost, creating a trade-off between holding and lost-sales costs.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/6](assets/mathematical_model/page-01.svg)

![Mathematical model 2/6](assets/mathematical_model/page-02.svg)

![Mathematical model 3/6](assets/mathematical_model/page-03.svg)

![Mathematical model 4/6](assets/mathematical_model/page-04.svg)

![Mathematical model 5/6](assets/mathematical_model/page-05.svg)

![Mathematical model 6/6](assets/mathematical_model/page-06.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

Replenishing a retailer when deliveries and sales are censored

A retailer sells one product and reviews stock at the start of each period. It opens the planning horizon with empty shelves and no outstanding orders. The manager checks the stock and the quantities due to arrive, then receives the shipment ordered a fixed positive number of periods earlier. Seeing how much actually arrived, the manager orders for delivery after the same lead time. Customers arrive after that decision. They buy up to the stock available. Customers who cannot be served leave, and the store records sales without a count of how much additional demand it missed.

The manager needs a rule for ordering throughout the horizon that minimizes the expected total cost. The store pays a known holding charge on every unit left at the end of each period and a known penalty on every unit of demand lost. An order can use the history of stock, outstanding orders and deliveries through the current shipment. The manager knows how the supplier fulfills an order, while the demand and supply-input distributions are unknown. An order that arrives in full may reveal only that the supplier had enough capacity. The store also knows an upper bound on the best long-run constant order at which mean delivery is strictly below mean demand. This bound sets the range of quantities studied by the learning rule.

In the ten recorded cases, deliveries take one period and are limited to the smaller of the order and the supplier's capacity. Holding costs 1.5 per unit and lost demand costs 1 per unit. The upper bound for the best constant order is one unit. For evaluation, demand is 1 or 1.25 with probabilities three quarters and one quarter. Capacity is 0.25, 1 or 1.25 with probabilities one half, one quarter and one quarter. Demand and capacity are independent, with a fresh pair each period. The three planning horizons are 16,384, 65,536 and 1,048,576 periods. These distributions are available to the evaluator only.

The prescribed learning rule starts with evenly spaced candidate orders from zero to one. It orders the largest surviving quantity throughout each epoch. When that order reaches the store, its delivery tells the manager what each smaller candidate would have received. The manager tracks the stock those candidates would have carried and uses deliveries and beginning stock after burn-in to score them. It retains candidates within the specified inclusive allowance of the lowest score. Compute the specified learning policy’s orders and finite-horizon expected cost. Prove the best cost over admissible policies, evaluate the best constant order’s long-run cost, and use that benchmark to report regret. The separately named distribution-dependent threshold in Theorem 1 has no published numerical value for these inputs.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `paper`, `instance_id`, `status`, `actions`, `objective`, `objective_kind`, `lower_bound`, `upper_bound`, `absolute_gap`, `exact_bounds`, `optimal_constant_order`, `long_run_constant_cost_exact`, `regret`, `regret_exact`, `certificate`, `witness`, `second_witness`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

Evaluate printed Algorithm 1 with the supplied fixed constant and six-atom random-capacity law. Check exact finite-horizon optimum over admissible nonanticipating policies, long-run constant-order benchmark, regret and two seeded history replays. An unrestricted numerical threshold for Theorem 1 is unspecified in the paper.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Boxiao Chen, Jiashuo Jiang, Jiawei Zhang, Zhengyuan Zhou (2024). Learning to Order for Inventory Systems with Lost Sales and Uncertain Supplies. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2022.02476) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

---

<a name="chinese"></a>

# Learning to Order for Inventory Systems with Lost Sales and Uncertain Supplies

[English](#english) · [简体中文](#chinese)

**P0488** · 仓储、物流、供应链

具有随机到货和销售流失的有限期库存订货问题

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

订货提前期固定，实际到货量不确定。到货后、需求揭晓前下达新订单，余货结转，未满足的需求永久流失；决策权衡持有成本和缺货损失。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 7 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 7 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 7 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 7 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 7 页](assets/mathematical_model_zh/page-05.svg)

![数学模型，第 6 页，共 7 页](assets/mathematical_model_zh/page-06.svg)

![数学模型，第 7 页，共 7 页](assets/mathematical_model_zh/page-07.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景与模型范围

到货量和销量均受截断时的零售补货

一家零售商按期盘点一种商品。计划开始时，货架为空，也没有在途订单。每期期初，店长先查看现货和各笔在途订货量，再接收固定提前期之前下单的货物。看见实际到货量后，店长才下新订单，这笔订单将在同样长的提前期后送达。随后顾客到店，商店用现货尽量满足需求。缺货时顾客离开，商店只记下实际销量，无法统计还有多少需求未得到满足。

店长要制定覆盖整个计划期的订货规则，使各期期末余货的持有费和流失需求的罚费之和的期望最小。两项单位费率均已知。下单时可使用截至当期的库存状态、在途订单和实际到货记录。店长知道供应商的交货规则，需求分布和供给随机因素的分布则需要在经营中学习。例如，一笔订单足额到货，只能说明供应商有能力交足该笔订单。店长还知道最优长期固定订货量的一个上界，以该上界订货时，平均到货量严格小于平均需求量。学习策略据此设置候选订货量的范围。

在留存的十个实例中，提前期为一期，到货量取订货量和供应商当期产能中的较小值。每单位余货的持有费为 1.5，每单位流失需求的罚费为 1，最优固定订货量的已知上界为 1。评估所用的需求量为 1 或 1.25，概率分别为四分之三和四分之一。产能为 0.25、1 或 1.25，概率分别为二分之一、四分之一和四分之一。需求与产能在同一期相互独立，各期也独立抽取。三档计划期分别为 16,384、65,536 和 1,048,576 期。订货者无法读取评估用的概率表。

学习策略先在零到一之间等距选取候选量，每个阶段始终订购尚未淘汰的最大候选量。从该阶段订单首次到货起，店长可以根据实际到货量推算每个较小候选量原本能收到多少货，并追踪相应的模拟库存。经过预热期后，店长用模拟期初库存和同期到货量评分，保留得分与最低分之差在规定容差以内的候选量，恰好等于容差时也保留。 求出指定学习策略的订单和有限期内的期望成本，证明所有可行策略能达到的最低成本，再求最优固定订货的长期成本，并据此计算遗憾。定理 1 中依赖分布的理论阈值在这组输入上没有公布的数值。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`paper`, `instance_id`, `status`, `actions`, `objective`, `objective_kind`, `lower_bound`, `upper_bound`, `absolute_gap`, `exact_bounds`, `optimal_constant_order`, `long_run_constant_cost_exact`, `regret`, `regret_exact`, `certificate`, `witness`, `second_witness`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

对给定的六点随机供应分布，核验论文算法、有限期非前瞻策略的最优值、长期恒定订货基准及遗憾。论文定理未指定的阈值依原文标注。

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## 论文来源

Boxiao Chen, Jiashuo Jiang, Jiawei Zhang, Zhengyuan Zhou (2024). Learning to Order for Inventory Systems with Lost Sales and Uncertain Supplies. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2022.02476) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->
