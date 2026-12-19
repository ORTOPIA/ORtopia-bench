<a name="english"></a>

# Dynamic Pricing and Lead-Time Quotation for a Multiclass Make-to-Order Queue

[English](#english) · [简体中文](#chinese)

**P0485** · Finance and Business

Stationary demand control for a reflected workload

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Customers choose an order class from a menu of prices and promised lead times. Classes share a production station. The firm adjusts pricing and processing to workload and can pay to expedite an order to meet its deadline.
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

A customer arriving at the plant sees a menu of goods, prices and promised completion times. Each good and promised time together define a product. The plant sets the available promises in advance. A longer wait for the same good carries a lower price. Customers decide on arrival whether to buy and which option to take. By changing the prices, the plant influences both the number of orders and the mix of promises it must honor. Its operating objective is to maximize long-run expected sales revenue less expediting expense per unit time. Each class has a hard promise of zero probability of late completion.

One production resource serves all classes. The plant starts empty, with unlimited waiting space for each class. It can interrupt an order and later resume it, and it serves orders within a class in arrival order. It can allocate time only to a class with work. Total processing time allocated during any interval cannot exceed the length of that interval. Paying a class-specific expediting fee completes an outstanding order immediately. Independent Poisson clocks generate arrivals at the rates induced by the current menu. Within each class, processing times are independent draws from the same distribution, with positive mean and finite squared coefficient of variation. The service and arrival primitives are mutually independent. Prices, service allocations and expediting decisions use only information available at the time.

## What an extra order costs

Two revenue calculations establish the pricing benchmarks. The first finds the most profitable sales mix in revenue terms over all attainable order rates, before imposing capacity. Its total order rate measures market size. The second maximizes revenue among the mixes that use exactly all processing capacity, counting each order at its mean processing time. Both benchmarks serve every class. The difference between the two mixes determines the offset in the pricing loss. The curvature of revenue at the first mix determines the cost of adjusting demand. The full-use rate and promised time of each class determine its scaled backlog allowance.

## Running the plant near full utilization

For large markets and proportionally fast production, the paper approximates the queues by a reflected diffusion. Workload is the sum of scaled class backlogs weighted by their scaled mean processing times. Applying these same weights to the backlog allowances gives the workload ceiling. The manager chooses one measurable rule for every workload from empty to full. At each instant it reads the current workload and returns an action anywhere in a prescribed symmetric interval of real numbers. The drift of workload equals the negative of that action. Arrival and service variability produce Brownian fluctuations.

Workload and both cumulative boundary adjustments start at zero. Idleness adds a lower push only at zero. Expediting removes workload only at the ceiling. Both totals are continuous and nondecreasing. Reflection determines the pushes needed under the chosen rule. The manager minimizes the long-run upper limit of expected cumulative cost divided by elapsed time. The running charge is the pricing-loss coefficient times the square of the current action plus its offset, with the addition performed before squaring. The plant also pays for each unit of expedited workload. Idleness has zero direct charge.

For a given aggregate action, the plant distributes the demand adjustment across classes to minimize lost revenue and recovers prices by inverse demand. Least-slack scheduling keeps the same fraction of each class’s backlog allowance in use in the diffusion. Expediting at the ceiling uses the class with the lowest cost per unit of workload removed. The paper gives separate bounds for class and aggregate adjustments. The class reconstruction respects both the class bounds and attainable demand on the ten generated inputs.

## Interpreting the plant’s operating cost

Determine the unconstrained nominal revenues and the nominal revenues at full utilization from the supplied primitives. For the workload diffusion, report a feedback rule on the full interval, its long-run expected cost or certified enclosure, and how the corresponding aggregate action affects class prices and expediting. A rate of upper-boundary reflection must be converted into orders using the specified service and market scales. Distinguish the model’s expected rates from realized order histories at a finite plant.

The operating model is from Çelik and Maglaras, *Dynamic Pricing and Lead-Time Quotation for a Multiclass Make-to-Order Queue* (2008), physical PDF pages 3–10.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `model_sha256`, `dimensions`, `derived`, `economic_certificate`, `stochastic_certificate`, `class_reconstruction`, `formula_sources`, `status`, `objective`, `shooting`, `reference_branch`, `feedback`, `verification`, `invariant_check`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The reflected workload starts empty. The feedback must attain the HJB bound, including costs on both boundaries. The optimal average cost is enclosed numerically when no rational expression is available.

Runtime requirements include Python 3.10+ (standard library)

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Sabri Çelik, Costis Maglaras (2008). Dynamic Pricing and Lead-Time Quotation for a Multiclass Make-to-Order Queue. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.1070.0836) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## Large instances · original nominal SKU demand

The original workload drift remains one stationary feedback. Equation (4) also optimizes one nominal demand for each product, subject to a single facility capacity. Each large instance contains over one million distinct goods. Four catalogue groups specify common lead-time/service primitives and positive, heterogeneous market potentials for their individual goods. If weight rⱼ sums to one within a group, the SKU demand intercept and its lead-demand numerator equal rⱼ times the group totals. Each SKU has its own selling price and rate. The Gurobi model links a separate posted price and demand rate for each product through its demand curve. Prices determine revenue and the rates share the facility capacity. The first case has 1,000,494 adjustable prices, 2,000,988 model variables and 1,000,495 constraints. Submit posted_prices_by_good and nominal_demand_by_good inside sku_market. Each catalogue group accepts a common rational quote or itemized numerators over a common denominator. All rates face the same capacity multiplier. For any group demand, Cauchy–Schwarz shows that the maximum group revenue occurs at a proportional SKU split. The per-good rates, workload capacities, drift contributions and independent diffusion variances then sum to their four group values. The original scalar HJB shooting solver certifies the reflected workload control using those sufficient statistics. The checker validates every nominal rate and the shared capacity by exact rational arithmetic, as well as the original HJB interval certificate.

---

<a name="chinese"></a>

# Dynamic Pricing and Lead-Time Quotation for a Multiclass Make-to-Order Queue

[English](#english) · [简体中文](#chinese)

**P0485** · 金融与商业

双端反射工作量的平稳需求控制

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

客户根据价格和预设交期选择订单类别，各类订单共用一个工位。企业按工作量调整价格和加工安排，并可付费加急以满足交期承诺。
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

客户到厂下单时，看到的是当时的货品、价格和承诺交期。每一种货品与一个承诺交期的组合构成一个产品。可选交期预先确定，同一货品交期越长，价格越低。客户在到达时决定是否购买以及选择哪一项。工厂通过调价既能改变订单总量，也能改变各类交期承诺在订单中的占比。经营目标是使长期单位时间的期望销售收入扣除加急费用后最大。各类订单均实行硬性交期承诺，允许的逾期概率为零。

各类订单共用一个生产资源。系统从空状态开始，各类队列的等候空间不限。工厂可以中断加工，之后从中断处继续，同一类别内按到达次序加工。只有存在待加工订单的类别才能分得工时，任意时段内分配的总工时不能超过该时段的长度。工厂也可以支付该类订单的加急费，让一笔尚未完工的订单立即完工。各类独立的泊松时钟按当前菜单对应的需求率产生订单。同类加工时间独立同分布，均值为正，变异系数平方有限。各类服务与到达的原始过程相互独立。报价、工时分配和加急决策只能利用当时已经获得的信息。

## 多接一单的代价

工厂先计算两组定价基准。第一组在所有可实现的订单率组合中求收入最高的销售组合，暂不施加产能约束，以相应的订单总到达率衡量市场规模。第二组按各类平均加工时间折算产能占用，在恰好用满产能的订单率组合中求收入最高者。两组最优解都包含所有类别。两组需求率之差决定定价损失中的偏移量。第一组最优点处的收入曲率决定调节需求的代价。各类的满负荷需求率和承诺交期共同决定该类缩放后的积压额度。

## 接近满负荷时怎样运营

当市场规模和加工速率成比例增大时，论文用反射扩散过程近似各类队列。将各类缩放后的积压量按缩放后的平均加工时间加权求和，就得到工作量。对各类积压额度作同样的加权求和，就得到工作量上限。管理者为从空载到满载的每个工作量选定一条统一的可测规则。每一时刻，规则读取当前工作量，在规定的对称实数区间内选取一个动作。工作量的漂移率等于当前动作的相反数。到达和服务的随机性产生布朗波动。

工作量和两端的累计调节量均从零开始。闲置只在空载时向上推回工作量，加急只在达到上限时移除工作量。两端累计量连续且单调不减，反射条件确定给定规则下所需的推回量。管理者要使期望累计成本除以经过时间后的长期上极限最小。运行费用的算法是先将当前动作与定价偏移量相加，取平方，再乘以定价损失系数。每移除一单位加急工作量还要另行付费，闲置的直接费用为零。

给定总需求调节量，工厂选择收入损失最小的分类调节组合，再通过反需求关系还原各类价格。在扩散模型中，按最小剩余裕量排产，使各类积压占本类额度的比例相同。达到工作量上限时，选择每移除一单位工作量费用最低的类别加急。论文分别规定分类调节量与总调节量的界限。在十个生成输入上，重构得到的分类调节量在整个动作区间内均符合分类界限和需求可行域。

## 运行成本的含义

根据给定的经济与服务参数计算无约束及满负荷时的名义收益。在工作量扩散模型中，提交整个允许区间内的反馈规则、长期期望成本或经验证的区间，并说明各工作量下的总调节量如何映射为各类价格及加急订单。上边界反射速率须按给定的服务与市场规模换算为订单数。扩散模型的期望速率与有限规模工厂实际出现的订单记录分别说明。

运行模型来自 Çelik 与 Maglaras（2008）的《Dynamic Pricing and Lead-Time Quotation for a Multiclass Make-to-Order Queue》，PDF 第 3 至 10 页。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `model_sha256`, `dimensions`, `derived`, `economic_certificate`, `stochastic_certificate`, `class_reconstruction`, `formula_sources`, `status`, `objective`, `shooting`, `reference_branch`, `feedback`, `verification`, `invariant_check`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

工作量从零开始，在两个边界反射。核验反馈控制、边界成本和长期平均成本的 HJB 证明；无法用有理数精确表示的成本用区间给出。

运行依赖包括 Python 3.10+ (standard library)

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## 论文来源

Sabri Çelik, Costis Maglaras (2008). Dynamic Pricing and Lead-Time Quotation for a Multiclass Make-to-Order Queue. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.1070.0836) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## 大实例 · 原式 (4) 的商品需求

原工作负荷控制仍是一个平稳反馈。原文式 (4) 还要求为每种商品求名义需求量，共用同一个设施的总产能。每个大例有逾百万种商品，四个目录分组给出交付与服务参数，组内商品具有不同的市场潜量。以 rⱼ 表示组内和为一的正权重，SKU 的需求截距与交付需求分子分别为分组相应总量乘 rⱼ。每种商品有自己的售价与需求量。原生 Gurobi 模型为每种商品建立一个报价和一个需求量，以原需求曲线连接两者。收入随报价变化，所有需求共用一条满负荷约束。首例有 1,000,494 个可调整的商品报价、2,000,988 个模型变量和 1,000,495 条约束。提交时在 sku_market 中填写 posted_prices_by_good 和 nominal_demand_by_good。每组报价支持一个共同有理数或使用共同分母的逐商品整数数组。所有商品面对同一个产能影子价格。给定每组需求，加权柯西不等式说明按市场潜量分配时收入最大；逐商品需求、工作负荷容量、漂移贡献和独立扩散方差分别加总为四组的对应量。随后以这些充分统计量运行原标量 HJB 打靶法，认证反射工作负荷反馈。验解器以有理数逐项核对所有商品的名义需求、共同产能以及原 HJB 区间证书。
