<a name="english"></a>

# The Impact of Demand Uncertainty on Consumer Subsidies for Green Technology Adoption

[English](#english) · [简体中文](#chinese)

**P0473** · Finance and Business

Minimum expected consumer rebate expenditure with a price-setting supplier

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The government sets a per-unit subsidy for consumers before the supplier chooses its posted price and production quantity. The aim is to meet the expected sales target at minimum expected public expenditure.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/2](assets/mathematical_model/page-01.svg)

![Mathematical model 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

A government wants a new electric vehicle to reach a stated sales target over one selling period. It can offer the same nonnegative rebate to every buyer who purchases the vehicle. To budget for the program, it needs to anticipate how the sole manufacturer will change both its list price and its production plan when the rebate is announced.

Both parties know the target, the unit production cost and the demand law. Customers respond to the list price less the rebate. At that effective price, market demand equals a nominal forecast plus a random demand shock with mean zero. The forecast is positive, twice differentiable and decreasing on the relevant range. Even at a list price equal to unit cost, nominal demand without a rebate falls short of the target.

After observing the rebate, the manufacturer commits to a price and a production quantity before demand is known. Customers buy the smaller of available production and realized demand. The manufacturer receives the list price per unit sold and pays the marginal cost on every unit produced. Unsold units have zero salvage value, and the penalty for unmet demand is zero. The manufacturer chooses the price and quantity that give it the greatest expected profit.

The government pays the rebate on each actual purchase. A policy qualifies if expected sales under the manufacturer’s response reach or exceed the target. Find the qualifying policy with the smallest expected total payment, together with the resulting list price, production and expected sales.

One frozen case makes this decision concrete. Production costs 3 per unit and the target is 3 units in expectation. Nominal demand is 8 minus twice the effective price, and the shock is continuous and uniform between −1 and 1. Production and realized demand are nonnegative, and the case allows continuous quantities. Report a subsidy and its producer response. Compare all admissible price and production choices, including the boundaries, when establishing the minimum expected public payment.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `actions`, `expected_sales`, `supplier_profit`, `objective`, `supplier_certificate`, `lower_bound`, `upper_bound`, `government_certificate`, `slack_feasible_response`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

For the affine-demand, continuous uniform-shock family, check the producer response over all admissible prices and nonnegative production, both sides of cost and the support boundaries. Check all nonnegative subsidies and exact matching bounds on expected government expenditure. The ten parameter strata share the same mathematical dimension.

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Maxime C. Cohen, Ruben Lobel, Georgia Perakis (2016). The Impact of Demand Uncertainty on Consumer Subsidies for Green Technology Adoption. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2015.2173) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## Million-variable large instances

These cases use a coupled extension of the original model. Every consumer group faces the same subsidy, supplier price and order quantity. Each group has a conditional demand distribution and an expected sales quantity. Their combined sales determine whether the adoption target is met. Averaging the paired densities exactly recovers the original uniform distribution for every common policy. The first case contains three policy variables and 1,000,000 group sales variables.

```bash
python generator.py --scale large --out generated
python generator.py --solve --instance generated/large/I001/instance.json --time-limit 3600 --output generated/large/I001/solution.json
python generator.py --check --instance generated/large/I001/instance.json --solution generated/large/I001/solution.json
```

---

<a name="chinese"></a>

# The Impact of Demand Uncertainty on Consumer Subsidies for Green Technology Adoption

[English](#english) · [简体中文](#chinese)

**P0473** · 金融与商业

考虑供应商自主定价的消费者补贴期望支出最小化问题

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

政府先决定消费者每购买一件产品可获的补贴，厂商再确定标价与产量。政府寻求以最低期望财政支出达到期望销量目标。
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

政府希望一款新上市的电动汽车在一个销售期内达到既定的推广目标。政府可以给每位实际购车的消费者发放相同金额的非负补贴。为了估算财政支出，政府需要预判唯一的制造商在补贴公布后会如何定价、安排多少产量。

双方都知道销量目标、单位生产成本和市场需求的概率分布。消费者按厂商标价扣除补贴后的价格决定是否购买。在这一实际支付价格下，市场总需求等于基准需求加上均值为零的随机扰动。基准需求在适用价格范围内为正、二阶可导，并随价格升高而下降。即使厂商按单位成本定价，在没有补贴时，基准需求仍低于推广目标。

制造商看到补贴金额后，在市场需求揭晓前确定标价和产量。实际销量取备货量与实际需求量中的较小值。制造商每售出一单位产品便获得标价收入，并为全部产量承担生产成本。未售出产品的残值为零，未满足需求的缺货罚金也为零。制造商选择使自身期望利润最大的标价和产量。

政府按实际成交量发放补贴。若制造商作出最优响应后的期望销量达到或超过目标，该政策即为可行。求期望补贴总支出最低的可行政策，以及相应的标价、产量和期望销量。

一组冻结算例的单位生产成本为 3，目标期望销量为 3。基准需求等于 8 减去消费者实际支付价格的两倍，随机扰动在 −1 到 1 之间连续均匀分布。产量可连续取值，产量和实际需求均为非负。 给出补贴及生产商的相应选择。证明期望财政支出最低时，须比较全部可行的标价和产量，包括边界选择。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `actions`, `expected_sales`, `supplier_profit`, `objective`, `supplier_certificate`, `lower_bound`, `upper_bound`, `government_certificate`, `slack_feasible_response`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

对连续均匀需求扰动的实例，在全部可行价格和非负产量上核验供应商响应，再检查政府非负补贴和期望支出的最优上下界。十组参数的模型维数相同。

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## 论文来源

Maxime C. Cohen, Ruben Lobel, Georgia Perakis (2016). The Impact of Demand Uncertainty on Consumer Subsidies for Green Technology Adoption. *Management Science*. [DOI](https://doi.org/10.1287/mnsc.2015.2173) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## 百万变量大实例

这一档采用业务耦合扩展模型。所有消费者群体面对同一个政府补贴、供应商价格和订货量。每个群体有自己的条件需求分布和销量，全体销量共同决定能否达到推广目标。成对群体的混合分布恰好还原原题的均匀分布，因此任意共同政策的总期望销量与原题相同。首例有三个共同政策变量和 1,000,000 个群体销量变量。

```bash
python generator.py --scale large --out generated
python generator.py --solve --instance generated/large/I001/instance.json --time-limit 3600 --output generated/large/I001/solution.json
python generator.py --check --instance generated/large/I001/instance.json --solution generated/large/I001/solution.json
```
