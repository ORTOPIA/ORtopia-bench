<a name="english"></a>

# Technical Note - Dynamic Pricing with Gain-Seeking Reference Price Effects

[English](#english) · [简体中文](#chinese)

**P0499** · Finance and Business

Infinite-horizon pricing with gain-seeking reference-dependent demand

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The firm sets its price against customers’ reference price. An equal-sized discount has a stronger demand effect than a surcharge, and today’s price updates the reference used next period.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX source](mathematical_model.tex)

![Mathematical model 1/2](assets/mathematical_model/page-01.svg)

![Mathematical model 2/2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario and model scope

Weekly shelf pricing with a remembered price

A supermarket sets one shelf price each week for a canned-tuna product. Shoppers judge it against a reference price formed from the prices they have seen. A discount relative to that reference attracts a stronger aggregate demand response per unit of price difference than an equally large surcharge. A discount also brings down the reference price for the next week, changing how shoppers will judge the next offer.

The pricing manager knows the base demand intercept b>0, the direct price sensitivity a>0, the gain and loss sensitivities η⁺>η⁻≥0, and a cap U satisfying b/(2a)≤U≤b/(a+η⁻). Each week the manager can post any real price p from zero through U. At reference price r, start with base sales b−ap. If p is below r, add η⁺ times the discount r−p. If p is above r, subtract η⁻ times the surcharge p−r. At equal prices, use base sales. Marginal cost is zero, so weekly profit is the posted price times these sales.

The first reference price r₀ is given in [0,U]. After each week the new reference is αr+(1−α)p, where the fixed memory factor satisfies 0≤α<1. Choose prices for all weeks to maximize total discounted profit. The first week's weight is one, and each subsequent weight equals the preceding weight times a fixed γ in [0,1). When γ is zero, only the first week's profit contributes. An answer gives the maximum from r₀ and a price sequence or rule that attains it.

For a concrete planning case, the paper's rescaled canned-tuna example uses b=581.96, a=569.39, η⁺=2671.2, η⁻=0, U=1, r₀=0.8, α=0 and γ=0.9. Here this week's shelf price becomes next week's reference. These figures can be used directly in the weekly decision above over the infinite horizon.

<!-- benchmark:scenario-summary:end -->

## Inputs and results

[Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

The shared [submission template](solution_template.json) uses the following decision fields. `instance_id`, `status`, `actions`, `certificate`, `value`, `lower_bound`, `upper_bound`

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The piecewise demand law and reference-price transition are checked on the admissible price interval. The Bellman certificate covers the generated continuous-state inputs.

Runtime requirements include Python 3.10+ (standard library)

For a template submission, put the solver’s native result object inside `decisions`, including any case-specific policy or certificate fields. The instance hash identifies the exact input file.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## Paper reference

Zhenyu Hu, Xin Chen, Peng Hu (2016). Technical Note - Dynamic Pricing with Gain-Seeking Reference Price Effects. *Operations Research*. [DOI](https://doi.org/10.1287/opre.2015.1445) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## Large instances · explicit trading trajectory

The original infinite-horizon Bellman solver certifies the continuous price policy and continuation value on the full reference-price interval. For each large case, the generator also sets a reporting horizon T exceeding one million actual trading dates. It sets α=0 and γ=1−j/10⁶, so the reference updates to the previous price and discounted returns extend well beyond these dates. The optimizer explicitly instantiates T posted prices and T successive reference prices in one linked sparse system. Its equations impose the optimal Bellman face and the original reference update at each date. The independent checker first certifies the infinite-horizon Bellman solution, then decodes both full trajectories and verifies all prices and transitions. Coordinates are normalized by b/a. Time ticks are the original business periods; the infinite continuation is retained.

---

<a name="chinese"></a>

# Technical Note - Dynamic Pricing with Gain-Seeking Reference Price Effects

[English](#english) · [简体中文](#chinese)

**P0499** · 金融与商业

具有趋利型参考价格效应的无限期定价

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

商家根据记忆中的参考价定价。同等价差下，折价比溢价对需求的影响更强，本期售价还会影响下一期参考价。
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

消费者记忆价格下的超市每周定价

一家超市每周为一种金枪鱼罐头制定货架价。消费者根据过去看到的价格形成参考价，并据此判断本周的商品是否便宜。相对于参考价，每便宜一个价格单位所带来的销量增量，大于每贵一个价格单位所造成的销量损失。降价还会拉低下周的参考价，因而影响消费者对下一次报价的判断。

定价经理已知基础需求截距 b>0、直接价格敏感系数 a>0、折扣与加价的敏感系数 η⁺>η⁻≥0，以及满足 b/(2a)≤U≤b/(a+η⁻) 的价格上限 U。每周可从零到 U 之间任选一个实数售价 p，包括两个端点。若当周参考价为 r，先按 b−ap 计算基础销量。售价低于参考价时，在基础销量上加上 η⁺ 乘以差额 r−p。售价高于参考价时，从基础销量中减去 η⁻ 乘以差额 p−r。两价相等时，销量就等于基础销量。边际成本为零，每周利润等于货架价乘以当周销量。

首周参考价 r₀ 已给定，位于 [0,U] 内。每周结束后，参考价更新为 αr+(1−α)p，其中固定的记忆系数满足 0≤α<1。经理需要为此后所有周选择售价，使折现利润总和最大。首周利润的权重为一，此后每周的权重等于前一周的权重乘以固定折现因子 γ，且 0≤γ<1。若 γ 为零，只有首周利润计入目标。求从 r₀ 出发的最大折现利润，以及达到该利润的售价序列或定价规则。

论文给出了一组经过尺度换算的金枪鱼罐头数据，可用于上述无限期定价情景。取 b=581.96、a=569.39、η⁺=2671.2、η⁻=0、U=1、r₀=0.8、α=0、γ=0.9。在这组数据下，本周的货架价就是下周的参考价。

<!-- benchmark:scenario-summary:end -->

## 输入与结果

[有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

本题的[共享提交模板](solution_template.json)使用以下决策字段。`instance_id`, `status`, `actions`, `certificate`, `value`, `lower_bound`, `upper_bound`

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

在允许的价格区间内核验分段需求、参考价转移及折现收益，并检查给定连续状态实例的贝尔曼证书。

运行依赖包括 Python 3.10+ (standard library)

使用共享模板时，将本题原生结果对象及当前实例所需的策略、证书字段放入 `decisions`。实例哈希使用实际输入文件的原始字节计算。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

<!-- benchmark:paper-citation:start -->
## 论文来源

Zhenyu Hu, Xin Chen, Peng Hu (2016). Technical Note - Dynamic Pricing with Gain-Seeking Reference Price Effects. *Operations Research*. [DOI](https://doi.org/10.1287/opre.2015.1445) · [PDF](paper.pdf)

<!-- benchmark:paper-citation:end -->

## 大实例 · 原模型的显式交易轨迹

原求解器在连续参考价区间上认证无限期 Bellman 策略与延续价值。大实例选取超过一百万个实际交易期，设置 α=0、γ=1−j/10⁶，使每期参考价等于上一期售价，远期交易仍有显著折现权重。在一组联立稀疏方程中，求解器显式建立 T 个当期售价和 T 个后继参考价，逐期施加最优 Bellman 分支条件和原参考价转移方程。验解器先验证整个无限期最优策略，再解码两条完整轨迹，逐项核对售价及状态转移。轨迹以 b/a 为价格单位，最后一个显式交易期之后仍使用原模型的无限期延续。
