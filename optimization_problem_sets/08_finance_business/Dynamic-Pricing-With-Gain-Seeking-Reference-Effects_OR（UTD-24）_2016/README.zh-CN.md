# 具有趋利型参考价格效应的无限期定价

[English](README.md) · **简体中文**

**P0499** · 金融与商业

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
