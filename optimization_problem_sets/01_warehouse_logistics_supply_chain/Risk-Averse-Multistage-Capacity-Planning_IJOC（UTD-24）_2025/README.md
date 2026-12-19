# 风险厌恶的多阶段设施容量规划

[English](README.en.md) · [简体中文](README.md#chinese)

<a id="chinese"></a>
P0521 · 仓储、物流、供应链

在每个情景节点观察客户需求后，决定各设施新增多少容量、向各客户配送多少。已投入的容量沿同一情景路径保留，目标同时考虑期望成本和条件尾部风险。

X. Yu & S. Shen, *On the Value of Risk-Averse Multistage Stochastic Programming in Capacity Planning*, INFORMS Journal on Computing (2025). [DOI](https://doi.org/10.1287/ijoc.2023.0396)

## 问题描述

- [业务场景](problem_description/model_details_CN.md)
- [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md)
- [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

## 数学模型

[LaTeX](mathematical_model.tex)

![原文式（8）](assets/mathematical_model/page-01.svg)
![原文式（8）](assets/mathematical_model/page-02.svg)
![原文式（8）](assets/mathematical_model/page-03.svg)

## 实例与参考解

十例均按完整多阶段模型式（8）取得最优解。NPZ 保存原始粒度的扩容、配送、阈值和超额变量。检查器逐项复算约束和目标；归档解的最优性另有 Gurobi 界和精确费率聚合后的 HiGHS 交叉求解支持。

<!-- scenario-figure:start -->
## 场景图

![观察客户需求后，设施可增加容量并决定如何分配服务。规划同时权衡期望成本和高成本情景的尾部风险。](assets/scene_zh.png)

观察客户需求后，设施可增加容量并决定如何分配服务。规划同时权衡期望成本和高成本情景的尾部风险。
<!-- scenario-figure:end -->

| 实例 | 变量数 | 结构约束数 | 最优目标值 |
|---|---:|---:|---:|
| [small/I001](data_instances/small/I001/) | 366 | 139 | 11,656.125000 |
| [small/I002](data_instances/small/I002/) | 366 | 139 | 12,093.750000 |
| [small/I003](data_instances/small/I003/) | 366 | 139 | 10,286.000000 |
| [medium/I001](data_instances/medium/I001/) | 30,441 | 10,184 | 575,104.093750 |
| [medium/I002](data_instances/medium/I002/) | 30,441 | 10,184 | 567,421.375000 |
| [medium/I003](data_instances/medium/I003/) | 30,441 | 10,184 | 539,685.437500 |
| [medium/I004](data_instances/medium/I004/) | 30,441 | 10,184 | 562,371.781250 |
| [large/I001](data_instances/large/I001/) | 3,000,318 | 1,000,183 | 35,720,469.859375 |
| [large/I002](data_instances/large/I002/) | 3,000,318 | 1,000,183 | 33,190,221.031250 |
| [large/I003](data_instances/large/I003/) | 3,000,318 | 1,000,183 | 34,249,557.000000 |

## 复现

Python 3 · NumPy · SciPy · gurobipy (Gurobi 13).

~~~sh
python generator.py --case small_01 --output regenerated
python solver_code/solver.py --instance-file regenerated/instance.json --output work/solution.json --mode full
python solver_code/native_check.py --instance-file regenerated/instance.json --solution work/solution.json
~~~

求解器生成的 NPZ 与解 JSON 放在同一目录。检验已存解仅需 NumPy。

使用带规模的名称时，输出为目录，如 `--case medium_01 --output regenerated`。旧的全局别名 I001–I010 仍接受输出文件路径，例如 `--case I004 --output work/input.json` 生成 `medium_01`。公开目录在每个规模内从 I001 起编号。

## 提交与校验

[题级模板](solution_template.json)和各实例目录下的模板支持填写后提交。填写实例编号、目标值、策略 NPZ 文件名及其 SHA-256，保留实例输入哈希并移除 `template` 字段。策略文件须与提交 JSON 位于同一目录，四项决策数组沿用输入模型的精度。校验器对库存、需求、容量、尾部风险和目标式 (8) 逐项复算。

`--export-standard` 可将已核实的原生解保存为官方标准格式。保存的封装需要和同一策略 NPZ 放在一起。

~~~sh
python solver_code/native_check.py --instance-file regenerated/instance.json --solution work/solution.json --export-standard work/submission.json
python solver_code/native_check.py --instance-file regenerated/instance.json --solution work/submission.json
~~~

[出版方论文页面](https://doi.org/10.1287/ijoc.2023.0396)

[含附录作者稿](paper.pdf)
