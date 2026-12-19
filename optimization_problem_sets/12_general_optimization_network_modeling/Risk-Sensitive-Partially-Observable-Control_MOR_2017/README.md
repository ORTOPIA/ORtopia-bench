# 采用平方效用的无限期折扣部分可观测马尔可夫决策问题

[简体中文](README.md) · [English](README.en.md)

**P0541** · IV-08

控制者可观测信号，无法直接观测隐藏状态和累计成本，目标是最小化折扣累计成本的期望效用。

来源论文 · *Partially Observable Risk-Sensitive Markov Decision Processes*. Mathematics of Operations Research, 2017. [DOI](https://doi.org/10.1287/moor.2016.0844)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![控制者依据可见信号决策，隐藏状态和累计成本均不可直接观测。](assets/scene_zh.webp)

控制者依据可见信号决策，隐藏状态和累计成本均不可直接观测。
<!-- scenario-figure:end -->

## 实例与参考解

有限时域实例使用二次效用。整数向后递推选出最优策略，另一套计算复核策略的矩；延续该策略可给出无限时域的界。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 242 | 161 |
| 中型 | 4 | 112,347 | 42,130 |
| 大型 | 3 | 3,333,333 | 1,333,333 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/IV-08/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)

![数学模型第 3 页](assets/mathematical_model/page-03.svg)

![数学模型第 4 页](assets/mathematical_model/page-04.svg)

![数学模型第 5 页](assets/mathematical_model/page-05.svg)

![数学模型第 6 页](assets/mathematical_model/page-06.svg)
