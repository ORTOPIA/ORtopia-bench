# 遍历盲随机博弈的精确一致值

[简体中文](README.md) · [English](README.en.md)

**P0538** · IV-05

在无法观察底层状态的零和随机博弈中，双方选择行动争取长期平均收益。策略只能依据可用的公共行动历史。

来源论文 · *Uniform Value and Decidability in Ergodic Blind Stochastic Games*. Mathematics of Operations Research, 2026. [DOI](https://doi.org/10.1287/moor.2024.0839)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![博弈双方根据公共行动历史作出决策，底层状态不可直接观测。](assets/scene_zh.webp)

博弈双方根据公共行动历史作出决策，底层状态不可直接观测。
<!-- scenario-figure:end -->

## 实例与参考解

逐期倒推核验有限期混合策略的鞍点条件，得到有限博弈的最优值。另用偏差函数给出无限期均匀值的界。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 1,295 | 518 |
| 中型 | 4 | 46,655 | 18,662 |
| 大型 | 3 | 10,077,695 | 4,031,078 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/IV-05/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)

![数学模型第 3 页](assets/mathematical_model/page-03.svg)

![数学模型第 4 页](assets/mathematical_model/page-04.svg)
