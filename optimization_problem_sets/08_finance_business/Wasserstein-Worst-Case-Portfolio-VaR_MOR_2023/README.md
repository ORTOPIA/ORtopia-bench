# 高斯名义分布下的最坏情形风险价值

[简体中文](README.md) · [English](README.en.md)

**P0533** · III-09

给定投资组合、名义高斯收益分布、置信水平及 Wasserstein 半径，寻找歧义集合内最大的风险价值。

来源论文 · *Distributionally Robust Stochastic Optimization with Wasserstein Distance*. Mathematics of Operations Research, 2023. [DOI](https://doi.org/10.1287/moor.2022.1275)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![在名义高斯收益分布的 Wasserstein 邻域内评估投资组合的最坏风险价值。](assets/scene_zh.webp)

在名义高斯收益分布的 Wasserstein 邻域内评估投资组合的最坏风险价值。
<!-- scenario-figure:end -->

## 实例与参考解

十份数值证书覆盖离散运输模型。精确核算运输预算后可排除更高的风险阈值；另行计算高斯原式对应的数值根。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 112–137 | 112–137 |
| 中型 | 4 | 10,017–10,033 | 10,017–10,033 |
| 大型 | 3 | 1,000,012–1,000,032 | 1,000,012–1,000,032 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/III-09/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)

![数学模型第 3 页](assets/mathematical_model/page-03.svg)
