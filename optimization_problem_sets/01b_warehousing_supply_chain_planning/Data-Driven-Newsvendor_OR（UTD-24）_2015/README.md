# 以真实期望成本为目标的单周期数据驱动报童问题

[简体中文](README.md) · [English](README.en.md)

**P0535** · IV-01 · 仓储与供应链规划

销售者根据历史需求样本，在未知本期需求时决定易腐商品的订货量。原模型目标是总体需求分布下缺货和过量的期望损失。

来源论文 · *The Data-Driven Newsvendor Problem: New Bounds and Insights*. Operations Research, 2015. [DOI](https://doi.org/10.1287/opre.2015.1422)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![销售者依据历史需求确定单周期订货量，权衡缺货和剩余库存成本。](assets/scene_zh.webp)

销售者依据历史需求确定单周期订货量，权衡缺货和剩余库存成本。
<!-- scenario-figure:end -->

## 实例与参考解

样本秩与凸次梯度条件证明订货量对样本平均目标最优；该订货量在总体需求分布下的成本另行给出。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 126 | 250 |
| 中型 | 4 | 10,999–11,001 | 21,996–22,000 |
| 大型 | 3 | 1,091,414–1,091,774 | 2,182,826–2,183,546 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/IV-01/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)
