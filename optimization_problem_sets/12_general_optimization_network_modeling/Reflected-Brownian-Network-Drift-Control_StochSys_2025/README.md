# 前馈排队网络的反射布朗运动准入控制（线性成本与无限期折现）

[简体中文](README.md) · [English](README.en.md)

**P0530** · III-06

面对前馈网络的缓冲区积压，管理者选择接纳多少可控到达量。在反射布朗扩散模型中，这项决策改变漂移率，影响拥堵与控制成本。

来源论文 · *Drift Control of High-Dimensional Reflected Brownian Motion: A Computational Method Based on Neural Networks*. Stochastic Systems, 2025. [DOI](https://doi.org/10.1287/stsy.2023.0044)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![前馈排队网络中的准入决策改变缓冲区积压和拥堵成本。](assets/scene_zh.webp)

前馈排队网络中的准入决策改变缓冲区积压和拥堵成本。
<!-- scenario-figure:end -->

## 实例与参考解

数值模型取有限时域、有限控制集合与离散冲击。独立的贝尔曼递推核验反馈动作及折现成本，证书适用于该有限模型。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 189 | 126–168 |
| 中型 | 4 | 11,461 | 11,304 |
| 大型 | 3 | 1,595,581 | 1,593,774 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/III-06/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)

![数学模型第 3 页](assets/mathematical_model/page-03.svg)

![数学模型第 4 页](assets/mathematical_model/page-04.svg)
