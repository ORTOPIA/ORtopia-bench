# 昂贵目标函数的并行贝叶斯全局优化

[简体中文](README.md) · [English](README.en.md)

**P0537** · IV-03

选择连续设计参数，使昂贵的无噪声实验结果最小。多个实验点可并行观测，每次查询只返回所选点的函数值。

来源论文 · *Parallel Bayesian Global Optimization of Expensive Functions*. Operations Research, 2020. [DOI](https://doi.org/10.1287/opre.2019.1966)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![并行实验同时评估多个设计点，观测值用于选择后续实验。](assets/scene_zh.webp)

并行实验同时评估多个设计点，观测值用于选择后续实验。
<!-- scenario-figure:end -->

## 实例与参考解

本批测试函数由三个特征仿射组合而成。求解器通过查询识别系数，独立对偶界证明返回设计在该测试函数的整个连续定义域内最优。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 210–218 | 106–110 |
| 中型 | 4 | 20,006–20,012 | 10,004–10,007 |
| 大型 | 3 | 2,000,006–2,000,008 | 1,000,004–1,000,005 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/IV-03/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)
