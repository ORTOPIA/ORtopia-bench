# 秩至多为一的整数半定优化

[简体中文](README.md) · [English](README.en.md)

**P0543** · IV-10

根据线性测量拟合秩至多为一的整值半正定矩阵，使指定输出坐标的加权平方残差最小。

来源论文 · *Mixed-Projection Conic Optimization: A New Paradigm for Modeling Rank Constraints*. Operations Research, 2022. [DOI](https://doi.org/10.1287/opre.2021.2182)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![用秩至多为一的整值半正定矩阵拟合线性测量，比较加权残差。](assets/scene_zh.webp)

用秩至多为一的整值半正定矩阵拟合线性测量，比较加权残差。
<!-- scenario-figure:end -->

## 实例与参考解

本批输入的测量确定因子绝对值及树内相对符号。求解器处理剩余环的符号，独立核验还原原矩阵、检查全部测量并复算最小残差。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 2,016–2,145 | 117 |
| 中型 | 4 | 14,566,503–16,362,060 | 10,010–10,023 |
| 大型 | 3 | 148,766,851,311–180,002,100,006 | 1,000,005–1,000,021 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/IV-10/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)
