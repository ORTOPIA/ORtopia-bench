# 观测方差与随机利率下的非预见性美式看跌期权

[简体中文](README.md) · [English](README.en.md)

**P0534** · III-10

美式看跌期权持有人依据当时已知的价格、波动率和利率决定是否行权，目标为最大化期望折现行权收益。

来源论文 · *Information Relaxations and Duality in Stochastic Dynamic Programs*. Operations Research, 2010. [DOI](https://doi.org/10.1287/opre.1090.0796)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![美式看跌期权持有人依据当前价格、波动率和利率选择行权或等待。](assets/scene_zh.webp)

美式看跌期权持有人依据当前价格、波动率和利率选择行权或等待。
<!-- scenario-figure:end -->

## 实例与参考解

对每个实例的有限价格、波动率和利率状态向后递推，得到行权策略。验证程序逐状态比较立即行权和继续持有的收益。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 89,992 | 88,201 |
| 中型 | 4 | 359,965 | 352,801 |
| 大型 | 3 | 1,439,857 | 1,411,201 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/III-10/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)

![数学模型第 3 页](assets/mathematical_model/page-03.svg)

![数学模型第 4 页](assets/mathematical_model/page-04.svg)
