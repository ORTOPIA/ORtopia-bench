# 观测方差与随机利率下的非预见性美式看跌期权

[English](README.md) · **简体中文**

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

## 决策要求

在给定行权日中选择行权时机。观测历史相同的路径必须作出相同决定。目标是最大化期望折现收益。

[实例索引](data_instances) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py) · [解的格式模板](solution_template.json)

可在本题目录运行 `python generator.py --case I001 --out regenerated` 重建已发布的小档实例。中档和大档分别使用 `I004` 和 `I008`。

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/III-10/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)

![数学模型第 3 页](assets/mathematical_model/page-03.svg)
