# 救护车完成医院交接后的动态重新部署

[English](README.md) · **简体中文**

**P0526** · III-02

救护车在医院完成交接后，调度员根据当时的车队位置和呼叫状态选择新的驻点，以减少后续紧急呼叫的迟到成本。

来源论文 · *Approximate Dynamic Programming for Ambulance Redeployment*. INFORMS Journal on Computing, 2010. [DOI](https://doi.org/10.1287/ijoc.1090.0345)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![救护车完成医院交接后，调度员根据车队位置和呼叫状态选择驻点。](assets/scene_zh.webp)

救护车完成医院交接后，调度员根据车队位置和呼叫状态选择驻点。
<!-- scenario-figure:end -->

## 决策要求

每次发生重新部署事件时，根据已观察到的车队和呼叫状态选择允许停靠的基地。事件概率和折扣权重由所选实例给定。

[实例索引](data_instances) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py) · [解的格式模板](solution_template.json)

可在本题目录运行 `python generator.py --case I001 --out regenerated` 重建已发布的小档实例。中档和大档分别使用 `I004` 和 `I008`。

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/III-02/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)
