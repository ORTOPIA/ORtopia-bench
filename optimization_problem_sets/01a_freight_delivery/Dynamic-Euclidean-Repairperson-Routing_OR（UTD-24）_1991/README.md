# 单车动态上门维修问题

[简体中文](README.md) · [English](README.en.md)

**P0527** · III-03 · 货运与配送调度

故障请求在平面区域内随时间出现。调度员选择单辆维修车的下一站和空闲待命地点，以缩短请求从到达到维修完成的长期平均时间。

来源论文 · *A Stochastic and Dynamic Vehicle Routing Problem in the Euclidean Plane*. Operations Research, 1991. [DOI](https://doi.org/10.1287/opre.39.4.601)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![一辆维修车依次处理不同地点的新请求，并在空闲时选择待命地点。](assets/scene_zh.webp)

一辆维修车依次处理不同地点的新请求，并在空闲时选择待命地点。
<!-- scenario-figure:end -->

## 实例与参考解

生成的有限模型每积累三个请求再安排路线，并在指定位置网格上比较可行路线。有限模型的最优成本与原到达过程的稳态界分别记录。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 720 | 156 |
| 中型 | 4 | 117,600 | 20,776 |
| 大型 | 3 | 7,529,340 | 1,274,000 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/III-03/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)
