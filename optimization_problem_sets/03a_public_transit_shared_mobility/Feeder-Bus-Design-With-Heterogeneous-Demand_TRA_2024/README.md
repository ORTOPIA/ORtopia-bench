# 无时刻表协调的固定线路接驳公交设计

[简体中文](README.md) · [English](README.en.md)

**P0528** · III-04 · 公交与共享出行运营

公交运营者依据轨道站点周边客流的空间分布，决定接驳线路、站距和各方向发车间隔，使乘客与运营者的广义总成本最低。

来源论文 · *Feeder bus service design under spatially heterogeneous demand*. Transportation Research Part A: Policy and Practice, 2024. [DOI](https://doi.org/10.1016/j.tra.2024.104214)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![轨道站点周边的客流分布影响接驳公交的线路、站距和发车间隔。](assets/scene_zh.webp)

轨道站点周边的客流分布影响接驳公交的线路、站距和发车间隔。
<!-- scenario-figure:end -->

## 实例与参考解

求解器枚举有限条带布局目录，并结合容量界和解析站距评价各可行方案。最优性证书适用于该目录及其单元站距模型。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 1,260–1,562 | 640–792 |
| 中型 | 4 | 20,331–21,420 | 10,206–10,752 |
| 大型 | 3 | 2,003,280–2,009,826 | 1,002,048–1,005,322 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/III-04/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)

![数学模型第 3 页](assets/mathematical_model/page-03.svg)

![数学模型第 4 页](assets/mathematical_model/page-04.svg)

![数学模型第 5 页](assets/mathematical_model/page-05.svg)

![数学模型第 6 页](assets/mathematical_model/page-06.svg)
