# AB 型环形走廊双向联合服务设计

[简体中文](README.md) · [English](README.en.md)

**P0529** · III-05 · 公交与共享出行运营

给定环形走廊上的异质起讫客流，选择两个方向的服务线数和发车间隔，并确定不同位置的站距及越站服务单元。

来源论文 · *Planning skip-stop transit service under heterogeneous demands*. Transportation Research Part B: Methodological, 2021. [DOI](https://doi.org/10.1016/j.trb.2021.06.008)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![环形走廊的两个方向共享车站，运营者为各方向选择线路和越站方式。](assets/scene_zh.webp)

环形走廊的两个方向共享车站，运营者为各方向选择线路和越站方式。
<!-- scenario-figure:end -->

## 实例与参考解

有限实例离散化空间需求与各位置的可选设计。整数比较逐项确定方向层面的设置和分段布局，证明生成模型达到最优。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 388 | 256 |
| 中型 | 4 | 30,052 | 20,032 |
| 大型 | 3 | 3,000,004 | 2,000,000 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/III-05/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)

![数学模型第 3 页](assets/mathematical_model/page-03.svg)

![数学模型第 4 页](assets/mathematical_model/page-04.svg)

![数学模型第 5 页](assets/mathematical_model/page-05.svg)
