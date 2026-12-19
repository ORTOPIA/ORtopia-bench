# 基于样本的预约排程

[简体中文](README.md) · [English](README.en.md)

**P0536** · IV-02

排程者依据历史作业时长，为固定服务次序制定预约时刻。随机服务时长会造成客户等待以及机构空闲或加班。

来源论文 · *Technical Note—A Sampling-Based Approach to Appointment Scheduling*. Operations Research, 2012. [DOI](https://doi.org/10.1287/opre.1120.1053)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![随机服务时长会使预约客户等待，也可能导致服务机构空闲或加班。](assets/scene_zh.webp)

随机服务时长会使预约客户等待，也可能导致服务机构空闲或加班。
<!-- scenario-figure:end -->

## 实例与参考解

十例对整数预约表的样本平均凸分段线性成本取得最优，并用给定的完整混合分布复算所选预约表的期望成本。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 162–288 | 158–282 |
| 中型 | 4 | 14,992–16,621 | 14,983–16,609 |
| 大型 | 3 | 1,461,499–1,555,166 | 1,461,482–1,555,148 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/IV-02/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)
