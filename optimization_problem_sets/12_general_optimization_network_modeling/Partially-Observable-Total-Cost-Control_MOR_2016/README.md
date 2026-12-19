# 无折扣无限时域部分可观测总成本马尔可夫决策过程

[简体中文](README.md) · [English](README.en.md)

**P0540** · IV-07

决策者根据观测信号选择行动，无法直接读取完整状态。原模型的目标为最小化无限时域未折扣的期望总成本。

来源论文 · *Partially Observable Total-Cost Markov Decision Processes with Weakly Continuous Transition Probabilities*. Mathematics of Operations Research, 2016. [DOI](https://doi.org/10.1287/moor.2015.0746)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![决策者依据观测信号选择行动，以降低长期总成本。](assets/scene_zh.webp)

决策者依据观测信号选择行动，以降低长期总成本。
<!-- scenario-figure:end -->

## 实例与参考解

有限观测树用有理数向后归纳求解。对同一组输入，解文件还给出无限时域策略与精确值，并在给定的生存概率收缩条件下核验贝尔曼最优性。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 129 | 258 |
| 中型 | 4 | 90,484 | 271,452 |
| 大型 | 3 | 16,842,105 | 67,368,420 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/IV-07/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)

![数学模型第 3 页](assets/mathematical_model/page-03.svg)
