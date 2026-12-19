# 船舶随机加油动态规划

[简体中文](README.md) · [English](README.en.md)

**P0525** · III-01

在固定港序下，运营者看到当前港口的价格和船上余油后决定加油量，在满足油舱容量与续航约束的同时使全程期望购油成本最低。

来源论文 · *Dynamic programming for optimal ship refueling decision*. Transportation Research Part E: Logistics and Transportation Review, 2017. [DOI](https://doi.org/10.1016/j.tre.2016.12.013)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![船舶按固定港序航行，运营者根据当前油价与余油决定各港加油量。](assets/scene_zh.webp)

船舶按固定港序航行，运营者根据当前油价与余油决定各港加油量。
<!-- scenario-figure:end -->

## 实例与参考解

实例的航耗增量使连续油量价值函数的折点落在已知网格上。精确动态规划和独立的可行购油量最小值计算给出该批原模型的最优成本。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 7,217–14,417 | 1,534,777–6,117,687 |
| 中型 | 4 | 16,237–32,437 | 3,476,597–13,859,057 |
| 大型 | 3 | 1,008,225 | 2,160,814,465–2,160,831,891 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/III-01/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)
