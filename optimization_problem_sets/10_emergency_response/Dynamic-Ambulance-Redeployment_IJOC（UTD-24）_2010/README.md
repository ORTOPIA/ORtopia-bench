# 基于六个基函数的救护车重新部署近似策略迭代

[简体中文](README.md) · [English](README.en.md)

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

## 实例与参考解

十个实例将位置和服务阶段聚合，最多保留一条等待呼叫，并对时间离散化。向后递推与逐状态行动界证明了该有限模型中的驻点策略最优。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 989,156 | 943,703 |
| 中型 | 4 | 16,491,693 | 14,894,875 |
| 大型 | 3 | 271,144,635 | 227,753,304 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/III-02/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)

![数学模型第 3 页](assets/mathematical_model/page-03.svg)

![数学模型第 4 页](assets/mathematical_model/page-04.svg)

![数学模型第 5 页](assets/mathematical_model/page-05.svg)

![数学模型第 6 页](assets/mathematical_model/page-06.svg)

![数学模型第 7 页](assets/mathematical_model/page-07.svg)

![数学模型第 8 页](assets/mathematical_model/page-08.svg)

![数学模型第 9 页](assets/mathematical_model/page-09.svg)
