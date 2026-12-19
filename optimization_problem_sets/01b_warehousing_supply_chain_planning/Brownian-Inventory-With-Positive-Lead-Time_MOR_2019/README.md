# 正补货提前期下的连续盘点布朗库存控制

[简体中文](README.md) · [English](README.en.md)

**P0531** · III-07 · 仓储与供应链规划

库存受连续布朗扰动。管理者可以立即减少库存，补货则在正提前期结束后到达，目标为最小化期望折现的持有与调整成本。

来源论文 · *Instantaneous Control of Brownian Motion with a Positive Lead Time*. Mathematics of Operations Research, 2019. [DOI](https://doi.org/10.1287/moor.2018.0951)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![库存随需求波动，减库存立即生效，补货则在提前期结束后到达。](assets/scene_zh.webp)

库存随需求波动，减库存立即生效，补货则在提前期结束后到达。
<!-- scenario-figure:end -->

## 实例与参考解

生成模型采用定期复核、批量限制、离散冲击和有限时域。沿在途补货状态倒推求解，再前推核对选中策略的成本，得到有限模型最优值。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 126,126–179,289 | 6,602–8,891 |
| 中型 | 4 | 1,131,273–1,662,660 | 61,531–84,124 |
| 大型 | 3 | 26,364,573–33,745,644 | 1,249,767–1,549,380 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/III-07/README.md)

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

![数学模型第 10 页](assets/mathematical_model/page-10.svg)
