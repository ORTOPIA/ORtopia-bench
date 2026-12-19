# 有限时域无折扣分散式部分可观测马尔可夫决策过程

[简体中文](README.md) · [English](README.en.md)

**P0539** · IV-06

两名决策者分别根据各自的私有观测历史选择行动，在有限时域内最大化未折扣的期望团队收益。

来源论文 · *The Complexity of Decentralized Control of Markov Decision Processes*. Mathematics of Operations Research, 2002. [DOI](https://doi.org/10.1287/moor.27.4.819.297)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![两名决策者分别依据各自的观测历史行动，共同获得团队收益。](assets/scene_zh.webp)

两名决策者分别依据各自的观测历史行动，共同获得团队收益。
<!-- scenario-figure:end -->

## 实例与参考解

对每个生成实例精确前推计算分散策略收益，并与汇集双方信息所得的上界核对。两者相等，证明该输入在原有限时域分散信息结构下达到最优。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 252 | 126 |
| 中型 | 4 | 32,764 | 16,382 |
| 大型 | 3 | 2,097,148 | 1,048,574 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/IV-06/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)
