# 示例 2 的无额外限制扭曲最优传输

[简体中文](README.md) · [English](README.en.md)

**P0532** · III-08

原文例 2 给定两个均匀边缘分布和尾概率的扭曲函数。决策者选择联合分布，使两变量之和的扭曲期望最小。

来源论文 · *Distorted Optimal Transport*. Mathematics of Operations Research, 2026. [DOI](https://doi.org/10.1287/moor.2024.0591)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![两个均匀边际可组成不同的联合分布，进而改变两变量之和的扭曲期望。](assets/scene_zh.webp)

两个均匀边际可组成不同的联合分布，进而改变两变量之和的扭曲期望。
<!-- scenario-figure:end -->

## 实例与参考解

十个生成的运输实例均有各自离散边缘下的最优性证书。第一个小型实例还报告了原文连续例 2 的解析全局最优值，其余九例采用双行离散边缘。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 200–2,704 | 101–103 |
| 中型 | 4 | 20,064–20,304 | 10,033–10,153 |
| 大型 | 3 | 2,000,336–2,000,744 | 1,000,169–1,000,373 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/III-08/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)
