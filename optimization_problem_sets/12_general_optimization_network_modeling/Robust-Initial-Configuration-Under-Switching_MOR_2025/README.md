# 动力学鲁棒优化

[简体中文](README.md) · [English](README.en.md)

**P0542** · IV-09

选择初始配置，使指定生产状态的初始份额最大，并保证所有允许的动力学切换序列在每个未来时刻都满足安全约束。

来源论文 · *Robust-to-Dynamics Optimization*. Mathematics of Operations Research, 2025. [DOI](https://doi.org/10.1287/moor.2023.0116)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![初始配置必须在所有允许的动力学切换序列下持续满足安全约束。](assets/scene_zh.webp)

初始配置必须在所有允许的动力学切换序列下持续满足安全约束。
<!-- scenario-figure:end -->

## 实例与参考解

共同不变集证明两种模式任意切换时的安全性，再用资源分配的对偶证书匹配还原后原解的目标值。

| 规模 | 实例数 | 变量数 | 约束数 |
|---|---:|---:|---:|
| 小型 | 3 | 104–118 | 207–235 |
| 中型 | 4 | 10,006–10,012 | 20,011–20,023 |
| 大型 | 3 | 1,000,002–1,000,017 | 2,000,003–2,000,033 |

表中统计每个实例的标量模型规模，计数取自计算消元前的数学表述。求解程序可以由压缩表示还原决策。

[实例索引](data_instances/instances_manifest.json) · [生成器](generator.py) · [求解器](solver_code/solver.py) · [参考解核验](solver_code/check_feasibility.py)

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/IV-09/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)
