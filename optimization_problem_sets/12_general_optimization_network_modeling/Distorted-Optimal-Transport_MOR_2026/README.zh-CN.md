# 扭曲最优运输

[English](README.md) · **简体中文**

**P0532** · III-08

给定两个边缘分布、成本函数和概率扭曲函数，在所有满足边缘条件的联合分布中，选择使成本的扭曲期望最小的方案。模型采用原论文式（9）。

来源论文 · *Distorted Optimal Transport*. Mathematics of Operations Research, 2026. [DOI](https://doi.org/10.1287/moor.2024.0591)

## 问题描述

[场景与假设](problem_description/model_details_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

<!-- scenario-figure:start -->
## 场景图

![小档示意图。两个均匀边缘分布可以有不同的配对方式，进而改变两变量之和的扭曲期望。](assets/scene_zh.webp)

小档示意图。两个均匀边缘分布可以有不同的配对方式，进而改变两变量之和的扭曲期望。
<!-- scenario-figure:end -->

## 连续测评实例

每档对应一道无穷维优化题，决策变量是满足给定边缘条件的联合博雷尔概率测度。档位区分输入函数的结构，求解耗时不一定随档位递增。

| 档位 | 边缘分布 | 成本 | 扭曲函数 |
|---|---|---|---|
| 小档 | 两个标准均匀分布 | 和 | 例 2 的逆 S 形函数 |
| 中档 | 两个不同的多项式分位函数 | 和 | 凸的平方函数 |
| 大档 | 多项式和有理分位函数 | 两数正部的乘积 | 三个幂函数组合得到的凹函数 |

小档将论文例 2 的数据代入式（9）。中、大档由本测评按同一模型构造。在仓库根目录使用 [original16 环境](../../../tools/original16/requirements.txt)，将结果写入新目录。

~~~sh
python -B tools/original16/run.py --ids P0532 --out run532
python -B tools/original16/run.py --ids P0532 --verify
~~~

[实例定义](generator.py) · [参考求解器与证明](../../../tools/original16/distortion532.py) · [结果索引](../../../tools/original16/transport_index.csv)

## 旧版离散测评

旧版的[实例索引](data_instances/instances_manifest.json)、[答案模板](solution_template.json)、[求解器](solver_code/solver.py)和[核验器](solver_code/check_feasibility.py)使用离散边缘分布。旧版分数与连续实例分开记录。

[相关实测数据案例与核验记录](../../../docs/real-data/iii-iv-2026-12-01/III-08/README.md)

## 数学模型

[完整 LaTeX 源文件](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)

![数学模型第 2 页](assets/mathematical_model/page-02.svg)
