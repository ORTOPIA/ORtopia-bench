# 呼叫中心人员配置与动态服务分配

[简体中文](README.md) · [English](README.en.md)

P0524 · 金融与商业

运营者在时段开始前决定各技能组的席位数。时段内，多类客户陆续来电，服务完成后坐席可以转去处理其他来电，等待过久的客户可能挂机。运营者要在整段人员成本与预期弃呼损失之间取舍。

Achal Bassamboo、Assaf Zeevi，*On a Data-Driven Method for Staffing Large Call Centers*，发表于《Operations Research》57 卷 3 期（2009），第 714–726 页。[论文 DOI](https://doi.org/10.1287/opre.1080.0602)

## 问题描述

本题采用论文第 2–3 节的总体模型。实例给出随机来电强度的联合分布。排班在需求实现前固定，实时派工只能依赖已观察到的信息。论文还讨论了仅能取得历史来电时戳时的排班方法，两种信息条件在模型文件中分别说明。

- [业务场景](problem_description/model_details_CN.md)
- [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md)
- [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

## 数学模型

式（1）–（4）刻画到达、服务、弃呼和人数平衡，式（5）–（8）定义成本及最优值。模型文件还给出式（5）的记号说明，以及区分总体模型和历史数据问题所需的假设。[完整 LaTeX](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)
![数学模型第 2 页](assets/mathematical_model/page-02.svg)
![数学模型第 3 页](assets/mathematical_model/page-03.svg)
![数学模型第 4 页](assets/mathematical_model/page-04.svg)
![数学模型第 5 页](assets/mathematical_model/page-05.svg)

## 实例与参考解

每个实例先确定时段、来电强度分布、客户类别、服务资格及成本，再寻找人员配置和派工策略。策略按当前各类客户的人数查询派工表，预留一部分服务能力，随后按优先规则分配剩余能力。每例最终策略的期望成本用 384 条独立留出的连续时间轨迹估计。

下表统计已求解派工表子问题中的变量与约束。每个变量对应一个状态分组和一项可执行服务活动。原始解和对偶解共同证明该表在给定派工权重下最优。十个策略均满足原连续时间模型的约束，其原模型全局最优性仍未得到证明。

<!-- scenario-figure:start -->
## 场景图

![图中采用小型实例的技能配置。甲类来电可由两个技能组接听，乙类来电由技能组二接听。两类来电都可能在等待时弃呼。](assets/scene_zh.png)

图中采用小型实例的技能配置。甲类来电可由两个技能组接听，乙类来电由技能组二接听。两类来电都可能在等待时弃呼。
<!-- scenario-figure:end -->

| 实例 | 派工变量 | 结构约束 | 单独影响可行域的约束 | 策略成本估计 | 累计求解秒数 |
|---|---:|---:|---:|---:|---:|
| [I001 · small_01](data_instances/small/I001/solution.json) | 108 | 144 | 123 | 487.073 | 29.55 |
| [I002 · small_02](data_instances/small/I002/solution.json) | 108 | 144 | 124 | 491.711 | 21.45 |
| [I003 · small_03](data_instances/small/I003/solution.json) | 108 | 144 | 124 | 521.872 | 21.48 |
| [I004 · medium_01](data_instances/medium/I004/solution.json) | 10,584 | 12,096 | 10,506 | 1,137.162 | 27.31 |
| [I005 · medium_02](data_instances/medium/I005/solution.json) | 10,584 | 12,096 | 10,278 | 904.424 | 26.65 |
| [I006 · medium_03](data_instances/medium/I006/solution.json) | 10,584 | 12,096 | 10,128 | 1,087.989 | 27.26 |
| [I007 · medium_04](data_instances/medium/I007/solution.json) | 10,584 | 12,096 | 10,134 | 1,045.152 | 26.16 |
| [I008 · large_01](data_instances/large/I008/solution.json) | 1,228,800 | 1,310,720 | 1,160,192 | 2,652.774 | 1,211.94 |
| [I009 · large_02](data_instances/large/I009/solution.json) | 1,228,800 | 1,310,720 | 1,145,856 | 2,964.672 | 1,019.88 |
| [I010 · large_03](data_instances/large/I010/solution.json) | 1,228,800 | 1,310,720 | 1,158,144 | 2,801.803 | 810.15 |

逐例结果同时记录成本估计的 99% 置信区间、原模型最优值的确定性上下界，以及与原优先策略在同一组轨迹上的成本差。每例累计求解上限 3,600 秒。[原验收记录](solver_code/evidence/explicit_delivery.json)

## 生成、求解与核验

在本题目录下执行以下命令。前两条分别将重建的输入和新解写入指定目录。最后两条分别复核归档结果和新解。

```sh
python generator.py --all --out generated
python solver_code/solver.py --all --out fresh-results
python solver_code/check_feasibility.py --all
python solver_code/check_feasibility.py --all --results fresh-results
```
