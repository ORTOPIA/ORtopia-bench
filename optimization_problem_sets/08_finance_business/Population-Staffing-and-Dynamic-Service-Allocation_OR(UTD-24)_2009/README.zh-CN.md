# 呼叫中心人员配置与动态服务分配

[English](README.md) · **简体中文**

P0524 · 金融与商业

运营者在时段开始前决定各技能组的席位数。时段内，多类客户陆续来电，服务完成后坐席可以转去处理其他来电，等待过久的客户可能挂机。运营者要在整段人员成本与预期弃呼损失之间取舍。

Achal Bassamboo、Assaf Zeevi，*On a Data-Driven Method for Staffing Large Call Centers*，发表于《Operations Research》57 卷 3 期（2009），第 714–726 页。[论文 DOI](https://doi.org/10.1287/opre.1080.0602)

## 问题描述

本题采用论文第 2–3 节的总体模型。实例给出随机来电强度的联合分布。排班在需求实现前固定，实时派工只能依赖已观察到的信息。论文还讨论了仅能取得历史来电时戳时的排班方法，两种信息条件在模型文件中分别说明。

- [业务场景](problem_description/model_details_CN.md)
- [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md)
- [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md)

## 数学模型

式（1）至（4）描述系统动态，式（5）至（8）定义成本及最优值。[完整 LaTeX](mathematical_model.tex)

![数学模型第 1 页](assets/mathematical_model/page-01.svg)
![数学模型第 2 页](assets/mathematical_model/page-02.svg)

## 实例数据

实例给出服务时段、到达分布、服务资格及成本。配员在观察需求前确定，动态服务分配只能依据当时可得的历史。

[实例输入](data_instances) · [解的格式模板](solution_template.json)

<!-- scenario-figure:start -->
## 场景图

![图中采用小型实例的技能配置。甲类来电可由两个技能组接听，乙类来电由技能组二接听。两类来电都可能在等待时弃呼。](assets/scene_zh.png)

图中采用小型实例的技能配置。甲类来电可由两个技能组接听，乙类来电由技能组二接听。两类来电都可能在等待时弃呼。
<!-- scenario-figure:end -->

## 生成、求解与核验

在本题目录下执行以下命令，生成小档实例、求解并回放策略。检查器报告样本均值和置信区间。上下界对应总体期望。

```sh
python generator.py --case I001 --out generated
python solver_code/solver.py --case I001 --instances generated --out fresh-results
python solver_code/check_feasibility.py --instance-file generated/small/I001/instance.json --scale small --case I001 --solution fresh-results/small/I001/solution.json
```
