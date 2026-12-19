# 考虑充电与电池退化的电动公交班次接续

[English](README.md) · **简体中文**

**P0148** · 公交与共享出行运营

能源与基础设施。联合选择车辆或飞行服务计划与补能计划，决定充电时机、时长或电量。

**论文原名：** Electric bus charging scheduling on a bus network

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0148 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

公交运营者需要把已经排定的电动公交班次分配给不同车场和车型，并安排班次间的充电。车辆数量有限，接续必须留出空驶与充电时间，电池电量也要满足上下限。充电、载客服务和空驶都会经历不同电量区间，产生不同的电池退化代价。运营者希望在完成全部班次的同时，综合降低车辆启用费用、电费及这些运行过程中的电池损耗费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Zhou, Yu; Meng, Qiang; Ong, Ghim Ping; Wang, Hua. (2024). Electric bus charging scheduling on a bus network. Transportation Research Part C: Emerging Technologies, 161, Article 104553. [DOI: 10.1016/j.trc.2024.104553](https://doi.org/10.1016/j.trc.2024.104553)

```bibtex
@article{P0148,
  author = {Zhou, Yu and Meng, Qiang and Ong, Ghim Ping and Wang, Hua},
  title = {{Electric bus charging scheduling on a bus network}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {161},
  pages = {104553},
  doi = {10.1016/j.trc.2024.104553},
  url = {https://doi.org/10.1016/j.trc.2024.104553}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2024.104553) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2024.104553)
<!-- benchmark:paper-citation:end -->

| 文件或目录 | 内容 |
| --- | --- |
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 数学模型 |
| [generator.py](generator.py) | 单文件实例构造、求解与可行性校验 |
| [data_instances](data_instances/README.md#chinese) | 小规模 3 例、中规模 4 例、大规模 3 例及对应结果 |
| [problem_description/with_symbols](problem_description/with_symbols) | 有符号问题描述，中英文 |
| [problem_description/without_symbols](problem_description/without_symbols) | 无符号问题描述，中英文 |
| [solver_code](solver_code) | 求解器及可行性检查 |

`generator.py` 包含实例构造、求解、可行性校验代码及所需基础数据，可单独运行。运行 `python generator.py --help` 查看规模、随机种子及输出参数。请安装该题使用的第三方库，使用 Gurobi 的题目需配置许可证。


<!-- benchmark:standard-submission:start -->
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->

## 大实例的决策与验解

两个发车波次的每次发车都有独立时间。一个车辆班次可以只执行一趟，也可以从早波次接到晚波次的任意一趟，同一车场和车型的排班受共同车队数量限制。生成器保留原始荷电状态、充电时长和分段衰减成本，为每种班次定价，再用 Gurobi 将班次分配到实际发车。大实例用 `--wave-departures` 设定每个波次趟数。
