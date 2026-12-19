# 双层集装箱港的泊位岸桥与堆场安排

[English](README.md) · **简体中文**

**P0202** · 民航、铁路与海运港口

仓储、物流、供应链。另行配置集装箱堆场专用和共享箱区及其容量使用。

**论文原名：** Integrated planning model for two-story container ports

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0202 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

双层集装箱港需要协同安排船舶泊位、作业开始时间、上下层岸桥使用方式以及专用和共享堆场。运营者先制定基础计划，再针对到港和装卸量变化调整恢复计划；各情景保持船舶泊位不变，但可改变作业型谱与开始时刻。计划须满足到港时间、作业期限、泊位互斥、岸桥总量、层间使用差额及堆场容量要求。目标是降低基础偏差和专用堆场投入，并减少期望恢复延迟及装卸、共享堆场费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Zhen, Lu; Yang, Zhiyuan; Wang, Shuaian; Hu, Hongtao; Peng Chew, Ek; Fan, Tianyi. (2024). Integrated planning model for two-story container ports. Transportation Research Part C: Emerging Technologies, 160, Article 104535. [DOI: 10.1016/j.trc.2024.104535](https://doi.org/10.1016/j.trc.2024.104535)

```bibtex
@article{P0202,
  author = {Zhen, Lu and Yang, Zhiyuan and Wang, Shuaian and Hu, Hongtao and Peng Chew, Ek and Fan, Tianyi},
  title = {{Integrated planning model for two-story container ports}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {160},
  pages = {104535},
  doi = {10.1016/j.trc.2024.104535},
  url = {https://doi.org/10.1016/j.trc.2024.104535}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2024.104535) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2024.104535)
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

大实例保留同一港区的泊位、作业与场区资源。每个情景给出可区别的到达和装卸货物信息，再选择实际可用的泊位、开工作业时刻及作业配置。原始共同分区方案仍适用于全部情景。`--scenarios` 控制不重复的联合情景数量，验解时核对每条船的泊位、岸桥和堆场约束。
