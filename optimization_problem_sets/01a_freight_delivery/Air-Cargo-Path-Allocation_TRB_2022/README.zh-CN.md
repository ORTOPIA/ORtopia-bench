# 将航空货物分配到给定路径并记录未满足量

[English](README.md) · **简体中文**

**P0411** · 货运与配送调度

**论文原名：** Integrated aircraft tail assignment and cargo routing problem with through cargo consideration

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0411 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

航空货运管理者在已经确定的航段和公共候选路径上分配订单货物。每个订单可以拆分到多条路径，也可将部分需求留作未满足数量；各路径上的运输量共同占用所经过航段的货运容量。收入、路径运输费用及未满足惩罚均已给定。管理者需要在有限运力下选择各订单的承运数量和运输路径，使运输收入扣除承运费用与未满足需求惩罚后的净收益尽可能高。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Xiao, Fan; Guo, Siqi; Huang, Lin; Huang, Lei; Liang, Zhe. (2022). Integrated aircraft tail assignment and cargo routing problem with through cargo consideration. Transportation Research Part B: Methodological, 162, 328–351. [DOI: 10.1016/j.trb.2022.06.005](https://doi.org/10.1016/j.trb.2022.06.005)

```bibtex
@article{P0411,
  author = {Xiao, Fan and Guo, Siqi and Huang, Lin and Huang, Lei and Liang, Zhe},
  title = {{Integrated aircraft tail assignment and cargo routing problem with through cargo consideration}},
  journal = {Transportation Research Part B: Methodological},
  year = {2022},
  volume = {162},
  pages = {328--351},
  doi = {10.1016/j.trb.2022.06.005},
  url = {https://doi.org/10.1016/j.trb.2022.06.005}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2022.06.005) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2022.06.005)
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
