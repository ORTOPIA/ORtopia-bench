# 行驶速度随时间变化时的取送路线选择

[English](README.md) · **简体中文**

**P0415** · 货运与配送调度

**论文原名：** The time-dependent pickup and delivery problem with time windows

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0415 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

运输运营者面对具有取货点、送货点和服务时间窗的订单，决定接收哪些请求以及如何安排有限车队。接受的请求必须由同一辆车先取后送，全程载重保持在容量范围内。道路速度随时间变化，车辆跨越不同时段时需要连续累计行驶进度，服务和等待也占用运营时间。目标是使已服务订单收入扣除车辆使用费及完整行程时间费用后的净收益最高，允许放弃不合算或难以满足的请求。
<!-- benchmark:scenario-summary:end -->

大实例包含两批定时取货预约，共用五台车。每个请求的取、送位置、载重和收入由压缩表给出，距离为两位置之差的绝对值。各条路线的行驶时间由出发时刻和途经时段的速度决定，全程按给定的七个速度时段计算。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Sun, Peng; Veelenturf, Lucas P.; Hewitt, Mike; Van Woensel, Tom. (2018). The time-dependent pickup and delivery problem with time windows. Transportation Research Part B: Methodological, 116, 1–24. [DOI: 10.1016/j.trb.2018.07.002](https://doi.org/10.1016/j.trb.2018.07.002)

```bibtex
@article{P0415,
  author = {Sun, Peng and Veelenturf, Lucas P. and Hewitt, Mike and Van Woensel, Tom},
  title = {{The time-dependent pickup and delivery problem with time windows}},
  journal = {Transportation Research Part B: Methodological},
  year = {2018},
  volume = {116},
  pages = {1--24},
  doi = {10.1016/j.trb.2018.07.002},
  url = {https://doi.org/10.1016/j.trb.2018.07.002}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2018.07.002) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2018.07.002)
<!-- benchmark:paper-citation:end -->

| 文件或目录 | 内容 |
| --- | --- |
| [mathematical_model.tex](mathematical_model.tex) | 数学模型 |
| [generator.py](generator.py) | 实例生成入口 |
| [data_instances](data_instances/) | 小、中、大三档及实证数据，分别存放在 small、medium、large 和 real 目录 |
| [problem_description/with_symbols](problem_description/with_symbols) | 有符号问题描述，中英文 |
| [problem_description/without_symbols](problem_description/without_symbols) | 无符号问题描述，中英文 |
| [solver_code](solver_code) | 求解器及可行性检查 |

在题目目录内运行 `python generator.py --help` 查看实例生成参数。求解程序位于 `solver_code/`，可行性检查入口是 [check_feasibility.py](solver_code/check_feasibility.py)。


<!-- benchmark:standard-submission:start -->
在仓库根目录用 [prepare.py](../../../prepare.py) 选择题号、规模和实例号。使用它输出的 `solution_template.json`。优先使用实例目录或 `solutions/<规模>/<实例号>/` 中的专用模板，其次使用[题目根模板](solution_template.json)。按模板填写决策，保留对应实例的哈希值。若模板带有 `template` 标记，请在提交前移除。
<!-- benchmark:standard-submission:end -->

## 实测订单实例

[美团午餐时段的五单取送计划](empirical_data/P0415_I011/README.md)使用实际下单、预计出餐、承诺送达和相对位置。七段有效速度来自 5,967 笔此前的独单波次。
