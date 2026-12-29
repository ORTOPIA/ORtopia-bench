# 保留乘客积压队列的轨道中断短折返恢复调度

[English](README.md) · **简体中文**

**P0092** · 城市轨道交通

**论文原名：** Adaptive rescheduling of rail transit services with short-turnings under disruptions via a multi-agent deep reinforcement learning approach

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0092 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

轨道交通中断后，运营者需要安排列车短折返、恢复全线运行、发车间隔和具体车辆接续。方案必须避开尚未解堵的区段，遵守折返设施占用、列车可用性和安全间隔，并持续跟踪站台积压乘客与车内目的地。列车容量不足时队列继续保留，不能在恢复时凭空清空。目标是降低恢复期间的候车、能耗、运行和折返费用，并达到规定的正常服务参照。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Ying, Chengshuo; Chow, Andy H.F.; Yan, Yimo; Kuo, Yong-Hong; Wang, Shouyang. (2024). Adaptive rescheduling of rail transit services with short-turnings under disruptions via a multi-agent deep reinforcement learning approach. Transportation Research Part B: Methodological, 188, Article 103067. [DOI: 10.1016/j.trb.2024.103067](https://doi.org/10.1016/j.trb.2024.103067)

```bibtex
@article{P0092,
  author = {Ying, Chengshuo and Chow, Andy H.F. and Yan, Yimo and Kuo, Yong-Hong and Wang, Shouyang},
  title = {{Adaptive rescheduling of rail transit services with short-turnings under disruptions via a multi-agent deep reinforcement learning approach}},
  journal = {Transportation Research Part B: Methodological},
  year = {2024},
  volume = {188},
  pages = {103067},
  doi = {10.1016/j.trb.2024.103067},
  url = {https://doi.org/10.1016/j.trb.2024.103067}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2024.103067) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2024.103067)
<!-- benchmark:paper-citation:end -->

| 文件或目录 | 内容 |
| --- | --- |
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 数学模型 |
| [generator.py](generator.py) | 实例生成入口 |
| [data_instances](data_instances/) | 按规模和实例号组织的输入数据 |
| [problem_description/with_symbols](problem_description/with_symbols) | 有符号问题描述，中英文 |
| [problem_description/without_symbols](problem_description/without_symbols) | 无符号问题描述，中英文 |
| [solver_code](solver_code) | 求解器及可行性检查 |

在仓库内的本题目录运行 `python generator.py --help` 查看生成参数。已发布的输入按规模和实例号存放在 `data_instances/` 下。用 `solver_code/check_feasibility.py` 核验解。


<!-- benchmark:standard-submission:start -->
优先使用 `solutions/<tier>/<case>/` 下的实例专用模板，未提供时使用题目根目录的 [solution_template.json](solution_template.json)。按模板填写决策。若含 `instance_sha256`，请填写当前实例文件的 SHA-256。提交前删除顶层 `template` 标记。
<!-- benchmark:standard-submission:end -->

## 大实例的决策与验解

大档实例 I002 覆盖 2,201 天，线路有 16 站和 47 组车。两方向参照班次数分别为 1,267,917 和 1,267,920。用 `rail_primal` 提交各班次的编号、方向、阶段、车号和发车时刻，检查器由此还原间隔、客流、成本和恢复条件。
