# 卡车携带无人机的两级客户配送

[English](README.md) · **简体中文**

**P0072** · 无人机

仓储、物流、供应链。安排地面卡车的配送路径或停靠点，与无人机服务的客户和飞行任务衔接。

**论文原名：** An exact algorithm for the two-echelon vehicle routing problem with drones

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0072 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0072 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

配送企业从同一场站派出搭载无人机的卡车，需要决定客户由卡车还是无人机服务、各车携带哪些无人机，以及卡车路线和无人机任务顺序。无人机只能从卡车实际停靠的客户地点出发，并须满足往返能量要求；卡车载重还包括货物、无人机和配套设备。双方的服务、发射和回收时间必须衔接，并在规定时间内完成，目标是降低卡车行驶与停靠服务等候的总时间。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Zhou, Hang; Qin, Hu; Cheng, Chun; Rousseau, Louis-Martin. (2023). An exact algorithm for the two-echelon vehicle routing problem with drones. Transportation Research Part B: Methodological, 168, 124–150. [DOI: 10.1016/j.trb.2023.01.002](https://doi.org/10.1016/j.trb.2023.01.002)

```bibtex
@article{P0072,
  author = {Zhou, Hang and Qin, Hu and Cheng, Chun and Rousseau, Louis-Martin},
  title = {{An exact algorithm for the two-echelon vehicle routing problem with drones}},
  journal = {Transportation Research Part B: Methodological},
  year = {2023},
  volume = {168},
  pages = {124--150},
  doi = {10.1016/j.trb.2023.01.002},
  url = {https://doi.org/10.1016/j.trb.2023.01.002}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2023.01.002) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2023.01.002)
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

## 大档实例 H001

车场服务 201 位客户，其中 110 位可由无人机配送。车队有 26 辆卡车和 25 架无人机，每辆卡车最多携带两架无人机，每架无人机最多归属一辆卡车。行程时间和航程限制取自 `data.npz`。
