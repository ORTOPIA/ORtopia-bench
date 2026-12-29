# 多需求场景共用的列车运行图与乘客流转

[English](README.md) · **简体中文**

**P0412** · 城市轨道交通

**论文原名：** Train timetabling in rail transit network under uncertain and dynamic demand using Advanced and Adaptive NSGA-II

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 2 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 2 页](assets/mathematical_model_zh/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

轨道运营者针对多个可能的需求情景制定共用运行图，决定各线路班次数和发车时刻。不同情景下，乘客依次经历到站、上车、下车和步行换乘；列车容量有限，未能上车者继续排队，较晚到达的换乘乘客也需计入期末等待。运行图须满足班次和发车间隔要求，并保持所有乘客去向可追踪。目标是权衡开行服务费用与各需求情景下的期望等待代价。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Han, Zhenyu; Han, Baoming; Li, Dewei; Ning, Shangbin; Yang, Ruixia; Yin, Yonghao. (2021). Train timetabling in rail transit network under uncertain and dynamic demand using Advanced and Adaptive NSGA-II. Transportation Research Part B: Methodological, 154, 65–99. [DOI: 10.1016/j.trb.2021.10.002](https://doi.org/10.1016/j.trb.2021.10.002)

```bibtex
@article{P0412,
  author = {Han, Zhenyu and Han, Baoming and Li, Dewei and Ning, Shangbin and Yang, Ruixia and Yin, Yonghao},
  title = {{Train timetabling in rail transit network under uncertain and dynamic demand using Advanced and Adaptive NSGA-II}},
  journal = {Transportation Research Part B: Methodological},
  year = {2021},
  volume = {154},
  pages = {65--99},
  doi = {10.1016/j.trb.2021.10.002},
  url = {https://doi.org/10.1016/j.trb.2021.10.002}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2021.10.002) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2021.10.002)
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
