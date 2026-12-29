# 多式联运货运网络的事前准备与中断恢复

[English](README.md) · **简体中文**

**P0199** · 货运与配送调度

**论文原名：** Evaluating the sustainability and resilience of an intermodal transport network leveraging consolidation strategies

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 1 页](assets/mathematical_model_zh/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

货运运营者在多式联运网络可能遭受中断的情况下，预先配置各运输弧的车队规模并选择准备措施。中断情景明确后，再决定货物流向、恢复措施、用车、拼载、转运和未完成订单数量。方案受到受损容量、车辆运力、共同准备恢复预算及订单时限的约束，措施也会影响运输时间。目标是降低事前投入与各情景下的期望总费用，同时计入排放、社会成本、迟到和未满足需求的代价。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Hasani Goodarzi, Asefeh; Jabbarzadeh, Armin; Fahimnia, Behnam; Paquet, Marc. (2024). Evaluating the sustainability and resilience of an intermodal transport network leveraging consolidation strategies. Transportation Research Part E: Logistics and Transportation Review, 188, Article 103616. [DOI: 10.1016/j.tre.2024.103616](https://doi.org/10.1016/j.tre.2024.103616)

```bibtex
@article{P0199,
  author = {Hasani Goodarzi, Asefeh and Jabbarzadeh, Armin and Fahimnia, Behnam and Paquet, Marc},
  title = {{Evaluating the sustainability and resilience of an intermodal transport network leveraging consolidation strategies}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2024},
  volume = {188},
  pages = {103616},
  doi = {10.1016/j.tre.2024.103616},
  url = {https://doi.org/10.1016/j.tre.2024.103616}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2024.103616) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2024.103616)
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


### 大实例的联运走廊

三个大实例分别有 709、710 和 711 个货运站。每个中间站发出一张运往终点站的订单。公路与铁路在相邻站之间交替，另有可跨过一站的公路。事故发生前确定的弧上车队供正常和中断两种情景共用。两种情景合计有 1,002,528、1,005,362 和 1,008,200 个可以实际改变的订单运输量，计数只包括该订单可达的下游弧。

<!-- benchmark:standard-submission:start -->
在仓库根目录用 [prepare.py](../../../prepare.py) 选择题号、规模和实例号。使用它输出的 `solution_template.json`。优先使用实例目录或 `solutions/<规模>/<实例号>/` 中的专用模板，其次使用[题目根模板](solution_template.json)。按模板填写决策，保留对应实例的哈希值。若模板带有 `template` 标记，请在提交前移除。
<!-- benchmark:standard-submission:end -->
