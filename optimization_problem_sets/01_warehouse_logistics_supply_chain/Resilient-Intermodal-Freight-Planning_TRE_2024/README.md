<a name="english"></a>

# Preparing and Recovering an Intermodal Freight Network

[English](#english) · [简体中文](#chinese)

**P0199** · Warehousing, Logistics and Supply Chains

**Source paper:** Evaluating the sustainability and resilience of an intermodal transport network leveraging consolidation strategies

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0199 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A freight operator prepares a multimodal network for possible disruptions by sizing fleets and selecting protective measures in advance. After a disruption is known, it adjusts freight flows, recovery actions, vehicle use, consolidation, transfers, and unfulfilled orders. Damaged infrastructure capacity, available vehicles, a common preparation-and-recovery budget, and delivery timing restrict these choices. Recovery can also change travel times. The goal is to minimize advance expenditure plus expected operating costs, including emissions, social impacts, lateness, and unmet demand.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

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

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2024.103616) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2024.103616)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Single-file instance generation, solving and feasibility validation |
| [data_instances](data_instances/README.md) | Three small, four medium and three large instances with corresponding results |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

`generator.py` contains the instance construction, solver and feasibility validation code together with the required base data, and runs as a standalone file. Run `python generator.py --help` for scale, seed and output options. Install the third-party libraries used by the problem and configure a license for models using Gurobi.


### Large intermodal corridors

The large cases have 709, 710 and 711 freight terminals. Each intermediate terminal originates one order for the final terminal. Road and rail alternate along the corridor, and road bypasses can skip one stop. The normal and disrupted scenarios share the fleet procured before the incident. Across those two scenarios, respectively 1,002,528, 1,005,362 and 1,008,200 physical order shipments can change on reachable downstream arcs.

The solver retains the original order-by-order shortest-path search over residual capacity. It compares the shared fleet cost of retaining or dropping the routes it finds. The reported objective is a feasible upper bound. The lowest physical path cost per unit and the lost-sales charge supply an independent lower bound.

<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 多式联运货运网络的事前准备与中断恢复

[English](#english) · [简体中文](#chinese)

**P0199** · 仓储、物流、供应链

**论文原名：** Evaluating the sustainability and resilience of an intermodal transport network leveraging consolidation strategies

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
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 数学模型 |
| [generator.py](generator.py) | 单文件实例构造、求解与可行性校验 |
| [data_instances](data_instances/README.md#chinese) | 小规模 3 例、中规模 4 例、大规模 3 例及对应结果 |
| [problem_description/with_symbols](problem_description/with_symbols) | 有符号问题描述，中英文 |
| [problem_description/without_symbols](problem_description/without_symbols) | 无符号问题描述，中英文 |
| [solver_code](solver_code) | 求解器及可行性检查 |

`generator.py` 包含实例构造、求解、可行性校验代码及所需基础数据，可单独运行。运行 `python generator.py --help` 查看规模、随机种子及输出参数。请安装该题使用的第三方库，使用 Gurobi 的题目需配置许可证。


### 大实例的联运走廊

三个大实例分别有 709、710 和 711 个货运站。每个中间站发出一张运往终点站的订单。公路与铁路在相邻站之间交替，另有可跨过一站的公路。事故发生前确定的弧上车队供正常和中断两种情景共用。两种情景合计有 1,002,528、1,005,362 和 1,008,200 个可以实际改变的订单运输量，计数只包括该订单可达的下游弧。

求解器保留逐单残余运力最短路，并比较在同一车队上保留或放弃已找到路线的费用。返回的目标是可行上界。每单位货物的最低沿线运输费与缺货费给出独立下界。

<!-- benchmark:standard-submission:start -->
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
