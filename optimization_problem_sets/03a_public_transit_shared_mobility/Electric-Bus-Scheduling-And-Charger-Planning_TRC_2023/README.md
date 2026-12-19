<a name="english"></a>

# Multi-Depot Electric Bus Connections and Charging Infrastructure

[English](#english) · [简体中文](#chinese)

**P0124** · Public Transit and Shared Mobility

Energy and Infrastructure. Plan bus charging infrastructure by choosing charger equipment, quantities, or locations.

**Source paper:** Electric bus fleet scheduling under travel time and energy consumption uncertainty

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0124 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0124 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0124 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An electric-bus operator links prescribed service trips into duties for compatible vehicle types while selecting charging stations and plug counts. Buses may detour, wait, and recharge between trips, provided they can reach subsequent duties and remain within battery limits. Charging occupies plugs throughout every affected time period, and departures and returns must balance at depots. Using the supplied travel times and energy requirements, the operator minimizes vehicle, running, charging, and amortized infrastructure costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Avishan, Farzad; Yanıkoğlu, İhsan; Alwesabi, Yaseen. (2023). Electric bus fleet scheduling under travel time and energy consumption uncertainty. Transportation Research Part C: Emerging Technologies, 156, Article 104357. [DOI: 10.1016/j.trc.2023.104357](https://doi.org/10.1016/j.trc.2023.104357)

```bibtex
@article{P0124,
  author = {Avishan, Farzad and Yan{\i}ko{\u{g}}lu, {\.{I}}hsan and Alwesabi, Yaseen},
  title = {{Electric bus fleet scheduling under travel time and energy consumption uncertainty}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2023},
  volume = {156},
  pages = {104357},
  doi = {10.1016/j.trc.2023.104357},
  url = {https://doi.org/10.1016/j.trc.2023.104357}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2023.104357) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2023.104357)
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


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 电动公交接续与充电配置

[English](#english) · [简体中文](#chinese)

**P0124** · 公交与共享出行运营

能源与基础设施。配置公交充电设施，选择充电设备、数量或布局。

**论文原名：** Electric bus fleet scheduling under travel time and energy consumption uncertainty

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 3 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 3 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 3 页](assets/mathematical_model_zh/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

电动公交运营者需要把给定服务行程连接成不同车型的车辆任务，并同时决定启用哪些充电站、配置多少插头。车辆在班次间可以绕行、等待并充电，但必须赶上后续任务，且始终保持规定的电量范围。充电跨越的各个时段都占用插头，车场出车与回车也需平衡。运营者按给定行驶时间和耗电量，综合降低用车、运行、充电和设施建设摊销费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Avishan, Farzad; Yanıkoğlu, İhsan; Alwesabi, Yaseen. (2023). Electric bus fleet scheduling under travel time and energy consumption uncertainty. Transportation Research Part C: Emerging Technologies, 156, Article 104357. [DOI: 10.1016/j.trc.2023.104357](https://doi.org/10.1016/j.trc.2023.104357)

```bibtex
@article{P0124,
  author = {Avishan, Farzad and Yan{\i}ko{\u{g}}lu, {\.{I}}hsan and Alwesabi, Yaseen},
  title = {{Electric bus fleet scheduling under travel time and energy consumption uncertainty}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2023},
  volume = {156},
  pages = {104357},
  doi = {10.1016/j.trc.2023.104357},
  url = {https://doi.org/10.1016/j.trc.2023.104357}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2023.104357) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2023.104357)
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

## Large-instance charging schedules

All 237 timetable trips share the original electric fleet, depot balance and charger capacities. The generator uses 30, 31 or 32 tariff slots per hour across the day. Every trip, station and slot has its own original charging-start, energy and plug-occupancy coordinates. Each hourly tariff applies to its constituent slots, and the original daily running-cost coefficients retain their sum.

The default generator solves the joint fleet and charging model with cumulative start indicators. The published generation recipes can select `--route-neighborhood` to optimize the charging starts and shared plug counts for a candidate set of vehicle duties, stations and charge amounts. This option retains every original source coordinate in Gurobi. It reports the number of timing coordinates that can vary under these restrictions and a separate global lower bound that allows all physical vehicle links. The checker replays the complete trip, energy, charger and cost equations. The mathematical dimensions, native subproblem dimensions and certified gap appear in `solution.json`.
