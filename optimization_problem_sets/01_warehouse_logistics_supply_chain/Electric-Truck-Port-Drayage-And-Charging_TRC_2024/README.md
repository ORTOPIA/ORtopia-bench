<a name="english"></a>

# Depot–Port Electric Truck Trips and Charging

[English](#english) · [简体中文](#chinese)

**P0163** · Warehousing, Logistics and Supply Chains

Energy and Infrastructure. Coordinate vehicle or flight service plans with replenishment plans, choosing charging times, durations, or energy quantities.

**Source paper:** Toward efficient transportation electrification of heavy-duty trucks: Joint scheduling of truck routing and charging

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0163 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0163 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An electric-truck operator transports all full-load cargo units between each truck’s assigned warehouse and port. It chooses round-trip paths, departures, and charging stops, with at most one cargo unit per trip and different energy use for loaded and empty travel. Trucks must return to their own warehouses, respect availability and planning deadlines, and maintain battery continuity across trips. Limited charging spaces must be shared. The objective combines driver labor, time-dependent charging costs, and product-lateness penalties.
<!-- benchmark:scenario-summary:end -->


The principal depot–port movement has 1,000, 1,001 or 1,002 trucks and the same number of individual outbound container bookings with due dates and late penalties. First-trip truck–booking assignments alone provide 1,000,000, 1,002,001 and 1,004,004 selectable variables. A second port also has inbound traffic, and the fleet shares roads and finite chargers. The original assignment, route and charging search yields a feasible schedule. Full replay verifies travel, state of charge, plug occupancy and exactly one delivery of each unit.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Bragin, Mikhail A.; Ye, Zuzhao; Yu, Nanpeng. (2024). Toward efficient transportation electrification of heavy-duty trucks: Joint scheduling of truck routing and charging. Transportation Research Part C: Emerging Technologies, 160, Article 104494. [DOI: 10.1016/j.trc.2024.104494](https://doi.org/10.1016/j.trc.2024.104494)

```bibtex
@article{P0163,
  author = {Bragin, Mikhail A. and Ye, Zuzhao and Yu, Nanpeng},
  title = {{Toward efficient transportation electrification of heavy-duty trucks: Joint scheduling of truck routing and charging}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {160},
  pages = {104494},
  doi = {10.1016/j.trc.2024.104494},
  url = {https://doi.org/10.1016/j.trc.2024.104494}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2024.104494) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2024.104494)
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

# 固定仓库与港口之间的电动货车运输和充电

[English](#english) · [简体中文](#chinese)

**P0163** · 仓储、物流、供应链

能源与基础设施。联合选择车辆或飞行服务计划与补能计划，决定充电时机、时长或电量。

**论文原名：** Toward efficient transportation electrification of heavy-duty trucks: Joint scheduling of truck routing and charging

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

电动货车运营者需要在每辆车指定的仓库与港口之间完成全部整车货物运输，并安排往返路径、出发时间和途中充电。每趟最多运送一单位整车货物，空载与载货能耗不同，所有车辆最终都要回到原仓库。节点充电位有限，电量必须在连续行程间准确衔接，不能超出车辆可用时间和规划期限。目标是降低司机劳务、分时充电和产品晚到费用。
<!-- benchmark:scenario-summary:end -->


同一仓库发往主港的整箱货单与可执行该线路的卡车分别为 1,000、1,001、1,002 辆和单，各货单有自己的交期和迟到成本。仅计第一趟出港运输的车辆－货单分配量，三个实例分别有 1,000,000、1,002,001、1,004,004 个实际可选变量。另一港区的回运货物、共享道路和有限充电位同时参与。求解器在原有的分配、路径和充电构造搜索中选择可行方案，检查器对每辆车的行程、电量、占桩情况和每箱货物的唯一交付逐项验证。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Bragin, Mikhail A.; Ye, Zuzhao; Yu, Nanpeng. (2024). Toward efficient transportation electrification of heavy-duty trucks: Joint scheduling of truck routing and charging. Transportation Research Part C: Emerging Technologies, 160, Article 104494. [DOI: 10.1016/j.trc.2024.104494](https://doi.org/10.1016/j.trc.2024.104494)

```bibtex
@article{P0163,
  author = {Bragin, Mikhail A. and Ye, Zuzhao and Yu, Nanpeng},
  title = {{Toward efficient transportation electrification of heavy-duty trucks: Joint scheduling of truck routing and charging}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {160},
  pages = {104494},
  doi = {10.1016/j.trc.2024.104494},
  url = {https://doi.org/10.1016/j.trc.2024.104494}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2024.104494) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2024.104494)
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
