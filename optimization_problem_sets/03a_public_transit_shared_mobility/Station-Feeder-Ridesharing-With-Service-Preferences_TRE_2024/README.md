<a name="english"></a>

# First-Mile Ride Sharing with Passenger Service Preferences

[English](#english) · [简体中文](#chinese)

**P0081** · Public Transit and Shared Mobility

**Source paper:** A math-heuristic and exact algorithm for first-mile ridesharing problem with passenger service quality preferences

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0081 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A ridesharing platform selects vehicles, passenger groups, pickup sequences, and timings to bring every request to the same station. Each request is served once, vehicle seating capacity cannot be exceeded, and readiness, earliest pickup, and latest arrival requirements must hold. Passengers also specify acceptable ride durations and numbers of fellow travelers. Exceeding these preferences incurs penalties, with higher rates for priority passengers. The platform minimizes driving and vehicle-use costs together with these service-quality penalties.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

He, Ping; Jin, Jian Gang; Trépanier, Martin; Schulte, Frederik. (2024). A math-heuristic and exact algorithm for first-mile ridesharing problem with passenger service quality preferences. Transportation Research Part E: Logistics and Transportation Review, 192, Article 103749. [DOI: 10.1016/j.tre.2024.103749](https://doi.org/10.1016/j.tre.2024.103749)

```bibtex
@article{P0081,
  author = {He, Ping and Jin, Jian Gang and Tr{\'{e}}panier, Martin and Schulte, Frederik},
  title = {{A math-heuristic and exact algorithm for first-mile ridesharing problem with passenger service quality preferences}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2024},
  volume = {192},
  pages = {103749},
  doi = {10.1016/j.tre.2024.103749},
  url = {https://doi.org/10.1016/j.tre.2024.103749}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2024.103749) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2024.103749)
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

## Decisions and verification for large instances

The three-seat feeders share a depot and a destination station. Every vehicle can carry any singleton rider with any two-person family and collect them in either order. With K vehicles and K requests of each size this yields at least 2K³ changeable directed vehicle pickup arcs. Submit the full `feeder_schedule`; the checker verifies capacities, pickup windows, station arrival times and ridesharing costs.

---

<a name="chinese"></a>

# 按乘客服务偏好安排首公里拼车

[English](#english) · [简体中文](#chinese)

**P0081** · 公交与共享出行运营

**论文原名：** A math-heuristic and exact algorithm for first-mile ridesharing problem with passenger service quality preferences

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

拼车平台需要安排不同车型把所有乘客从各接客点送往同一车站，决定启用车辆、乘客分组、接送顺序和时间。每位乘客只能由一辆车承接，车辆不能超员，并须满足准备时间、最早接客时间和最晚到站要求。乘客还对同乘人数与乘车时长有偏好，超出偏好会产生费用，高优先乘客的惩罚更高。平台希望兼顾行驶、用车成本与服务体验。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

He, Ping; Jin, Jian Gang; Trépanier, Martin; Schulte, Frederik. (2024). A math-heuristic and exact algorithm for first-mile ridesharing problem with passenger service quality preferences. Transportation Research Part E: Logistics and Transportation Review, 192, Article 103749. [DOI: 10.1016/j.tre.2024.103749](https://doi.org/10.1016/j.tre.2024.103749)

```bibtex
@article{P0081,
  author = {He, Ping and Jin, Jian Gang and Tr{\'{e}}panier, Martin and Schulte, Frederik},
  title = {{A math-heuristic and exact algorithm for first-mile ridesharing problem with passenger service quality preferences}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2024},
  volume = {192},
  pages = {103749},
  doi = {10.1016/j.tre.2024.103749},
  url = {https://doi.org/10.1016/j.tre.2024.103749}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2024.103749) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2024.103749)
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

所有接驳车在同一停车场出发，搭载一位单人乘客和一个双人家庭前往同一车站。每辆三座车都可以服务任意单人与任意家庭，并可交换接人顺序。给定 K 辆车与各 K 组单人和家庭，原模型至少有 2K³ 个实际可选的、有方向的车辆接驳弧。完整方案沿用 `feeder_schedule`，验解器检查车辆容量、接人时间窗、到站时间与拼车成本。
