<a name="english"></a>

# Flight Timing with Airport and Enroute Capacity Limits

[English](#english) · [简体中文](#chinese)

**P0071** · Aviation, Railways and Maritime Ports

**Source paper:** The Air Traffic Flow Management Problem with Enroute Capacities

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0071 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

Air traffic managers schedule flight departures, entry into successive airspace sectors, and airport arrivals along routes that have already been fixed. Airports limit the number of takeoffs and landings they can handle in each period, and airspace sectors limit how many flights can occupy them simultaneously. Allowed time windows, travel times between successive stages, and aircraft turnaround requirements must also be respected. The objective is to coordinate ground waiting and airborne operations to reduce total delay costs.
<!-- benchmark:scenario-summary:end -->


The three calendars schedule 333,340, 333,341 and 333,342 flights. Each flight can change its takeoff, shared-sector entry and landing, yielding 1,000,020, 1,000,023 and 1,000,026 adjustable operational events. Gurobi retains the original cumulative binary formulation. Its matrices are partitioned only where the possible takeoff, arrival and sector-occupancy windows across the boundary are disjoint on each resource. The entire calendar is replayed against both airports, sector occupancy, travel times and objective. Three alternative schedules move just takeoffs, just sector entries or just landings.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Bertsimas, Dimitris; Patterson, Sarah Stock. (1998). The Air Traffic Flow Management Problem with Enroute Capacities. Operations Research, 46(3), 406–422. [DOI: 10.1287/opre.46.3.406](https://doi.org/10.1287/opre.46.3.406)

```bibtex
@article{P0071,
  author = {Bertsimas, Dimitris and Patterson, Sarah Stock},
  title = {{The Air Traffic Flow Management Problem with Enroute Capacities}},
  journal = {Operations Research},
  year = {1998},
  volume = {46},
  number = {3},
  pages = {406--422},
  doi = {10.1287/opre.46.3.406},
  url = {https://doi.org/10.1287/opre.46.3.406}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.46.3.406) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.46.3.406)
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

# 同时考虑机场与航路容量的航班时刻安排

[English](#english) · [简体中文](#chinese)

**P0071** · 民航、铁路与海运港口

**论文原名：** The Air Traffic Flow Management Problem with Enroute Capacities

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

空中交通管理部门需要在航路已经确定的情况下，为各航班安排起飞、进入沿途空域和到达机场的时刻。机场每个时段可处理的起降数量有限，各航路扇区也限制同时容纳的航班数量。安排还必须满足沿途飞行时间、允许通过的时间窗口，以及同一飞机执行前后航班的周转要求。管理部门希望协调地面等待与空中运行，降低全部航班的延误费用。
<!-- benchmark:scenario-summary:end -->


三个大实例在同一日历中安排 333,340、333,341、333,342 架航班，每架可分别调整起飞、进入共享扇区、降落三个时刻，共有 1,000,020、1,000,023、1,000,026 个实际可调的事件。生成器保留原模型的累计到达二进制变量，只有在前后航班的起飞、到达和扇区占用时窗完全没有重叠时才把 Gurobi 矩阵拆开求解。全日历再次核对两座机场容量、扇区占用、飞行时间与目标。三个替代班表分别只调整起飞、入扇区或降落时刻。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Bertsimas, Dimitris; Patterson, Sarah Stock. (1998). The Air Traffic Flow Management Problem with Enroute Capacities. Operations Research, 46(3), 406–422. [DOI: 10.1287/opre.46.3.406](https://doi.org/10.1287/opre.46.3.406)

```bibtex
@article{P0071,
  author = {Bertsimas, Dimitris and Patterson, Sarah Stock},
  title = {{The Air Traffic Flow Management Problem with Enroute Capacities}},
  journal = {Operations Research},
  year = {1998},
  volume = {46},
  number = {3},
  pages = {406--422},
  doi = {10.1287/opre.46.3.406},
  url = {https://doi.org/10.1287/opre.46.3.406}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.46.3.406) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.46.3.406)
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
