<a name="english"></a>

# Passenger Queues and Vehicle-Chaining Times for Booked Bus Service

[English](#english) · [简体中文](#chinese)

**P0110** · Public Transit and Shared Mobility

**Source paper:** Real-time scheduling optimization for autonomous public transport vehicles to meet booking demands

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0110 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

The three large cases schedule 2,500, 2,501 and 2,502 consecutive trips on one route. A 16-vehicle fleet shares a depot where a vehicle can wait up to 72 hours before its next assignment. Every counted connection can appear in a complete feasible fleet schedule. The generator searches timetables and passenger assignments, then solves the vehicle matching for the attained timetable in Gurobi. Global timetable optimality remains open. Reproduce the first case with `python generator.py --level large --size 466 --trips 2500 --weekend-depot --seed 20261122 --time-limit 3600 --out generated/I001`.

A reservation-based bus operator sets stop arrival and departure times for fixed round trips and links those trips into duties for a limited fleet. Boarding gives priority to reservations, then arrival order, while passengers remain queued if seats are unavailable. Actual boarding and alighting volumes determine dwell times. All passengers must complete their journeys within capacity, headway, operating-horizon, and layover requirements. The plan balances passenger waiting, regular departures, and useful connections between vehicle duties.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Cao, Zhichao; (Avi) Ceder, Avishai; Zhang, Silin. (2025). Real-time scheduling optimization for autonomous public transport vehicles to meet booking demands. Transportation Research Part E: Logistics and Transportation Review, 200, Article 104202. [DOI: 10.1016/j.tre.2025.104202](https://doi.org/10.1016/j.tre.2025.104202)

```bibtex
@article{P0110,
  author = {Cao, Zhichao and (Avi) Ceder, Avishai and Zhang, Silin},
  title = {{Real-time scheduling optimization for autonomous public transport vehicles to meet booking demands}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2025},
  volume = {200},
  pages = {104202},
  doi = {10.1016/j.tre.2025.104202},
  url = {https://doi.org/10.1016/j.tre.2025.104202}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2025.104202) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2025.104202)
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

# 预约公交的乘客排队与车辆接续时刻

[English](#english) · [简体中文](#chinese)

**P0110** · 公交与共享出行运营

**论文原名：** Real-time scheduling optimization for autonomous public transport vehicles to meet booking demands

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

三个大实例在同一条线路连续安排 2,500、2,501、2,502 个班次，16 辆车共用同一车场。两次运营任务之间最多可以在车场停留 72 小时。每条纳入计数的接续都能出现在满足车队数量限制的完整排班中。生成器沿用客流与时刻表搜索，然后由 Gurobi 求解该时刻表下的车辆接续匹配。全局时刻表最优性尚未证明。可用 `python generator.py --level large --size 466 --trips 2500 --weekend-depot --seed 20261122 --time-limit 3600 --out generated/I001` 重新生成第一个大实例。

预约公交运营者需要为既定往返班次安排各站到发时刻，并将班次衔接成有限车辆能够执行的任务链。乘客按预约优先、到达先后排队，容量不足时留到后续班次；实际上下客人数又会影响停站时间。方案必须同时满足车辆容量、班次间隔、运营结束时间和接续停场要求，确保所有乘客完成出行，并兼顾候车时间、班距稳定和有效车辆接续。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Cao, Zhichao; (Avi) Ceder, Avishai; Zhang, Silin. (2025). Real-time scheduling optimization for autonomous public transport vehicles to meet booking demands. Transportation Research Part E: Logistics and Transportation Review, 200, Article 104202. [DOI: 10.1016/j.tre.2025.104202](https://doi.org/10.1016/j.tre.2025.104202)

```bibtex
@article{P0110,
  author = {Cao, Zhichao and (Avi) Ceder, Avishai and Zhang, Silin},
  title = {{Real-time scheduling optimization for autonomous public transport vehicles to meet booking demands}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2025},
  volume = {200},
  pages = {104202},
  doi = {10.1016/j.tre.2025.104202},
  url = {https://doi.org/10.1016/j.tre.2025.104202}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2025.104202) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2025.104202)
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
