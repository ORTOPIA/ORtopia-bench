<a name="english"></a>

# Rail Service Recovery with Short Turnbacks and Persistent Passenger Queues

[English](#english) · [简体中文](#chinese)

**P0092** · Urban Rail Transit

**Source paper:** Adaptive rescheduling of rail transit services with short-turnings under disruptions via a multi-agent deep reinforcement learning approach

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0092 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0092 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

After a rail disruption, the operator schedules short-turn services, full-line recovery, departures, and physical train assignments. Services must avoid the blocked section and respect turning-facility occupancy, train availability, and safety headways. Platform queues and onboard destinations are carried forward explicitly, with passengers left waiting when capacity is insufficient. Recovery must meet the prescribed normal-service reference without erasing residual queues. The objective combines passenger waiting, energy, operating, and short-turning costs during the recovery period.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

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

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2024.103067) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2024.103067)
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

The large cases extend the same 16-station line and 47 trainsets to a continuous track renewal. Both trainsets and waiting passengers carry through each day until each direction recovers the original reference timetable. Two of the four travel markets cross the closed section. Use `--scale large --size 4 --outage-days 2200` for the first case size. Submit actual service departure times, vehicles and phases in `rail_primal`. The checker replays demand, operating costs and both recovery conditions. The direct count covers service headways that actually differ between two feasible timetables.

---

<a name="chinese"></a>

# 保留乘客积压队列的轨道中断短折返恢复调度

[English](#english) · [简体中文](#chinese)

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

![P0092 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0092 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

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

大实例是单线路长期封锁的耦合扩展。线路仍有 16 站和 47 组车，每天继续使用前一日的车底和旅客队列，直至双向恢复原参照班表。四组客流中有两组经过封锁区段。用 `--scale large --size 4 --outage-days 2200` 重现第一例的尺寸。提交 `rail_primal` 中每班的实际发车时刻、车号和阶段，验解器按原式重算客流、成本与恢复条件。直接决策只计在两个可行班表间实际不同的逐班发车间隔。
