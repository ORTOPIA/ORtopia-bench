<a name="english"></a>

# Electric Bus Departures and Charging at One Terminal

[English](#english) · [简体中文](#chinese)

**P0114** · Public Transit and Shared Mobility

Energy and Infrastructure. Coordinate vehicle or flight service plans with replenishment plans, choosing charging times, durations, or energy quantities.

**Source paper:** A mixed-integer programming-based Q-learning approach for electric bus scheduling with multiple termini and service routes

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0114 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0114 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0114 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An electric-bus terminal assigns arriving vehicles to passenger services or empty movements during one rolling period and schedules charging. The number of departures determines each route’s headway and departure positions. Vehicles must be available before departure and have sufficient energy for their tasks. Charging uses fixed subperiods with limited simultaneous spaces. The terminal balances passenger-service and empty-movement targets, charging rewards, and energy shortfalls, while treating conditions at other terminals as given.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Yan, Yimo; Wen, Haomin; Deng, Yang; Chow, Andy H.F.; Wu, Qihao; Kuo, Yong-Hong. (2024). A mixed-integer programming-based Q-learning approach for electric bus scheduling with multiple termini and service routes. Transportation Research Part C: Emerging Technologies, 162, Article 104570. [DOI: 10.1016/j.trc.2024.104570](https://doi.org/10.1016/j.trc.2024.104570)

```bibtex
@article{P0114,
  author = {Yan, Yimo and Wen, Haomin and Deng, Yang and Chow, Andy H.F. and Wu, Qihao and Kuo, Yong-Hong},
  title = {{A mixed-integer programming-based Q-learning approach for electric bus scheduling with multiple termini and service routes}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {162},
  pages = {104570},
  doi = {10.1016/j.trc.2024.104570},
  url = {https://doi.org/10.1016/j.trc.2024.104570}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2024.104570) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2024.104570)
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

All buses share the departures on two routes and one charging pile. Every bus can operate either route at any of its headways. A charger reservation counts only if arrival, departure buffers and battery headroom admit a positive charge. Four complete schedules exercise both routes, first and last departures, and the shared pile.

---

<a name="chinese"></a>

# 单终点站一个滚动时段的电动公交发车与充电安排

[English](#english) · [简体中文](#chinese)

**P0114** · 公交与共享出行运营

能源与基础设施。联合选择车辆或飞行服务计划与补能计划，决定充电时机、时长或电量。

**论文原名：** A mixed-integer programming-based Q-learning approach for electric bus scheduling with multiple termini and service routes

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0114 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0114 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

一个电动公交终点站需要在当前滚动时段内，把到站车辆分配给不同线路的载客或空驶任务，同时安排补电。线路发车数量决定相应班距与发车位置，车辆必须到站后才能出发，并有足够电量完成所选任务。充电只能占用给定子时段，且同时使用的充电位有限。目标是在接近载客和空驶目标的同时鼓励补电、减少电量不足，其他终点站的安排作为已知条件。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Yan, Yimo; Wen, Haomin; Deng, Yang; Chow, Andy H.F.; Wu, Qihao; Kuo, Yong-Hong. (2024). A mixed-integer programming-based Q-learning approach for electric bus scheduling with multiple termini and service routes. Transportation Research Part C: Emerging Technologies, 162, Article 104570. [DOI: 10.1016/j.trc.2024.104570](https://doi.org/10.1016/j.trc.2024.104570)

```bibtex
@article{P0114,
  author = {Yan, Yimo and Wen, Haomin and Deng, Yang and Chow, Andy H.F. and Wu, Qihao and Kuo, Yong-Hong},
  title = {{A mixed-integer programming-based Q-learning approach for electric bus scheduling with multiple termini and service routes}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {162},
  pages = {104570},
  doi = {10.1016/j.trc.2024.104570},
  url = {https://doi.org/10.1016/j.trc.2024.104570}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2024.104570) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2024.104570)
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

所有公交车共享两条线路的发车位置和同一座充电桩。每辆车可以在任一线路上占用任一发车位置。充电预约的统计同时检查车辆到场、离场的时间缓冲和电池容量，只有能够实际获得正充电量的车次与充电时段才计入。四套完整调度验过两条线路首末班与充电桩。
