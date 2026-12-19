<a name="english"></a>

# Electric bus duties, charging and local energy investment

[English](#english) · [简体中文](#chinese)

**P0173** · Public Transit and Shared Mobility

Energy and Infrastructure. Plan charging infrastructure and local energy-system investments jointly with bus service schedules.

**Source paper:** Integrated optimization of charging infrastructure, electric bus scheduling and energy systems

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0173 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A bus operator coordinates fixed-trip vehicle duties, terminal and depot charging, and investments in chargers, solar generation, and storage. Vehicle and charging schedules are shared across weather scenarios, while energy supply adapts to solar availability. Battery limits, charger occupancy, site power capacity, and grid-operating requirements must all hold, and buses need replenishment after returning to the depot. The operator balances vehicle and infrastructure investment against expected electricity purchases to reduce total cost.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Najafi, Arsalan; Gao, Kun; Parishwad, Omkar; Tsaousoglou, Georgios; Jin, Sheng; Yi, Wen. (2025). Integrated optimization of charging infrastructure, electric bus scheduling and energy systems. Transportation Research Part D: Transport and Environment, 141, Article 104664. [DOI: 10.1016/j.trd.2025.104664](https://doi.org/10.1016/j.trd.2025.104664)

```bibtex
@article{P0173,
  author = {Najafi, Arsalan and Gao, Kun and Parishwad, Omkar and Tsaousoglou, Georgios and Jin, Sheng and Yi, Wen},
  title = {{Integrated optimization of charging infrastructure, electric bus scheduling and energy systems}},
  journal = {Transportation Research Part D: Transport and Environment},
  year = {2025},
  volume = {141},
  pages = {104664},
  doi = {10.1016/j.trd.2025.104664},
  url = {https://doi.org/10.1016/j.trd.2025.104664}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trd.2025.104664) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trd.2025.104664)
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

One bus timetable and a shared investment plan cover two charging sites. Solar histories differ at the first observed time slot. At each site, charging and discharging can both be chosen at each time in each history, subject to battery capacity, closing energy, grid flow and voltage limits. Large cases use the original `--weather-scenarios` option and retain enough precision to distinguish adjacent irradiance observations.

---

<a name="chinese"></a>

# 电动公交接续充电与站点能源投资

[English](#english) · [简体中文](#chinese)

**P0173** · 公交与共享出行运营

能源与基础设施。与公交班次共同规划充电设施和本地能源系统投资。

**论文原名：** Integrated optimization of charging infrastructure, electric bus scheduling and energy systems

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0173 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

公交运营商需要在完成固定班次的同时，联合安排电动车辆接续、终端及车库充电，并投资充电桩、光伏和储能。车辆和充电计划在不同天气情景下保持一致，站点能源供给可以随光伏条件调整。方案必须满足电量、充电位、站点功率和电网运行限制，车辆回库后还要补足电量。目标是在车辆与设施投入和预期购电费用之间取得较低的总成本。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Najafi, Arsalan; Gao, Kun; Parishwad, Omkar; Tsaousoglou, Georgios; Jin, Sheng; Yi, Wen. (2025). Integrated optimization of charging infrastructure, electric bus scheduling and energy systems. Transportation Research Part D: Transport and Environment, 141, Article 104664. [DOI: 10.1016/j.trd.2025.104664](https://doi.org/10.1016/j.trd.2025.104664)

```bibtex
@article{P0173,
  author = {Najafi, Arsalan and Gao, Kun and Parishwad, Omkar and Tsaousoglou, Georgios and Jin, Sheng and Yi, Wen},
  title = {{Integrated optimization of charging infrastructure, electric bus scheduling and energy systems}},
  journal = {Transportation Research Part D: Transport and Environment},
  year = {2025},
  volume = {141},
  pages = {104664},
  doi = {10.1016/j.trd.2025.104664},
  url = {https://doi.org/10.1016/j.trd.2025.104664}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trd.2025.104664) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trd.2025.104664)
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

一套共同的公交运行图和光储投资同时服务两个充电场地。阳照情景在第一个时段就有不同的观测值。两处电池在每个情景、每个时段均可选择充电或放电，且持续满足容量、期末电量、配电潮流与电压约束。大例使用原 `--weather-scenarios` 参数扩大观测数量，并保留区分相邻观测所需的小数位数。
