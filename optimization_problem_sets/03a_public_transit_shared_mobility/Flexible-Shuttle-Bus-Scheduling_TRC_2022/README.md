<a name="english"></a>

# Shuttle trips, passenger assignments and station times

[English](#english) · [简体中文](#chinese)

**P0270** · Public Transit and Shared Mobility

**Source paper:** Joint optimization of timetabling, vehicle scheduling, and ride-matching in a flexible multi-type shuttle bus system

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0270 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A shuttle operator assigns trips, vehicles, and station arrival and departure times using the current states of idle, stopped, and moving vehicles. Existing passengers remain on their current vehicle and trip, while new passengers cannot board at stops the vehicle has already passed. Capacity, boarding and alighting time, travel-speed bounds, dwell limits, and turnaround requirements constrain the plan. The objective combines new passengers’ waiting time, all passengers’ riding time, and the cost of activated trips.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Wu, Mian; Yu, Chunhui; Ma, Wanjing; An, Kun; Zhong, Zhihua. (2022). Joint optimization of timetabling, vehicle scheduling, and ride-matching in a flexible multi-type shuttle bus system. Transportation Research Part C: Emerging Technologies, 139, Article 103657. [DOI: 10.1016/j.trc.2022.103657](https://doi.org/10.1016/j.trc.2022.103657)

```bibtex
@article{P0270,
  author = {Wu, Mian and Yu, Chunhui and Ma, Wanjing and An, Kun and Zhong, Zhihua},
  title = {{Joint optimization of timetabling, vehicle scheduling, and ride-matching in a flexible multi-type shuttle bus system}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2022},
  volume = {139},
  pages = {103657},
  doi = {10.1016/j.trc.2022.103657},
  url = {https://doi.org/10.1016/j.trc.2022.103657}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2022.103657) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2022.103657)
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


The large tier covers one shared departure window, a three-stop line and one standby fleet. All passenger groups compete for bus capacity. A reference solve calibrates each bus to its observed maximum load. The final dispatch is solved using the remaining time of the same per-case budget. Original passenger assignments, trip events, dwell and wait times are independently replayed. Nonzero original variables are listed in nonzero_values under default_zero_named_v1.

---

<a name="chinese"></a>

# 接驳车的班次、乘客匹配与站点时刻

[English](#english) · [简体中文](#chinese)

**P0270** · 公交与共享出行运营

**论文原名：** Joint optimization of timetabling, vehicle scheduling, and ride-matching in a flexible multi-type shuttle bus system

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

接驳车运营方根据车辆当前空闲、停站或行驶状态，为新请求和已在车乘客安排班次、车辆匹配及各站到离时刻。已在车乘客保持原车原趟，新乘客不能被安排到车辆已驶过的上车站。计划须满足座位容量、上下车耗时、站间速度范围、最长停站时间和班次周转衔接。目标是降低新乘客等待、全部乘客乘车时间与启用班次费用的加权总和。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Wu, Mian; Yu, Chunhui; Ma, Wanjing; An, Kun; Zhong, Zhihua. (2022). Joint optimization of timetabling, vehicle scheduling, and ride-matching in a flexible multi-type shuttle bus system. Transportation Research Part C: Emerging Technologies, 139, Article 103657. [DOI: 10.1016/j.trc.2022.103657](https://doi.org/10.1016/j.trc.2022.103657)

```bibtex
@article{P0270,
  author = {Wu, Mian and Yu, Chunhui and Ma, Wanjing and An, Kun and Zhong, Zhihua},
  title = {{Joint optimization of timetabling, vehicle scheduling, and ride-matching in a flexible multi-type shuttle bus system}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2022},
  volume = {139},
  pages = {103657},
  doi = {10.1016/j.trc.2022.103657},
  url = {https://doi.org/10.1016/j.trc.2022.103657}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2022.103657) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2022.103657)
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


大实例为一个共同预约时段、三站线路和一支待发车队，乘客团组在车辆之间竞争容量。生成器先求参考调度，再按每辆车的实际最高载客量校准容量，用同一时限内的剩余时间重新求解。检查器使用原始变量核验团组分配、实际行程、停站和等待时间。default_zero_named_v1 将非零原变量保存在 nonzero_values。
