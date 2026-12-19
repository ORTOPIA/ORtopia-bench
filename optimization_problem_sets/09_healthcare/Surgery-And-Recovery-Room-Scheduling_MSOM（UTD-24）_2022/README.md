<a name="english"></a>

# No-Wait Surgery Scheduling with Fixed Operating and Recovery Capacity

[English](#english) · [简体中文](#chinese)

**P0012** · Healthcare

**Source paper:** Adaptive Capacity Planning for Ambulatory Surgery Centers

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0012 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0012 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An ambulatory surgery center assigns rooms and start times for all patients using fixed numbers of operating and recovery rooms. Recovery must begin immediately when surgery finishes, so the two stages must be coordinated without an intervening wait. Rooms cannot serve patients simultaneously, each service must run for its full duration, and all treatment must finish within the planning horizon. The center schedules room use to reduce overtime beyond normal closing time. Capacity charges remain payable for the fixed rooms even when some are not used.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Youn, Seokjun; Geismar, H. Neil; Sriskandarajah, Chelliah; Tiwari, Vikram. (2022). Adaptive Capacity Planning for Ambulatory Surgery Centers. Manufacturing & Service Operations Management, 24(6), 3135–3157. [DOI: 10.1287/msom.2022.1109](https://doi.org/10.1287/msom.2022.1109)

```bibtex
@article{P0012,
  author = {Youn, Seokjun and Geismar, H. Neil and Sriskandarajah, Chelliah and Tiwari, Vikram},
  title = {{Adaptive Capacity Planning for Ambulatory Surgery Centers}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2022},
  volume = {24},
  number = {6},
  pages = {3135--3157},
  doi = {10.1287/msom.2022.1109},
  url = {https://doi.org/10.1287/msom.2022.1109}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2022.1109) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2022.1109) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/msom.2022.1109)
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
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. For each patient and stage, enter the room and start time. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

## Decisions and verification for large instances

All patients share the same operating and recovery rooms for the day. Recovery starts immediately after surgery. The decision count includes feasible patient, room and start-time bookings. For an input with `surgery_primal_layout`, submit `surgery_primal` and a numeric `objective`. The string contains every coordinate in `surgery_layout` order as little-endian float64 values, compressed with zlib and encoded in Base64. The checker recomputes room occupancy, immediate transfers and overtime.

---

<a name="chinese"></a>

# 固定手术室与恢复室容量下的无等待手术安排

[English](#english) · [简体中文](#chinese)

**P0012** · 医疗

**论文原名：** Adaptive Capacity Planning for Ambulatory Surgery Centers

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

日间手术中心要在既定数量的手术室和恢复室中，为当天全部患者分配房间并安排开始时间。每位患者完成手术后必须立即进入恢复阶段，不能等待空房，因此两个阶段需要同步衔接。各房间同时只能服务一人，患者要连续完成所需服务，并在计划结束前完成全部流程。中心在这些容量与时间要求下安排房间使用，尽量降低超过正常下班时间的加班费用，既定房间的容量费用仍照常计入。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Youn, Seokjun; Geismar, H. Neil; Sriskandarajah, Chelliah; Tiwari, Vikram. (2022). Adaptive Capacity Planning for Ambulatory Surgery Centers. Manufacturing & Service Operations Management, 24(6), 3135–3157. [DOI: 10.1287/msom.2022.1109](https://doi.org/10.1287/msom.2022.1109)

```bibtex
@article{P0012,
  author = {Youn, Seokjun and Geismar, H. Neil and Sriskandarajah, Chelliah and Tiwari, Vikram},
  title = {{Adaptive Capacity Planning for Ambulatory Surgery Centers}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2022},
  volume = {24},
  number = {6},
  pages = {3135--3157},
  doi = {10.1287/msom.2022.1109},
  url = {https://doi.org/10.1287/msom.2022.1109}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/msom.2022.1109) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/msom.2022.1109) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/msom.2022.1109)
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
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。本题按患者和阶段填写房间及开始时间。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->

## 大实例的决策与验解

同一天的手术室和复苏室由全部患者共享。患者接受完手术即转入复苏室。每例按患者、房间和可行开工时段统计原模型的预订变量。带有 `surgery_primal_layout` 的输入采用 `surgery_primal` 和数值 `objective`。该字符串依次包含 `surgery_layout` 返回的全部原始坐标，以小端 float64 排列，经 zlib 压缩和 Base64 编码。验解器复算房间占用、无等待转运和加班费用。
