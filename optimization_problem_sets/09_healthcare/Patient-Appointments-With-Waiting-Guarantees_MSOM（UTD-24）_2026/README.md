<a name="english"></a>

# Appointment Scheduling with Attendance Uncertainty and Waiting Guarantees

[English](#english) · [简体中文](#chinese)

**P0023** · Healthcare

**Source paper:** Robust Appointment Scheduling with Waiting Time Guarantees

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0023 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0023 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A clinic chooses patient order and appointment times before learning who will attend. Each patient has a specified service duration and a promised maximum wait, and the schedule is evaluated using the prescribed attendance count and assessment cases. Closely spaced appointments can create excessive waiting, while wider spacing leaves staff idle and may extend the session. The clinic must honor individual waiting guarantees while minimizing a common upper limit on idle-time and overtime costs across those cases, balancing service commitments against staff utilization.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Bauerhenne, Carolin; Kolisch, Rainer; Schulz, Andreas S. (2026). Robust Appointment Scheduling with Waiting Time Guarantees. Manufacturing & Service Operations Management, 28(3), 995–1009. [DOI: 10.1287/msom.2024.0852](https://doi.org/10.1287/msom.2024.0852)

```bibtex
@article{P0023,
  author = {Bauerhenne, Carolin and Kolisch, Rainer and Schulz, Andreas S.},
  title = {{Robust Appointment Scheduling with Waiting Time Guarantees}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2026},
  volume = {28},
  number = {3},
  pages = {995--1009},
  doi = {10.1287/msom.2024.0852},
  url = {https://doi.org/10.1287/msom.2024.0852}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2024.0852) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2024.0852)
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

One clinic calendar assigns each attending patient to one position. Each patient-position pair represents a binary assignment in the original model. The native model jointly handles the permutation and idle-time allocation. For an input with `permutation_calendar_layout`, submit a string `appointment_policy` and a numeric `objective`. The string encodes a JSON object with `order`, a permutation of the one-based patient IDs, and `appointments`, the n position times followed by the closing time. The checker reconstructs attendance, completions, idle intervals and breakpoints and enforces each individual waiting guarantee.

---

<a name="chinese"></a>

# 带到诊不确定性与等待承诺的预约安排

[English](#english) · [简体中文](#chinese)

**P0023** · 医疗

**论文原名：** Robust Appointment Scheduling with Waiting Time Guarantees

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

门诊需要在患者是否到诊尚不确定时，提前安排就诊顺序和预约时间。每位患者有给定的服务时长与最长等待承诺，门诊依据规定的到诊人数和评估情形检查服务衔接。排得过密会使后续患者等待过久，排得过松则增加医护空闲，还可能让诊程超时。门诊要在兑现个人等待承诺的同时，压低各评估情形共同适用的空闲与超时费用上界，形成兼顾服务保证和人员使用的预约表。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Bauerhenne, Carolin; Kolisch, Rainer; Schulz, Andreas S. (2026). Robust Appointment Scheduling with Waiting Time Guarantees. Manufacturing & Service Operations Management, 28(3), 995–1009. [DOI: 10.1287/msom.2024.0852](https://doi.org/10.1287/msom.2024.0852)

```bibtex
@article{P0023,
  author = {Bauerhenne, Carolin and Kolisch, Rainer and Schulz, Andreas S.},
  title = {{Robust Appointment Scheduling with Waiting Time Guarantees}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2026},
  volume = {28},
  number = {3},
  pages = {995--1009},
  doi = {10.1287/msom.2024.0852},
  url = {https://doi.org/10.1287/msom.2024.0852}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/msom.2024.0852) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/msom.2024.0852)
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

同一门诊日程为每位患者安排一个预约位置，所有患者均出席。核算直接决策时，每个患者与每个位置对应原模型的一个二元排位变量。原生求解联合处理排位及空闲时段分配。带有 `permutation_calendar_layout` 的输入接受字符串 `appointment_policy` 和数值 `objective`。字符串内部是一个含 `order` 和 `appointments` 的 JSON 对象。前者是从 1 开始的患者编号排列，后者按预约位置给出 n 个时刻并附门诊结束时刻。验解器依照原式恢复出席、完诊、空闲与断点，并核查每位患者的等待上界。
