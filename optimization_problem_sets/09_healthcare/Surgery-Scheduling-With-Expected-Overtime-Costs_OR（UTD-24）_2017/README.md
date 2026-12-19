<a name="english"></a>

# Coordinating Surgery, Anesthesiologist and Operating-Room Schedules

[English](#english) · [简体中文](#chinese)

**P0181** · Healthcare

**Source paper:** Integrated Anesthesiologist and Room Scheduling for Surgeries: Methodology and Application

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0181 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0181 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A hospital jointly plans a day’s surgeries, assigning compatible anesthesiologists and operating rooms, setting planned starts, and deciding which standby staff and rooms to activate. Surgeries sharing staff or rooms must follow consistent sequences. Several duration samples are used to assess actual starts and overtime, while initial assignments and ordering remain common across samples. The hospital seeks to minimize room-opening and staff-activation costs together with average overtime costs, subject to resource availability and timing requirements.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Rath, Sandeep; Rajaram, Kumar; Mahajan, Aman. (2017). Integrated Anesthesiologist and Room Scheduling for Surgeries: Methodology and Application. Operations Research, 65(6), 1460–1478. [DOI: 10.1287/opre.2017.1634](https://doi.org/10.1287/opre.2017.1634)

```bibtex
@article{P0181,
  author = {Rath, Sandeep and Rajaram, Kumar and Mahajan, Aman},
  title = {{Integrated Anesthesiologist and Room Scheduling for Surgeries: Methodology and Application}},
  journal = {Operations Research},
  year = {2017},
  volume = {65},
  number = {6},
  pages = {1460--1478},
  doi = {10.1287/opre.2017.1634},
  url = {https://doi.org/10.1287/opre.2017.1634}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2017.1634) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2017.1634)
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

# 手术、麻醉师与手术室联合排程

[English](#english) · [简体中文](#chinese)

**P0181** · 医疗

**论文原名：** Integrated Anesthesiologist and Room Scheduling for Surgeries: Methodology and Application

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

医院需要联合安排一天的手术，为每台手术选择兼容的麻醉师和手术室，确定计划开始时间，并决定启用哪些待命人员和房间。共用麻醉师或手术室的手术必须保持一致的先后顺序。手术持续时间按多个样本评估，实际开始和加班可以随样本变化，而初始分配和排序保持一致。医院希望在满足资源可用性与衔接要求的同时，降低房间、人员启用及平均加班费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Rath, Sandeep; Rajaram, Kumar; Mahajan, Aman. (2017). Integrated Anesthesiologist and Room Scheduling for Surgeries: Methodology and Application. Operations Research, 65(6), 1460–1478. [DOI: 10.1287/opre.2017.1634](https://doi.org/10.1287/opre.2017.1634)

```bibtex
@article{P0181,
  author = {Rath, Sandeep and Rajaram, Kumar and Mahajan, Aman},
  title = {{Integrated Anesthesiologist and Room Scheduling for Surgeries: Methodology and Application}},
  journal = {Operations Research},
  year = {2017},
  volume = {65},
  number = {6},
  pages = {1460--1478},
  doi = {10.1287/opre.2017.1634},
  url = {https://doi.org/10.1287/opre.2017.1634}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2017.1634) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2017.1634)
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
