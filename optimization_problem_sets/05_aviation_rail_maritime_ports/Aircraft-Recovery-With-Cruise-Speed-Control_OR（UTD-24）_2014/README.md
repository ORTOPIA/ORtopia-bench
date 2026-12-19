<a name="english"></a>

# Aircraft types, cruise speeds and swaps after flight disruption

[English](#english) · [简体中文](#chinese)

**P0179** · Aviation, Railways and Maritime Ports

**Source paper:** Aircraft Rescheduling with Cruise Speed Control

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0179 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0179 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

Following a flight disruption, an airline reassigns aircraft types, departure delays, and cruise speeds, and may exchange aircraft between eligible flight chains. Flying faster can reduce arrival delay but changes fuel use and emissions, while aircraft exchanges affect subsequent connections. The recovery plan must satisfy speed and delay bounds, turnaround requirements, and a limit on additional emissions. The airline minimizes the combined assessment of arrival delay, fuel and carbon, aircraft exchanges, and specified passenger costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Aktürk, M. Selim; Atamtürk, Alper; Gürel, Sinan. (2014). Aircraft Rescheduling with Cruise Speed Control. Operations Research, 62(4), 829–845. [DOI: 10.1287/opre.2014.1279](https://doi.org/10.1287/opre.2014.1279)

```bibtex
@article{P0179,
  author = {Akt{\"{u}}rk, M. Selim and Atamt{\"{u}}rk, Alper and G{\"{u}}rel, Sinan},
  title = {{Aircraft Rescheduling with Cruise Speed Control}},
  journal = {Operations Research},
  year = {2014},
  volume = {62},
  number = {4},
  pages = {829--845},
  doi = {10.1287/opre.2014.1279},
  url = {https://doi.org/10.1287/opre.2014.1279}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2014.1279) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2014.1279)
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

# 航班扰动后的机型分配、巡航速度与飞机交换

[English](#english) · [简体中文](#chinese)

**P0179** · 民航、铁路与海运港口

**论文原名：** Aircraft Rescheduling with Cruise Speed Control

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

航班受到扰动后，航空公司需要重新安排机型、出发延误和巡航速度，并在允许的飞行链之间选择飞机交换。提高速度可能缩短到达延误，却会改变燃油消耗和排放；交换飞机也会影响后续班次衔接。方案必须满足速度与延误范围、过站时间和增量排放上限。航空公司希望综合降低到达延误、燃油与碳排放、飞机交换及给定旅客费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Aktürk, M. Selim; Atamtürk, Alper; Gürel, Sinan. (2014). Aircraft Rescheduling with Cruise Speed Control. Operations Research, 62(4), 829–845. [DOI: 10.1287/opre.2014.1279](https://doi.org/10.1287/opre.2014.1279)

```bibtex
@article{P0179,
  author = {Akt{\"{u}}rk, M. Selim and Atamt{\"{u}}rk, Alper and G{\"{u}}rel, Sinan},
  title = {{Aircraft Rescheduling with Cruise Speed Control}},
  journal = {Operations Research},
  year = {2014},
  volume = {62},
  number = {4},
  pages = {829--845},
  doi = {10.1287/opre.2014.1279},
  url = {https://doi.org/10.1287/opre.2014.1279}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2014.1279) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2014.1279)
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
