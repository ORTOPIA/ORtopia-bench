<a name="english"></a>

# Thermal generation, wind and storage dispatch

[English](#english) · [简体中文](#chinese)

**P0167** · Energy and Infrastructure

**Source paper:** Unit Commitment Problem with Energy Storage Under Correlated Renewables Uncertainty

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0167 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0167 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A power operator schedules thermal generation and storage over several periods using a supplied wind-power trajectory. Generators must respect output, ramping, and minimum operating or shutdown requirements. Storage has energy, power, and efficiency limits, while network flows must satisfy line capacities and nodal balances. Wind may be curtailed, and load reduction or surplus-generation disposal can incur penalties. The operator minimizes generation expense together with these balancing penalties over the full planning horizon.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Cordera, Felipe; Moreno, Rodrigo; Ordoñez, Fernando. (2023). Unit Commitment Problem with Energy Storage Under Correlated Renewables Uncertainty. Operations Research, 71(6), 1960–1977. [DOI: 10.1287/opre.2021.0211](https://doi.org/10.1287/opre.2021.0211)

```bibtex
@article{P0167,
  author = {Cordera, Felipe and Moreno, Rodrigo and Ordo{\~{n}}ez, Fernando},
  title = {{Unit Commitment Problem with Energy Storage Under Correlated Renewables Uncertainty}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {1960--1977},
  doi = {10.1287/opre.2021.0211},
  url = {https://doi.org/10.1287/opre.2021.0211}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2021.0211) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2021.0211)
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

# 火电、风电与储能协同调度

[English](#english) · [简体中文](#chinese)

**P0167** · 能源与基础设施

**论文原名：** Unit Commitment Problem with Energy Storage Under Correlated Renewables Uncertainty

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

电力运营商需要结合给定风电轨迹，安排多个时段的火电机组运行与储能充放电。机组要遵守出力、爬坡和最短开停机要求，储能受电量、功率和效率限制，电网还必须满足线路输送能力与各节点电力平衡。风电可以弃用，供需紧张或发电过剩时也有相应调整及惩罚。目标是在整个时域内降低发电费用与负荷削减、过剩发电处置的代价。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Cordera, Felipe; Moreno, Rodrigo; Ordoñez, Fernando. (2023). Unit Commitment Problem with Energy Storage Under Correlated Renewables Uncertainty. Operations Research, 71(6), 1960–1977. [DOI: 10.1287/opre.2021.0211](https://doi.org/10.1287/opre.2021.0211)

```bibtex
@article{P0167,
  author = {Cordera, Felipe and Moreno, Rodrigo and Ordo{\~{n}}ez, Fernando},
  title = {{Unit Commitment Problem with Energy Storage Under Correlated Renewables Uncertainty}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {1960--1977},
  doi = {10.1287/opre.2021.0211},
  url = {https://doi.org/10.1287/opre.2021.0211}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2021.0211) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2021.0211)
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
