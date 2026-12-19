<a name="english"></a>

# Assessing Bounded Operating Plans with Fixed Reference Ranges

[English](#english) · [简体中文](#chinese)

**P0197** · General Optimization and Network Modeling

**Source paper:** Strong Partitioning and a Machine Learning Approximation for Accelerating the Global Optimization of Nonconvex Quadratically Constrained Quadratic Programs

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0197 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0197 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A planning team selects operating levels for a set of interacting activities. Each activity has an allowed range, and its level affects both direct costs and the costs and resource use arising from interactions with other activities. The team uses predefined reference intervals to approximate these interactions, keeping the interval selected for each activity consistent across assessments. The objective is to choose a low-cost overall allocation while satisfying the specified limits on the activities.
<!-- benchmark:scenario-summary:end -->

[Feasible solutions and lower bounds for large instance I013](validation/)

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Kannan, Rohit; Nagarajan, Harsha; Deka, Deepjyoti. (2026). Strong Partitioning and a Machine Learning Approximation for Accelerating the Global Optimization of Nonconvex Quadratically Constrained Quadratic Programs. INFORMS Journal on Computing, 38(5), 1323–1343. [DOI: 10.1287/ijoc.2023.0424](https://doi.org/10.1287/ijoc.2023.0424)

```bibtex
@article{P0197,
  author = {Kannan, Rohit and Nagarajan, Harsha and Deka, Deepjyoti},
  title = {{Strong Partitioning and a Machine Learning Approximation for Accelerating the Global Optimization of Nonconvex Quadratically Constrained Quadratic Programs}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  volume = {38},
  number = {5},
  pages = {1323--1343},
  doi = {10.1287/ijoc.2023.0424},
  url = {https://doi.org/10.1287/ijoc.2023.0424}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2023.0424) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2023.0424)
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

# 利用固定参考区间评估有界作业方案

[English](#english) · [简体中文](#chinese)

**P0197** · 通用优化与网络建模

**论文原名：** Strong Partitioning and a Machine Learning Approximation for Accelerating the Global Optimization of Nonconvex Quadratically Constrained Quadratic Programs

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

规划团队为一组相互影响的活动安排投入水平。每项活动都有允许的投入范围，各种投入不仅直接产生成本，也会通过活动之间的相互作用影响整体费用和资源占用。团队依据事先给定的参考区间，近似评估这些相互作用，并要求同一活动在不同评估中采用一致的区间。目标是在满足各项活动额度限制的条件下，选择总体费用较低的投入安排。
<!-- benchmark:scenario-summary:end -->

[大规模实例 I013 的可行解和下界记录](validation/)

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Kannan, Rohit; Nagarajan, Harsha; Deka, Deepjyoti. (2026). Strong Partitioning and a Machine Learning Approximation for Accelerating the Global Optimization of Nonconvex Quadratically Constrained Quadratic Programs. INFORMS Journal on Computing, 38(5), 1323–1343. [DOI: 10.1287/ijoc.2023.0424](https://doi.org/10.1287/ijoc.2023.0424)

```bibtex
@article{P0197,
  author = {Kannan, Rohit and Nagarajan, Harsha and Deka, Deepjyoti},
  title = {{Strong Partitioning and a Machine Learning Approximation for Accelerating the Global Optimization of Nonconvex Quadratically Constrained Quadratic Programs}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  volume = {38},
  number = {5},
  pages = {1323--1343},
  doi = {10.1287/ijoc.2023.0424},
  url = {https://doi.org/10.1287/ijoc.2023.0424}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2023.0424) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2023.0424)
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
