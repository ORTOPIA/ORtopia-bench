<a name="english"></a>

# Advance Actions and Information Acquisition Under Uncertain Costs

[English](#english) · [简体中文](#chinese)

**P0044** · General Optimization and Network Modeling

**Source paper:** Robust Optimization with Decision-Dependent Information Discovery

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0044 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An organization faces uncertain operating costs and must choose advance actions, information to acquire, and a collection of subsequent action plans. All plans share the initial actions and information choices, but their later actions may differ. Each plan must remain within the permitted choices and resource limits. Information acquisition affects how uncertain costs are assessed, and the organization also chooses how the prepared plans are weighted in the overall arrangement. Its objective is to reduce the combined cost assessment within the specified uncertainty framework.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Vayanos, Phebe; Georghiou, Angelos; Yu, Han. (2026). Robust Optimization with Decision-Dependent Information Discovery. Management Science, 72(2), 1509–1528. [DOI: 10.1287/mnsc.2021.00160](https://doi.org/10.1287/mnsc.2021.00160)

```bibtex
@article{P0044,
  author = {Vayanos, Phebe and Georghiou, Angelos and Yu, Han},
  title = {{Robust Optimization with Decision-Dependent Information Discovery}},
  journal = {Management Science},
  year = {2026},
  volume = {72},
  number = {2},
  pages = {1509--1528},
  doi = {10.1287/mnsc.2021.00160},
  url = {https://doi.org/10.1287/mnsc.2021.00160}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/mnsc.2021.00160) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/mnsc.2021.00160)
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

# 费用不确定时的事先行动与信息获取安排

[English](#english) · [简体中文](#chinese)

**P0044** · 通用优化与网络建模

**论文原名：** Robust Optimization with Decision-Dependent Information Discovery

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 1 页](assets/mathematical_model_zh/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

一个组织面临费用尚不确定的运营决策，需要同时选择现在采取哪些行动、获取哪些信息，并预备一组后续行动方案。所有方案共用事先行动和信息获取决定，后续行动则可以不同，但每个方案都必须遵守规定的可选范围和资源限额。获取的信息会改变对不确定费用的评估，组织还需协调各预备方案在整体安排中的权重。目标是在给定不确定范围内降低共同的费用评估值。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Vayanos, Phebe; Georghiou, Angelos; Yu, Han. (2026). Robust Optimization with Decision-Dependent Information Discovery. Management Science, 72(2), 1509–1528. [DOI: 10.1287/mnsc.2021.00160](https://doi.org/10.1287/mnsc.2021.00160)

```bibtex
@article{P0044,
  author = {Vayanos, Phebe and Georghiou, Angelos and Yu, Han},
  title = {{Robust Optimization with Decision-Dependent Information Discovery}},
  journal = {Management Science},
  year = {2026},
  volume = {72},
  number = {2},
  pages = {1509--1528},
  doi = {10.1287/mnsc.2021.00160},
  url = {https://doi.org/10.1287/mnsc.2021.00160}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/mnsc.2021.00160) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/mnsc.2021.00160)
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
