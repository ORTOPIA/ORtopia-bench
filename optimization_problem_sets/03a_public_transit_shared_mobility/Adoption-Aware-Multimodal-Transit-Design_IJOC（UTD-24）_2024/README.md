<a name="english"></a>

# Multimodal Transit Network Design with Potential Rider Adoption

[English](#english) · [简体中文](#chinese)

**P0027** · Public Transit and Shared Mobility

**Source paper:** Path-Based Formulations for the Design of On-demand Multimodal Transit Systems with Adoption Awareness

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0027 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A transit operator designs a multimodal network by choosing hub-to-hub services and arranging journeys for existing and potential riders. Mandatory services must remain open, and each hub must balance its incoming and outgoing open services. Potential riders have candidate and reference journeys against which the network's travel expense is compared. The operator weighs service-opening costs, the travel burden of established demand, and the cost contributions of attractive candidate paths for latent demand. The objective is to minimize the combined expense under these network and adoption-related rules.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Guan, Hongzhao; Basciftci, Beste; Van Hentenryck, Pascal. (2024). Path-Based Formulations for the Design of On-demand Multimodal Transit Systems with Adoption Awareness. INFORMS Journal on Computing, 36(6), 1459–1480. [DOI: 10.1287/ijoc.2023.0014](https://doi.org/10.1287/ijoc.2023.0014)

```bibtex
@article{P0027,
  author = {Guan, Hongzhao and Basciftci, Beste and Van Hentenryck, Pascal},
  title = {{Path-Based Formulations for the Design of On-demand Multimodal Transit Systems with Adoption Awareness}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {6},
  pages = {1459--1480},
  doi = {10.1287/ijoc.2023.0014},
  url = {https://doi.org/10.1287/ijoc.2023.0014}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2023.0014) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2023.0014)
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

# 考虑潜在乘客采用意愿的多方式公交网络设计

[English](#english) · [简体中文](#chinese)

**P0027** · 公交与共享出行运营

**论文原名：** Path-Based Formulations for the Design of On-demand Multimodal Transit Systems with Adoption Awareness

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

公交运营者要设计结合枢纽间服务与普通连接的多方式交通网络，决定开通哪些枢纽线路，并为已有和潜在乘客安排出行。必须保留指定服务，各枢纽开通的进出线路数量也要平衡。潜在乘客有可用于比较的出行方案，新网络的出行费用需要与这些方案相协调。运营者在开通成本、已有乘客的出行负担及吸引潜在乘客的候选路径费用之间权衡，降低整体评价费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Guan, Hongzhao; Basciftci, Beste; Van Hentenryck, Pascal. (2024). Path-Based Formulations for the Design of On-demand Multimodal Transit Systems with Adoption Awareness. INFORMS Journal on Computing, 36(6), 1459–1480. [DOI: 10.1287/ijoc.2023.0014](https://doi.org/10.1287/ijoc.2023.0014)

```bibtex
@article{P0027,
  author = {Guan, Hongzhao and Basciftci, Beste and Van Hentenryck, Pascal},
  title = {{Path-Based Formulations for the Design of On-demand Multimodal Transit Systems with Adoption Awareness}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {6},
  pages = {1459--1480},
  doi = {10.1287/ijoc.2023.0014},
  url = {https://doi.org/10.1287/ijoc.2023.0014}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2023.0014) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2023.0014)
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
