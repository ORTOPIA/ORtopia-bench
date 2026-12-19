<a name="english"></a>

# Choosing Transport Links and Junction Improvements for Accessibility

[English](#english) · [简体中文](#chinese)

**P0429** · Road Planning and Vehicle Control

**Source paper:** Machine Learning-Augmented Optimization of Large Bilevel and Two-Stage Stochastic Programs: Application to Cycling Network Design

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0429 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0429 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A transport planner improves selected links and nodes to increase accessibility, such as the usefulness of a comfortable cycling network. Link and node projects have separate budgets. Selected projects determine which candidate connections can be used and whether related node connections meet the improvement conditions. Travel flows for each origin-destination pair must satisfy the supplied accounting relationships, and accessibility is assessed from travel time. The objective maximizes total accessibility weighted by the importance of the different origin-destination pairs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Chan, Timothy C. Y.; Lin, Bo; Saxe, Shoshanna. (2025). Machine Learning–Augmented Optimization of Large Bilevel and Two-Stage Stochastic Programs: Application to Cycling Network Design. Manufacturing & Service Operations Management, 27(6), 1851–1868. [DOI: 10.1287/msom.2024.1317](https://doi.org/10.1287/msom.2024.1317)

```bibtex
@article{P0429,
  author = {Chan, Timothy C. Y. and Lin, Bo and Saxe, Shoshanna},
  title = {{Machine Learning--Augmented Optimization of Large Bilevel and Two-Stage Stochastic Programs: Application to Cycling Network Design}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2025},
  volume = {27},
  number = {6},
  pages = {1851--1868},
  doi = {10.1287/msom.2024.1317},
  url = {https://doi.org/10.1287/msom.2024.1317}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2024.1317) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2024.1317)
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

The large instances retain the sampled costs, travel times and origin–destination demands. Each ring vertex has two forward arcs. The solver enumerates every path that can meet each trip’s time limit and solves the resulting exact path projection with the shared upgrade budget. It then expands the selected paths into original arc flows for the complete Gurobi network design model and the public checker.

---

<a name="chinese"></a>

# 选择交通路段与节点改善以提高可达性

[English](#english) · [简体中文](#chinese)

**P0429** · 道路规划与车辆控制

**论文原名：** Machine Learning-Augmented Optimization of Large Bilevel and Two-Stage Stochastic Programs: Application to Cycling Network Design

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 2 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 2 页](assets/mathematical_model_zh/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

交通规划者希望通过改善候选路段和节点提升出行可达性，例如建设更适合舒适骑行的网络。路段与节点各有独立预算，所选项目决定哪些候选连接可供使用，以及相关节点连接是否具备改善条件。规划者还为各起终点对安排满足给定流量关系的出行分布，并依据行驶时间评估可达性。目标是使各起终点对按重要性加权后的总体可达性尽可能高。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Chan, Timothy C. Y.; Lin, Bo; Saxe, Shoshanna. (2025). Machine Learning–Augmented Optimization of Large Bilevel and Two-Stage Stochastic Programs: Application to Cycling Network Design. Manufacturing & Service Operations Management, 27(6), 1851–1868. [DOI: 10.1287/msom.2024.1317](https://doi.org/10.1287/msom.2024.1317)

```bibtex
@article{P0429,
  author = {Chan, Timothy C. Y. and Lin, Bo and Saxe, Shoshanna},
  title = {{Machine Learning--Augmented Optimization of Large Bilevel and Two-Stage Stochastic Programs: Application to Cycling Network Design}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2025},
  volume = {27},
  number = {6},
  pages = {1851--1868},
  doi = {10.1287/msom.2024.1317},
  url = {https://doi.org/10.1287/msom.2024.1317}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/msom.2024.1317) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/msom.2024.1317)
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

大实例保留生成器随机抽取的费用、弧时长和起讫需求。环上每个节点只有两条正向弧，对每项需求可列出所有符合时限的短路径。求解器先在共用改造预算下求解精确的路径投影，再把选择展开为原始逐弧流量，交给完整的 Gurobi 网络设计模型和公共检查器。
