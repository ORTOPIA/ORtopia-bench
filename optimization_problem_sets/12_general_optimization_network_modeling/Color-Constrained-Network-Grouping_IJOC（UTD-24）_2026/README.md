<a name="english"></a>

# Selecting a Colorful Connected Group and Its Boundary

[English](#english) · [简体中文](#chinese)

**P0435** · General Optimization and Network Modeling

**Source paper:** Branch-and-Cut Algorithms for Colorful Components Problems

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0435 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A network analyst selects a connected group in an undirected network whose colors represent categories, and identifies its neighboring external boundary members. No color may occur more than once inside the selected group, while every color present on its boundary must be represented inside. Both the group and the remaining network must be connected, and additional checks compare internal connectivity with boundary connections. The objective maximizes the number of links between the selected group and its boundary while respecting these structural conditions.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Archetti, Claudia; Cerulli, Martina; Sorgente, Carmine. (2026). Branch-and-Cut Algorithms for Colorful Components Problems. INFORMS Journal on Computing, 38(3), 693–709. [DOI: 10.1287/ijoc.2024.0927](https://doi.org/10.1287/ijoc.2024.0927)

```bibtex
@article{P0435,
  author = {Archetti, Claudia and Cerulli, Martina and Sorgente, Carmine},
  title = {{Branch-and-Cut Algorithms for Colorful Components Problems}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  volume = {38},
  number = {3},
  pages = {693--709},
  doi = {10.1287/ijoc.2024.0927},
  url = {https://doi.org/10.1287/ijoc.2024.0927}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2024.0927) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2024.0927)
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


The large tier extends the original clique-and-peripheral-vertex construction. The core order and peripheral neighbors encode every graph edge and determine induced edge connectivity. Signed spanning-tree flow enforces the original acyclicity and cardinality, and an independent replay checks graph membership, colors, induced connectivity and every selected edge.

---

<a name="chinese"></a>

# 选择颜色不重复的连通群组及其边界

[English](#english) · [简体中文](#chinese)

**P0435** · 通用优化与网络建模

**论文原名：** Branch-and-Cut Algorithms for Colorful Components Problems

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

网络分析人员在一个按颜色区分类别的无向网络中选择连通群组，并识别与其相邻的外部边界成员。所选群组内每种颜色最多出现一次，边界上出现的颜色必须在群组内有代表；群组及其余网络都需保持连通。方案还要排除不满足给定内部连通强度与跨边界连接比较要求的群组。目标是在保留这些结构条件的同时，使所选群组与边界之间的连接尽可能多。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Archetti, Claudia; Cerulli, Martina; Sorgente, Carmine. (2026). Branch-and-Cut Algorithms for Colorful Components Problems. INFORMS Journal on Computing, 38(3), 693–709. [DOI: 10.1287/ijoc.2024.0927](https://doi.org/10.1287/ijoc.2024.0927)

```bibtex
@article{P0435,
  author = {Archetti, Claudia and Cerulli, Martina and Sorgente, Carmine},
  title = {{Branch-and-Cut Algorithms for Colorful Components Problems}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  volume = {38},
  number = {3},
  pages = {693--709},
  doi = {10.1287/ijoc.2024.0927},
  url = {https://doi.org/10.1287/ijoc.2024.0927}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2024.0927) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2024.0927)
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


大实例延用原生成器中的“团及一个外围顶点”图族，用顶点集合和外围邻居精确表示全部边与诱导子图。Gurobi 用有向符号流保证原无环性和森林边数；独立检查逐边验证二元决策、双树、颜色以及所选集合的实际边连通度。
