<a name="english"></a>

# Planning Depot Routes with a Limited Vehicle Fleet

[English](#english) · [简体中文](#chinese)

**P0122** · Warehousing, Logistics and Supply Chains

**Source paper:** AILS-II: An Adaptive Iterated Local Search Heuristic for the Large-Scale Capacitated Vehicle Routing Problem

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0122 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A distribution manager routes a limited fleet from a common depot to serve all customers and return. Every customer belongs to exactly one route, travel uses the supplied road connections, and each route’s total demand must fit within vehicle capacity. The manager decides both how many vehicles to use and the order in which they visit customers; unused vehicles may remain idle. The objective is to minimize total travel cost while providing complete customer coverage.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Máximo, Vinícius R.; Cordeau, Jean-François; Nascimento, Mariá C. V. (2024). AILS-II: An Adaptive Iterated Local Search Heuristic for the Large-Scale Capacitated Vehicle Routing Problem. INFORMS Journal on Computing, 36(4), 974–986. [DOI: 10.1287/ijoc.2023.0106](https://doi.org/10.1287/ijoc.2023.0106)

```bibtex
@article{P0122,
  author = {M{\'{a}}ximo, Vin{\'{\i}}cius R. and Cordeau, Jean-Fran{\c{c}}ois and Nascimento, Mari{\'{a}} C. V.},
  title = {{AILS-II: An Adaptive Iterated Local Search Heuristic for the Large-Scale Capacitated Vehicle Routing Problem}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {4},
  pages = {974--986},
  doi = {10.1287/ijoc.2023.0106},
  url = {https://doi.org/10.1287/ijoc.2023.0106}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2023.0106) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2023.0106)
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

# 有限车队下的仓库配送路线安排

[English](#english) · [简体中文](#chinese)

**P0122** · 仓储、物流、供应链

**论文原名：** AILS-II: An Adaptive Iterated Local Search Heuristic for the Large-Scale Capacitated Vehicle Routing Problem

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

配送管理者需要安排有限车队，从同一仓库出发服务全部客户后返回。每位客户只能属于一条路线，车辆沿给定道路连接行驶，每条路线所配送的需求总量不能超过车辆容量。管理者同时决定实际使用多少辆车和各辆车的客户访问顺序，未使用的车辆可以闲置。在满足客户完整覆盖和装载限制的前提下，目标是使所有路线的总行驶费用尽可能低。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Máximo, Vinícius R.; Cordeau, Jean-François; Nascimento, Mariá C. V. (2024). AILS-II: An Adaptive Iterated Local Search Heuristic for the Large-Scale Capacitated Vehicle Routing Problem. INFORMS Journal on Computing, 36(4), 974–986. [DOI: 10.1287/ijoc.2023.0106](https://doi.org/10.1287/ijoc.2023.0106)

```bibtex
@article{P0122,
  author = {M{\'{a}}ximo, Vin{\'{\i}}cius R. and Cordeau, Jean-Fran{\c{c}}ois and Nascimento, Mari{\'{a}} C. V.},
  title = {{AILS-II: An Adaptive Iterated Local Search Heuristic for the Large-Scale Capacitated Vehicle Routing Problem}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {4},
  pages = {974--986},
  doi = {10.1287/ijoc.2023.0106},
  url = {https://doi.org/10.1287/ijoc.2023.0106}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2023.0106) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2023.0106)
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
