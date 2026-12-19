<a name="english"></a>

# Selecting Delivery Routes to Serve Every Customer Once

[English](#english) · [简体中文](#chinese)

**P0433** · Warehousing, Logistics and Supply Chains

**Source paper:** RouteOpt: An Open-Source Modular Exact Solver for Vehicle Routing Problems

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0433 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery manager selects a combination of supplied feasible routes. Each candidate has a fixed cost and a specified list of customers it serves, with individual route requirements such as payload or service timing already reflected in the candidate set. Every customer must be covered exactly once, so selected routes may neither omit customers nor duplicate their service. The objective is to minimize the total cost of the chosen combination within the supplied route collection.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language. This paper has been formally published online by the journal (Articles in Advance); volume, issue and page numbers have not yet been assigned.

You, Zhengzhong; Yang, Yu. (2026). RouteOpt: An Open-Source Modular Exact Solver for Vehicle Routing Problems. INFORMS Journal on Computing. Advance online publication (Articles in Advance). [DOI: 10.1287/ijoc.2025.1415](https://doi.org/10.1287/ijoc.2025.1415)

```bibtex
@article{P0433,
  author = {You, Zhengzhong and Yang, Yu},
  title = {{RouteOpt: An Open-Source Modular Exact Solver for Vehicle Routing Problems}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  note = {Advance online publication (Articles in Advance)},
  doi = {10.1287/ijoc.2025.1415},
  url = {https://doi.org/10.1287/ijoc.2025.1415}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2025.1415) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2025.1415) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.2025.1415)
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

The large instances contain 1,000,000 to 1,000,002 customers and one shared set of customer coverage equalities. The generator prices the partition routes within the original ranges and samples alternatives at or above the sum of their customer cost shares. The native integer master retains the partition and singleton routes. Every one of the roughly 4.5 million proposed routes is then priced, and the full route vector and original cost are checked against the dual bound.

---

<a name="chinese"></a>

# 为每位客户恰好服务一次的配送路径选择

[English](#english) · [简体中文](#chinese)

**P0433** · 仓储、物流、供应链

**论文原名：** RouteOpt: An Open-Source Modular Exact Solver for Vehicle Routing Problems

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

配送管理者从一组已经给定的可行路径中选择配送方案。每条候选路径都具有固定费用和明确的服务客户清单，单条路径的载重或服务时间要求已体现在候选范围内。选择时必须保证每位客户恰好由一条采用的路径服务，不能遗漏，也不能让不同路径重复覆盖。目标是找到总费用最低的路径组合，比较范围以本次提供的候选路径为准。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。 本文已由期刊正式在线发表（Articles in Advance），尚未分配卷期页码。

You, Zhengzhong; Yang, Yu. (2026). RouteOpt: An Open-Source Modular Exact Solver for Vehicle Routing Problems. INFORMS Journal on Computing. Advance online publication (Articles in Advance). [DOI: 10.1287/ijoc.2025.1415](https://doi.org/10.1287/ijoc.2025.1415)

```bibtex
@article{P0433,
  author = {You, Zhengzhong and Yang, Yu},
  title = {{RouteOpt: An Open-Source Modular Exact Solver for Vehicle Routing Problems}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  note = {Advance online publication (Articles in Advance)},
  doi = {10.1287/ijoc.2025.1415},
  url = {https://doi.org/10.1287/ijoc.2025.1415}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2025.1415) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2025.1415) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/ijoc.2025.1415)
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

大实例有 1,000,000 至 1,000,002 位顾客，所有配送路线共用一组逐顾客覆盖等式。生成器在原价格范围内为基础路线定价，为其他路线设定至少覆盖所含顾客成本份额的报价。求解器优化含基础路线与单顾客路线的整数主问题，再逐条计算全部约 450 万条路线的约化成本，并以完整覆盖向量和原始目标验证最优性。
