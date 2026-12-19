<a name="english"></a>

# Multimode high-speed rail freight planning

[English](#english) · [简体中文](#chinese)

**P0353** · Aviation, Railways and Maritime Ports

Warehousing, Logistics and Supply Chains. Assign freight orders with different origins and destinations to train services while organizing rail freight capacity.

**Source paper:** Integrated optimization for high-speed railway express system with multiple modes

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0353 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0353 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A rail freight operator allocates commodity demand among spare passenger-train capacity, reserved carriages, and dedicated freight trains. It chooses reservations, freight-train activation and departure times, and transport paths. Commodity compatibility, readiness and delivery deadlines, station and train capacities, handling capability, and connection capacities constrain the plan. Some demand may be declined at a penalty. The objective maximizes revenue after handling, distance-based transport, carriage reservation, freight-train activation, waiting, and rejection costs for the given demand scenario.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Zhen, Lu; Zhang, Nianzu; Yang, Zhiyuan. (2023). Integrated optimization for high-speed railway express system with multiple modes. Transportation Research Part E: Logistics and Transportation Review, 180, Article 103336. [DOI: 10.1016/j.tre.2023.103336](https://doi.org/10.1016/j.tre.2023.103336)

```bibtex
@article{P0353,
  author = {Zhen, Lu and Zhang, Nianzu and Yang, Zhiyuan},
  title = {{Integrated optimization for high-speed railway express system with multiple modes}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {180},
  pages = {103336},
  doi = {10.1016/j.tre.2023.103336},
  url = {https://doi.org/10.1016/j.tre.2023.103336}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2023.103336) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2023.103336)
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


The large tier models a single rail freight market. Two-tonne cargo classes compete across passenger, reserved-car and charter services for common station handling capacity. Constants are stored once and prices follow the class order in R. An original_rail_arrays_v1 solution gives loads and activation flags by mode and class. Station, rank and route arrays can state a constant_across_classes value. The checker reconstructs every original variable and recomputes the charter products, route times, capacities and objective terms.

---

<a name="chinese"></a>

# 多种运输方式的高铁货运安排

[English](#english) · [简体中文](#chinese)

**P0353** · 民航、铁路与海运港口

仓储、物流、供应链。在组织铁路货运运力的同时，把不同起讫点的货单分配给列车服务。

**论文原名：** Integrated optimization for high-speed railway express system with multiple modes

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 4 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 4 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 4 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 4 页](assets/mathematical_model_zh/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

铁路货运运营商根据给定需求，在客车捎带、预留车厢和货运专列之间分配不同货类，并决定预留数量、专列开行、发车时刻及运输路径。方案须符合货物与列车兼容性、货物备妥和交付期限、站点与列车容量、装卸能力以及线路通行容量。部分需求可以不承运并承担拒收费。运营商希望在运输收入中扣除装卸、距离运输、车厢预留、专列启用、等待及拒收费用后获得最大净收益。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Zhen, Lu; Zhang, Nianzu; Yang, Zhiyuan. (2023). Integrated optimization for high-speed railway express system with multiple modes. Transportation Research Part E: Logistics and Transportation Review, 180, Article 103336. [DOI: 10.1016/j.tre.2023.103336](https://doi.org/10.1016/j.tre.2023.103336)

```bibtex
@article{P0353,
  author = {Zhen, Lu and Zhang, Nianzu and Yang, Zhiyuan},
  title = {{Integrated optimization for high-speed railway express system with multiple modes}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {180},
  pages = {103336},
  doi = {10.1016/j.tre.2023.103336},
  url = {https://doi.org/10.1016/j.tre.2023.103336}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2023.103336) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2023.103336)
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


大实例使用同一起讫点的一个铁路货运市场。两吨货类在客运列车、预留车厢和包列三种模式之间竞争共同的站内装卸容量。实例中相同的系数以标量表示，p 列表与 R 中的货类顺序一一对应。original_rail_arrays_v1 解保留原变量，alpha、delta 按模式及货类排列，zeta、iota 和 eta 可用 constant_across_classes 表示每个货类均使用的同一组数值。检查器按原约束复算包括包列在内的全部目标项。
