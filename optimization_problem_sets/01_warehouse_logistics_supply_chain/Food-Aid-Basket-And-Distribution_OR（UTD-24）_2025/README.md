<a name="english"></a>

# Food Basket Procurement and Delivery with Nutrition and Palatability

[English](#english) · [简体中文](#chinese)

**P0024** · Warehousing, Logistics and Supply Chains

**Source paper:** Mixed-Integer Optimization with Constraint Learning

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0024 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0024 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0024 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A food-aid organization designs a common daily food basket and plans how to procure and deliver it through a network of suppliers and transfer locations. The basket must meet nutritional requirements, food and category quantity limits, and an established palatability standard. Procurement capacities and transport limits restrict available supply and delivery routes, while every demand location must receive its required allocation for the planning period. The organization seeks the lowest combined procurement and transport cost while providing nutritionally adequate, acceptable food and maintaining balanced flows through transfer points.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Maragno, Donato; Wiberg, Holly; Bertsimas, Dimitris; Birbil, Ş. İlker; den Hertog, Dick; Fajemisin, Adejuyigbe O. (2025). Mixed-Integer Optimization with Constraint Learning. Operations Research, 73(2), 1011–1028. [DOI: 10.1287/opre.2021.0707](https://doi.org/10.1287/opre.2021.0707)

```bibtex
@article{P0024,
  author = {Maragno, Donato and Wiberg, Holly and Bertsimas, Dimitris and Birbil, {\c{S}}. {\.{I}}lker and den Hertog, Dick and Fajemisin, Adejuyigbe O.},
  title = {{Mixed-Integer Optimization with Constraint Learning}},
  journal = {Operations Research},
  year = {2025},
  volume = {73},
  number = {2},
  pages = {1011--1028},
  doi = {10.1287/opre.2021.0707},
  url = {https://doi.org/10.1287/opre.2021.0707}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2021.0707) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2021.0707) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.2021.0707) · [www.dare.uva.nl](https://www.dare.uva.nl/id/75bc1905-7fd8-4cb0-862c-cee15a83ec16)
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

# 兼顾营养与适口性的食品篮采购配送

[English](#english) · [简体中文](#chinese)

**P0024** · 仓储、物流、供应链

**论文原名：** Mixed-Integer Optimization with Constraint Learning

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

食品援助组织要设计统一的每日食品篮，并决定从哪些供应地采购、经哪些中转地点送达各需求地。食品搭配既要满足各类营养需求，也要符合单品与食品类别的数量范围，以及既定的适口性评分要求。供应地采购能力和运输通道载重有限，各地点必须收到足够覆盖计划期的配给，中转过程不能出现无来源或去向不明的食品。组织希望在满足营养、口味和配送要求的同时降低采购与运输总费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Maragno, Donato; Wiberg, Holly; Bertsimas, Dimitris; Birbil, Ş. İlker; den Hertog, Dick; Fajemisin, Adejuyigbe O. (2025). Mixed-Integer Optimization with Constraint Learning. Operations Research, 73(2), 1011–1028. [DOI: 10.1287/opre.2021.0707](https://doi.org/10.1287/opre.2021.0707)

```bibtex
@article{P0024,
  author = {Maragno, Donato and Wiberg, Holly and Bertsimas, Dimitris and Birbil, {\c{S}}. {\.{I}}lker and den Hertog, Dick and Fajemisin, Adejuyigbe O.},
  title = {{Mixed-Integer Optimization with Constraint Learning}},
  journal = {Operations Research},
  year = {2025},
  volume = {73},
  number = {2},
  pages = {1011--1028},
  doi = {10.1287/opre.2021.0707},
  url = {https://doi.org/10.1287/opre.2021.0707}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2021.0707) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2021.0707) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/opre.2021.0707) · [www.dare.uva.nl](https://www.dare.uva.nl/id/75bc1905-7fd8-4cb0-862c-cee15a83ec16)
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
