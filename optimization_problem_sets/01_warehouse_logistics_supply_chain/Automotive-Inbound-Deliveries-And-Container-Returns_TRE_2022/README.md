<a name="english"></a>

# Automotive inbound deliveries and reusable containers

[English](#english) · [简体中文](#chinese)

**P0183** · Warehousing, Logistics and Supply Chains

**Source paper:** Optimizing automotive inbound logistics: A mixed-integer linear programming approach

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0183 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0183 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An automotive plant coordinates inbound supplier deliveries and reusable-container use, selecting each supplier’s transport mode, delivery dates, frequency, and quantities, together with empty-container returns. The plan maintains required inventory and safety reserves while respecting receiving-gate capacity, storage resources, and vehicle weight and volume limits. Some delivery patterns must repeat between the two halves of the planning cycle. The plant minimizes transportation, empty-return, ordering, and container rental and investment costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Baller, Reinhard; Fontaine, Pirmin; Minner, Stefan; Lai, Zhen. (2022). Optimizing automotive inbound logistics: A mixed-integer linear programming approach. Transportation Research Part E: Logistics and Transportation Review, 163, Article 102734. [DOI: 10.1016/j.tre.2022.102734](https://doi.org/10.1016/j.tre.2022.102734)

```bibtex
@article{P0183,
  author = {Baller, Reinhard and Fontaine, Pirmin and Minner, Stefan and Lai, Zhen},
  title = {{Optimizing automotive inbound logistics: A mixed-integer linear programming approach}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2022},
  volume = {163},
  pages = {102734},
  doi = {10.1016/j.tre.2022.102734},
  url = {https://doi.org/10.1016/j.tre.2022.102734}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2022.102734) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2022.102734)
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

The three large instances send 333,334, 333,335 and 333,336 suppliers to one automotive warehouse over four days. Each supplier has its own load weight and truck contract and chooses FTL, CES or pooled LTL transportation. The suppliers share the receiving gate, CES quota and LTL volume and weight capacity. The selected mode applies on all four days, and the warehouse capacity comes from the suppliers’ safety stock. Use `--mode-contracts --size` to set the supplier population.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 汽车入厂配送与循环载具安排

[English](#english) · [简体中文](#chinese)

**P0183** · 仓储、物流、供应链

**论文原名：** Optimizing automotive inbound logistics: A mixed-integer linear programming approach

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

汽车工厂需要统筹供应商的入厂配送和循环载具使用，为每家供应商选择运输模式、配送日期、频率与货量，并安排空箱回运。方案既要保持生产所需的库存与安全储备，也要满足入厂入口、仓储空间以及车辆重量和体积限制。部分配送还需遵守前后半周期的重复节奏。工厂希望综合降低运输、空箱回运、下单以及载具租赁和投资费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Baller, Reinhard; Fontaine, Pirmin; Minner, Stefan; Lai, Zhen. (2022). Optimizing automotive inbound logistics: A mixed-integer linear programming approach. Transportation Research Part E: Logistics and Transportation Review, 163, Article 102734. [DOI: 10.1016/j.tre.2022.102734](https://doi.org/10.1016/j.tre.2022.102734)

```bibtex
@article{P0183,
  author = {Baller, Reinhard and Fontaine, Pirmin and Minner, Stefan and Lai, Zhen},
  title = {{Optimizing automotive inbound logistics: A mixed-integer linear programming approach}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2022},
  volume = {163},
  pages = {102734},
  doi = {10.1016/j.tre.2022.102734},
  url = {https://doi.org/10.1016/j.tre.2022.102734}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2022.102734) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2022.102734)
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

三个大实例分别让 333,334、333,335 和 333,336 家供应商在四天内向同一座汽车零部件仓库交货。供应商有各自的货重和整车运输报价，可以选择整车运输（FTL）、CES 运输服务或零担拼车（LTL）。全部供应商共享收货入口、CES 配额和零担车辆容量。四天使用同一份运输方式选择，仓储上限通过各供应商的安全库存标定。通过 `--mode-contracts --size` 指定独立运输合同及供应商数量。


<!-- benchmark:standard-submission:start -->
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
