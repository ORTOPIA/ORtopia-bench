<a name="english"></a>

# Indivisible Freight Routing with Fixed Link Activation Costs

[English](#english) · [简体中文](#chinese)

**P0007** · Warehousing, Logistics and Supply Chains

**Source paper:** Combining Exact and Heuristic Approaches for the Capacitated Fixed Charge Network Flow Problem

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0007 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A transport operator must route several commodities through a directed network while choosing which links to activate. Each commodity has a fixed origin, destination, and demand, and its entire shipment must follow one path. Different commodities may share a link, but their combined loads cannot exceed its capacity. Activating a link incurs a fixed charge, while moving freight also incurs volume-based transport costs. The operator jointly selects shipment paths and active links to meet every demand at the lowest combined cost, without splitting shipments or reducing required quantities.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Hewitt, Mike; Nemhauser, George L.; Savelsbergh, Martin W. P. (2010). Combining Exact and Heuristic Approaches for the Capacitated Fixed-Charge Network Flow Problem. INFORMS Journal on Computing, 22(2), 314–325. [DOI: 10.1287/ijoc.1090.0348](https://doi.org/10.1287/ijoc.1090.0348)

```bibtex
@article{P0007,
  author = {Hewitt, Mike and Nemhauser, George L. and Savelsbergh, Martin W. P.},
  title = {{Combining Exact and Heuristic Approaches for the Capacitated Fixed-Charge Network Flow Problem}},
  journal = {INFORMS Journal on Computing},
  year = {2010},
  volume = {22},
  number = {2},
  pages = {314--325},
  doi = {10.1287/ijoc.1090.0348},
  url = {https://doi.org/10.1287/ijoc.1090.0348}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.1090.0348) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.1090.0348)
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

# 有固定启用费用的不可拆分货物运输

[English](#english) · [简体中文](#chinese)

**P0007** · 仓储、物流、供应链

**论文原名：** Combining Exact and Heuristic Approaches for the Capacitated Fixed Charge Network Flow Problem

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0007 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

运输运营者要在一张有方向的运输网络中运送多种货物，并决定启用哪些运输通道。每种货物都有确定的起终点和运量，必须整批沿同一条路径运输，不能拆到多条路径；不同货物可以共享通道，但合计运量不得超过通道容量。启用通道会产生一次固定费用，运输还按运量收费。运营者需要联合选择路径和通道，在完整满足运输需求的前提下降低总费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Hewitt, Mike; Nemhauser, George L.; Savelsbergh, Martin W. P. (2010). Combining Exact and Heuristic Approaches for the Capacitated Fixed-Charge Network Flow Problem. INFORMS Journal on Computing, 22(2), 314–325. [DOI: 10.1287/ijoc.1090.0348](https://doi.org/10.1287/ijoc.1090.0348)

```bibtex
@article{P0007,
  author = {Hewitt, Mike and Nemhauser, George L. and Savelsbergh, Martin W. P.},
  title = {{Combining Exact and Heuristic Approaches for the Capacitated Fixed-Charge Network Flow Problem}},
  journal = {INFORMS Journal on Computing},
  year = {2010},
  volume = {22},
  number = {2},
  pages = {314--325},
  doi = {10.1287/ijoc.1090.0348},
  url = {https://doi.org/10.1287/ijoc.1090.0348}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.1090.0348) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.1090.0348)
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
