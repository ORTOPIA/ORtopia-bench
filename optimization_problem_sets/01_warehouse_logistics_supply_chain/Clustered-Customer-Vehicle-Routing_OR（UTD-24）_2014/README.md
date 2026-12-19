<a name="english"></a>

# Vehicle Deliveries with Consecutive Service Within Customer Clusters

[English](#english) · [简体中文](#chinese)

**P0048** · Warehousing, Logistics and Supply Chains

**Source paper:** Exact Algorithms for the Clustered Vehicle Routing Problem

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0048 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A depot uses a fixed fleet of identical vehicles to deliver to customers grouped into clusters. Once a vehicle enters a cluster, it must serve every customer there consecutively before leaving. The dispatcher chooses which clusters each vehicle serves, their visiting order, and the entry and exit customers within each cluster. Travel inside a cluster follows a previously specified shortest path covering all its customers. The aim is to minimize total travel cost within and between clusters while respecting vehicle capacity and the available fleet size.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Battarra, Maria; Erdoğan, Güneş; Vigo, Daniele. (2014). Exact Algorithms for the Clustered Vehicle Routing Problem. Operations Research, 62(1), 58–71. [DOI: 10.1287/opre.2013.1227](https://doi.org/10.1287/opre.2013.1227)

```bibtex
@article{P0048,
  author = {Battarra, Maria and Erdo{\u{g}}an, G{\"{u}}ne{\c{s}} and Vigo, Daniele},
  title = {{Exact Algorithms for the Clustered Vehicle Routing Problem}},
  journal = {Operations Research},
  year = {2014},
  volume = {62},
  number = {1},
  pages = {58--71},
  doi = {10.1287/opre.2013.1227},
  url = {https://doi.org/10.1287/opre.2013.1227}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2013.1227) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2013.1227)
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

# 按客户簇连续服务的车辆配送

[English](#english) · [简体中文](#chinese)

**P0048** · 仓储、物流、供应链

**论文原名：** Exact Algorithms for the Clustered Vehicle Routing Problem

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0048 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

仓库使用数量和容量已定的同型车辆，为分成若干客户簇的客户配送货物。车辆一旦进入某个簇，就必须连续服务簇内全部客户后才能离开，不能把同一簇拆散穿插到其他服务中。调度者需要决定各车服务哪些簇、簇之间的行驶次序，以及进入和离开每个簇的客户位置。簇内采用事先给定的最短完整访问路径，同时满足车辆容量和车队规模要求，使跨簇行驶与簇内配送的总费用最低。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Battarra, Maria; Erdoğan, Güneş; Vigo, Daniele. (2014). Exact Algorithms for the Clustered Vehicle Routing Problem. Operations Research, 62(1), 58–71. [DOI: 10.1287/opre.2013.1227](https://doi.org/10.1287/opre.2013.1227)

```bibtex
@article{P0048,
  author = {Battarra, Maria and Erdo{\u{g}}an, G{\"{u}}ne{\c{s}} and Vigo, Daniele},
  title = {{Exact Algorithms for the Clustered Vehicle Routing Problem}},
  journal = {Operations Research},
  year = {2014},
  volume = {62},
  number = {1},
  pages = {58--71},
  doi = {10.1287/opre.2013.1227},
  url = {https://doi.org/10.1287/opre.2013.1227}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2013.1227) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2013.1227)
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
