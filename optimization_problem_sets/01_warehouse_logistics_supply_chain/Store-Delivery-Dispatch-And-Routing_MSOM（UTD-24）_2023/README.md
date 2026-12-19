<a name="english"></a>

# Current delivery routes and future driver dispatch

[English](#english) · [简体中文](#chinese)

**P0067** · Warehousing, Logistics and Supply Chains

**Source paper:** On-Demand Delivery from Stores: Dynamic Dispatching and Routing with Random Demand

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0067 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0067 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0067 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

At the current dispatch time, a delivery store must route all orders that are ready while retaining enough driver capacity for later work. Current routes must respect vehicle capacity and delivery deadlines, and drivers become available again only after returning to the store. Earlier departures and longer current routes can both consume future capacity. Using supplied estimates of future delivery costs and driver occupancy, the store coordinates present routes and later dispatch numbers to balance current customer delivery times with future service costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Liu, Sheng; Luo, Zhixing. (2023). On-Demand Delivery from Stores: Dynamic Dispatching and Routing with Random Demand. Manufacturing & Service Operations Management, 25(2), 595–612. [DOI: 10.1287/msom.2022.1171](https://doi.org/10.1287/msom.2022.1171)

```bibtex
@article{P0067,
  author = {Liu, Sheng and Luo, Zhixing},
  title = {{On-Demand Delivery from Stores: Dynamic Dispatching and Routing with Random Demand}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2023},
  volume = {25},
  number = {2},
  pages = {595--612},
  doi = {10.1287/msom.2022.1171},
  url = {https://doi.org/10.1287/msom.2022.1171}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2022.1171) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2022.1171)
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

# 当前配送路线与未来司机派遣安排

[English](#english) · [简体中文](#chinese)

**P0067** · 仓储、物流、供应链

**论文原名：** On-Demand Delivery from Stores: Dynamic Dispatching and Routing with Random Demand

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0067 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0067 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

配送门店在当前派遣时点，需要为已经备妥的全部订单安排配送路线，同时预留司机承担后续时段的任务。当前路线必须满足车辆容量和送达时限，司机只有回店后才能再次派出；此前已派车辆和本次长路线都会占用未来运力。门店结合给定的未来配送费用及司机占用预估，选择本次路线和后续派遣人数，兼顾当前客户的送达时间与未来服务费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Liu, Sheng; Luo, Zhixing. (2023). On-Demand Delivery from Stores: Dynamic Dispatching and Routing with Random Demand. Manufacturing & Service Operations Management, 25(2), 595–612. [DOI: 10.1287/msom.2022.1171](https://doi.org/10.1287/msom.2022.1171)

```bibtex
@article{P0067,
  author = {Liu, Sheng and Luo, Zhixing},
  title = {{On-Demand Delivery from Stores: Dynamic Dispatching and Routing with Random Demand}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2023},
  volume = {25},
  number = {2},
  pages = {595--612},
  doi = {10.1287/msom.2022.1171},
  url = {https://doi.org/10.1287/msom.2022.1171}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/msom.2022.1171) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/msom.2022.1171)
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
