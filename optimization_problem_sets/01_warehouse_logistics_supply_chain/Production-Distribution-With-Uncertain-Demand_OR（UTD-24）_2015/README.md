<a name="english"></a>

# Production and Delivery Before and After Demand Is Revealed

[English](#english) · [简体中文](#chinese)

**P0030** · Warehousing, Logistics and Supply Chains

Industrial Production and Scheduling. Choose production quantities and delivery plans jointly.

**Source paper:** Benders Decomposition for Production Routing Under Demand Uncertainty

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0030 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0030 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A manufacturer supplies customers from one factory over several periods. Before demand is known, it commits to production activation, vehicle use, and delivery routes. Once the full demand situation is revealed, it adjusts production quantities, inventories, deliveries, and recorded shortfalls. Factory capacity, vehicle loads, customer storage, and the committed visits limit those adjustments, with each customer visited by at most one vehicle per period. The manufacturer seeks the lowest combined setup, travel, production, inventory, and expected shortage cost while balancing advance commitments with later flexibility.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Adulyasak, Yossiri; Cordeau, Jean-François; Jans, Raf. (2015). Benders Decomposition for Production Routing Under Demand Uncertainty. Operations Research, 63(4), 851–867. [DOI: 10.1287/opre.2015.1401](https://doi.org/10.1287/opre.2015.1401)

```bibtex
@article{P0030,
  author = {Adulyasak, Yossiri and Cordeau, Jean-Fran{\c{c}}ois and Jans, Raf},
  title = {{Benders Decomposition for Production Routing Under Demand Uncertainty}},
  journal = {Operations Research},
  year = {2015},
  volume = {63},
  number = {4},
  pages = {851--867},
  doi = {10.1287/opre.2015.1401},
  url = {https://doi.org/10.1287/opre.2015.1401}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2015.1401) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2015.1401)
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

# 需求不确定下的生产配送

[English](#english) · [简体中文](#chinese)

**P0030** · 仓储、物流、供应链

工业生产、作业调度。同时选择生产量和配送方案。

**论文原名：** Benders Decomposition for Production Routing Under Demand Uncertainty

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0030 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0030 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

生产企业要在多期内从一个工厂向客户配送，在需求未知时先确定哪些期间启用生产、哪些车辆出车以及访问路线。完整需求情况揭示后，再调整生产量、库存和配送量，并记录未满足需求。安排受到工厂产能、车辆载重、客户仓储容量和既定访问计划限制，每期客户最多由一辆车访问。企业希望综合减少生产启用、行驶、制造、库存和短缺费用，兼顾提前承诺与需求明确后的调整空间。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Adulyasak, Yossiri; Cordeau, Jean-François; Jans, Raf. (2015). Benders Decomposition for Production Routing Under Demand Uncertainty. Operations Research, 63(4), 851–867. [DOI: 10.1287/opre.2015.1401](https://doi.org/10.1287/opre.2015.1401)

```bibtex
@article{P0030,
  author = {Adulyasak, Yossiri and Cordeau, Jean-Fran{\c{c}}ois and Jans, Raf},
  title = {{Benders Decomposition for Production Routing Under Demand Uncertainty}},
  journal = {Operations Research},
  year = {2015},
  volume = {63},
  number = {4},
  pages = {851--867},
  doi = {10.1287/opre.2015.1401},
  url = {https://doi.org/10.1287/opre.2015.1401}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2015.1401) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2015.1401)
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
