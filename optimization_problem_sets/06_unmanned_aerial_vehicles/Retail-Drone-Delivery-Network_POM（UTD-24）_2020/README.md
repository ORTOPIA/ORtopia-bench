<a name="english"></a>

# Drone Delivery Network Operations in a Circular Market

[English](#english) · [简体中文](#chinese)

**P0039** · Unmanned Aerial Vehicles

Warehousing, Logistics and Supply Chains. Determine delivery-center sizes and their service areas.

**Source paper:** Retail Deliveries by Drones: How Will Logistics Networks Change?

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0039 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A retailer operates drone delivery in a circular market with customers uniformly distributed around its edge. It chooses the scale of its delivery-center network, drone speed, and each center's service range. Delivery-time promises divide the service area into zones and affect customer demand, while coverage and speed also influence delivery expense. Total coverage cannot exceed the market. The retailer balances merchandise revenue against distance- and speed-related delivery costs and network operating costs to seek a more profitable service configuration.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Perera, Sandun; Dawande, Milind; Janakiraman, Ganesh; Mookerjee, Vijay. (2020). Retail Deliveries by Drones: How Will Logistics Networks Change? Production and Operations Management, 29(9), 2019–2034. [DOI: 10.1111/poms.13217](https://doi.org/10.1111/poms.13217)

```bibtex
@article{P0039,
  author = {Perera, Sandun and Dawande, Milind and Janakiraman, Ganesh and Mookerjee, Vijay},
  title = {{Retail Deliveries by Drones: How Will Logistics Networks Change?}},
  journal = {Production and Operations Management},
  year = {2020},
  volume = {29},
  number = {9},
  pages = {2019--2034},
  doi = {10.1111/poms.13217},
  url = {https://doi.org/10.1111/poms.13217}
}
```

Sources: [DOI / publication](https://doi.org/10.1111/poms.13217) · [Crossref DOI metadata](https://api.crossref.org/works/10.1111/poms.13217)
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

## Million-variable large instances

The network shares three policy choices for centre scale n, flight speed ω and service arc β. Each zone i has the original promised delivery time τᵢ=iβ/(Mω). The large cases contain 1,000,000, 1,010,000 and 1,020,000 zones. The solver retains the promise for each zone and the checker verifies every one. In the supplied `solution_template.json`, set `n`, `omega` and `beta` under `decisions.solution` and enter the profit for that policy in `decisions.objective_value`. The checker reconstructs each zone’s promised time from the original equations and verifies coverage and profit. The zero-service policy below is feasible on all three large instances. It replaces the template’s `decisions` object.

```json
{"solution":{"n":0,"omega":0,"beta":0},"objective_value":0}
```

You can also submit the explicit vector `zone_time_primal` and numeric `objective`. Store `n`, `omega`, `beta` and every promised time in zone order as little-endian float64 values, compress with zlib and encode with Base64.

```bash
python generator.py --scale large --zone-times --size 1000000 --seed 20260391 --time-limit 3600 --out generated/I001
```

---

<a name="chinese"></a>

# 圆形市场的无人机配送网络经营

[English](#english) · [简体中文](#chinese)

**P0039** · 无人机

仓储、物流、供应链。确定配送中心规模及各中心服务范围。

**论文原名：** Retail Deliveries by Drones: How Will Logistics Networks Change?

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0039 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

零售商在客户均匀分布的圆形市场经营无人机配送，需要选择配送中心的配置规模、无人机速度以及各中心的服务范围。服务区域按承诺送达时间分区，送达承诺会影响客户需求，扩大覆盖和提高速度也会改变配送支出。各中心合计覆盖不能超过整个市场。零售商需要在商品销售收益、随距离和速度变化的配送费用以及网络经营费用之间权衡，选择利润较高的经营安排。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Perera, Sandun; Dawande, Milind; Janakiraman, Ganesh; Mookerjee, Vijay. (2020). Retail Deliveries by Drones: How Will Logistics Networks Change? Production and Operations Management, 29(9), 2019–2034. [DOI: 10.1111/poms.13217](https://doi.org/10.1111/poms.13217)

```bibtex
@article{P0039,
  author = {Perera, Sandun and Dawande, Milind and Janakiraman, Ganesh and Mookerjee, Vijay},
  title = {{Retail Deliveries by Drones: How Will Logistics Networks Change?}},
  journal = {Production and Operations Management},
  year = {2020},
  volume = {29},
  number = {9},
  pages = {2019--2034},
  doi = {10.1111/poms.13217},
  url = {https://doi.org/10.1111/poms.13217}
}
```

来源：[DOI / 出版页](https://doi.org/10.1111/poms.13217) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1111/poms.13217)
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

## 百万变量大实例

全网共用三个决策，即中心规模 n、飞行速度 ω 和服务弧长 β。原式给出第 i 个区域的配送承诺时间 τᵢ=iβ/(Mω)。三个大实例分别包含 1,000,000、1,010,000、1,020,000 个区域，求解器保留每个区域的承诺时间，验解器逐区核对。使用题目自带的 `solution_template.json` 时，在 `decisions.solution` 中填写 `n`、`omega`、`beta`，在 `decisions.objective_value` 中填写这组决策对应的利润。检查器按原式还原每个区域的承诺时间，并复算覆盖约束和利润。下面是三个大实例都允许的零服务决策，填写时请替换模板中的 `decisions` 对象。

```json
{"solution":{"n":0,"omega":0,"beta":0},"objective_value":0}
```

也可提交显式向量 `zone_time_primal` 和数值 `objective`。向量依次存放 `n`、`omega`、`beta` 及按区域编号排列的所有承诺时间，使用小端 float64、zlib 压缩和 Base64 编码。

```bash
python generator.py --scale large --zone-times --size 1000000 --seed 20260391 --time-limit 3600 --out generated/I001
```
