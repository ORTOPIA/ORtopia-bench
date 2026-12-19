<a name="english"></a>

# Hydrogen Service Facilities and Electricity Supply

[English](#english) · [简体中文](#chinese)

**P0034** · Energy and Infrastructure

**Source paper:** From Curtailed Renewable Energy to Green Hydrogen: Infrastructure Planning for Hydrogen Fuel-Cell Vehicles

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0034 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0034 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An infrastructure planner jointly designs hydrogen service facilities and their electricity supply. Decisions include facility openings, service and production capacities, and trip routes that depend on those facilities. Coverage, detour limits, and service requirements constrain the transport side, while renewable availability, transmission capacity, and power balance constrain hydrogen production. Hydrogen shipments must connect production with the demand served at each facility. The planner coordinates these linked choices to minimize total spending on service capacity, power equipment, transmission, electricity supply, and hydrogen transport.
<!-- benchmark:scenario-summary:end -->


The 200 refueling stations share a finite renewable source and one connected power grid with 5,001, 5,002 or 5,003 potential production nodes. After reserving a balancing supplier at every station, the cases retain 1,000,000, 1,000,200 and 1,000,400 independently adjustable physical shipments. The original risk cones, service equity and station decisions remain in the planning stage. Gurobi then jointly dispatches supply and renewable power. The checker reconstructs the unique cubic coverage products and verifies every plant’s electricity use, line flows, purchased capacity, grid imports and terminal receipts.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

He, Long; Ke, Nan; Mao, Ruijiu; Qi, Wei; Zhang, Hongcai. (2024). From Curtailed Renewable Energy to Green Hydrogen: Infrastructure Planning for Hydrogen Fuel-Cell Vehicles. Manufacturing & Service Operations Management, 26(5), 1750–1767. [DOI: 10.1287/msom.2022.0381](https://doi.org/10.1287/msom.2022.0381)

```bibtex
@article{P0034,
  author = {He, Long and Ke, Nan and Mao, Ruijiu and Qi, Wei and Zhang, Hongcai},
  title = {{From Curtailed Renewable Energy to Green Hydrogen: Infrastructure Planning for Hydrogen Fuel-Cell Vehicles}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2024},
  volume = {26},
  number = {5},
  pages = {1750--1767},
  doi = {10.1287/msom.2022.0381},
  url = {https://doi.org/10.1287/msom.2022.0381}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2022.0381) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2022.0381)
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

# 氢能服务设施与电力供给协同安排

[English](#english) · [简体中文](#chinese)

**P0034** · 能源与基础设施

**论文原名：** From Curtailed Renewable Energy to Green Hydrogen: Infrastructure Planning for Hydrogen Fuel-Cell Vehicles

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 2 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 2 页](assets/mathematical_model_zh/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

基础设施规划方要同时设计氢能服务设施及其电力供应，决定哪些地点开放、配置多大服务和制氢能力，并为出行选择依赖相应设施的路线。设施覆盖、绕行距离和服务比例须满足规定要求，制氢用电还受到可再生能源供给、电网传输能力与节点平衡限制。各设施收到的氢气必须与服务需求衔接。规划方希望统筹设施、电力线路、供电和氢气运输，降低建设及运营总支出。
<!-- benchmark:scenario-summary:end -->


200 座加氢站共用一个有限可再生电源和相连的制氢电网，三个大实例各有 5,001、5,002、5,003 个可调度的制氢节点。每站留出一个来源平衡需求后，仍可分别独立调整 1,000,000、1,000,200、1,000,400 个真实供货量。求解器保留风险锥、服务公平性和选址约束，再用 Gurobi 联合求出各站供货、绿电使用和输电。由覆盖指示唯一确定的三次乘积按原式恢复。检查器重算每个制氢点的用电、输电潮流、容量、进口电力和终端收货。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

He, Long; Ke, Nan; Mao, Ruijiu; Qi, Wei; Zhang, Hongcai. (2024). From Curtailed Renewable Energy to Green Hydrogen: Infrastructure Planning for Hydrogen Fuel-Cell Vehicles. Manufacturing & Service Operations Management, 26(5), 1750–1767. [DOI: 10.1287/msom.2022.0381](https://doi.org/10.1287/msom.2022.0381)

```bibtex
@article{P0034,
  author = {He, Long and Ke, Nan and Mao, Ruijiu and Qi, Wei and Zhang, Hongcai},
  title = {{From Curtailed Renewable Energy to Green Hydrogen: Infrastructure Planning for Hydrogen Fuel-Cell Vehicles}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2024},
  volume = {26},
  number = {5},
  pages = {1750--1767},
  doi = {10.1287/msom.2022.0381},
  url = {https://doi.org/10.1287/msom.2022.0381}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/msom.2022.0381) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/msom.2022.0381)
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
