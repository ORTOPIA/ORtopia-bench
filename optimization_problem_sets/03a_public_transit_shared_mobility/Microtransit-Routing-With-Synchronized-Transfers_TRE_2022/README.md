<a name="english"></a>

# Passenger service with synchronized transfers

[English](#english) · [简体中文](#chinese)

**P0112** · Public Transit and Shared Mobility

**Source paper:** The pickup and delivery problem with synchronized en-route transfers for microtransit planning

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0112 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0112 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0112 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A microtransit operator routes vehicles and passengers while allowing transfers between vehicles along the journey. Decisions include vehicle routes, passenger carriage, pickup times, and waiting at transfer points. Capacity must hold on every road segment, every request must reach its designated destination, and transferring vehicles must be present at the same node during overlapping intervals. The operator minimizes a weighted combination of vehicle travel, passenger pickup time, demand-weighted carriage costs, and vehicle dwelling time.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Fu, Zhexi; Chow, Joseph Y.J. (2022). The pickup and delivery problem with synchronized en-route transfers for microtransit planning. Transportation Research Part E: Logistics and Transportation Review, 157, Article 102562. [DOI: 10.1016/j.tre.2021.102562](https://doi.org/10.1016/j.tre.2021.102562)

```bibtex
@article{P0112,
  author = {Fu, Zhexi and Chow, Joseph Y.J.},
  title = {{The pickup and delivery problem with synchronized en-route transfers for microtransit planning}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2022},
  volume = {157},
  pages = {102562},
  doi = {10.1016/j.tre.2021.102562},
  url = {https://doi.org/10.1016/j.tre.2021.102562}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2021.102562) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2021.102562)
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

## Decisions and verification for large instances

Each large case uses 250, 251 or 252 nine-seat vehicles on one four-stop line. Riders choose a vehicle for each ridden leg and can transfer at the synchronized intermediate stop. The generator solves with spare capacity, calibrates each bus to its measured peak load, and solves again. Use `--level large --fleet-size 250` for the first case size. A `fleet_policy` includes routes, vehicle clocks and dwell, and each rider’s legs and times. The verifier reconstructs the original vehicle flows, capacity, transfer and timing constraints.

---

<a name="chinese"></a>

# 允许途中同步换乘的乘客接送

[English](#english) · [简体中文](#chinese)

**P0112** · 公交与共享出行运营

**论文原名：** The pickup and delivery problem with synchronized en-route transfers for microtransit planning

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

微公交运营商需要安排多辆车接送乘客，并允许乘客在途中换乘其他车辆。方案要同时决定车辆路线、乘客随车路径、接送时间以及换乘地点的等待停留。每段行程都不能超过车辆容量，乘客必须从指定上车点到达下车点；实际换乘时，两辆车在同一地点的停留时间需要重叠。运营者希望综合降低车辆行驶、乘客接取时间、随车运输和车辆驻留的加权费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Fu, Zhexi; Chow, Joseph Y.J. (2022). The pickup and delivery problem with synchronized en-route transfers for microtransit planning. Transportation Research Part E: Logistics and Transportation Review, 157, Article 102562. [DOI: 10.1016/j.tre.2021.102562](https://doi.org/10.1016/j.tre.2021.102562)

```bibtex
@article{P0112,
  author = {Fu, Zhexi and Chow, Joseph Y.J.},
  title = {{The pickup and delivery problem with synchronized en-route transfers for microtransit planning}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2022},
  volume = {157},
  pages = {102562},
  doi = {10.1016/j.tre.2021.102562},
  url = {https://doi.org/10.1016/j.tre.2021.102562}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2021.102562) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2021.102562)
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

## 大实例的决策与验解

三组大实例在同一条四站线路上分别安排 250、251、252 辆车，每辆最多载九人。每名乘客可在实际乘坐的路段选择车辆，贯穿两个路段的乘客还可以在同一站同步换车。生成器先在有余量的车辆容量下求解，用各车实际峰值校准座位，再按校准容量求解。可用 `--level large --fleet-size 250` 重现第一例的尺寸。提交 `fleet_policy` 时需给出行车路线、车钟、停留、每名乘客的乘车路段和时间。验解器重建原始车辆流、座位、换乘及时间约束。
