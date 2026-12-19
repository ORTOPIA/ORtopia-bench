<a name="english"></a>

# Collection Routes with Time Windows and Queued Depot Unloading

[English](#english) · [简体中文](#chinese)

**P0094** · Warehousing, Logistics and Supply Chains

**Source paper:** The multi-trip vehicle routing problem with time windows and unloading queue at depot

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0094 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A collection fleet visits customers within service time windows and may make several depot-return trips during the day. Planning includes each trip’s sequence and departure time as well as a continuous unloading reservation. A vehicle remains occupied throughout travel, service, waiting, and unloading. Load capacity, available vehicles, and simultaneous unloading positions are limited, and every customer must be served exactly once. The operator seeks the shortest total driving distance across the full day’s collection work.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Large collection and unloading schedules

One depot serves collection stops on a single road cycle. Three of every sixteen stops are early customers with a one-unit pickup. Each of the other thirteen fills a vehicle in a later time window. Early customers can be visited individually or as ordered adjacent pairs. Vehicles remain occupied until unloading finishes and can then begin another trip. Delaying an early unloading reservation competes with the late peak for vehicles and unloading positions.

| Case | Customer coverage equalities | Selectable early trip and unloading choices | Gurobi binary columns | Gurobi rows |
| --- | ---: | ---: | ---: | ---: |
| I001 | 1,000,000 | 1,312,500 | 2,125,000 | 1,000,009 |
| I002 | 1,000,016 | 1,312,521 | 2,125,034 | 1,000,025 |
| I003 | 1,000,032 | 1,312,542 | 2,125,068 | 1,000,041 |

Each customer equality is necessary. Removing its singleton from a complete singleton schedule misses precisely that pickup. Gurobi loads the complete nondominated trip domain of (44)–(48), including compulsory late trips, five fleet-event rows and four unloading-slot rows. At most one of the two adjacent pairs in each early triple can be used. Subtracting the larger pair saving for every triple from the full singleton distance gives a global distance lower bound. A verified joint fleet schedule attains it.

Submit the least-significant-bit-first packed `collection_vector` and its original route distance `objective`. The input's `columns` field gives the column order by unloading slot, sequence and group, followed by the late trips in customer order. The exporter `tools/solution_io.py` can also accept all original named binary values `theta[0]` through `theta[column count−1]`. From this problem directory, run `python generator.py --scale large --collection-wheel --size 1000000 --seed 20260995 --time-limit 3600 --out generated/I001` for the first case. For each subsequent case add 16 customers and increment the seed by one.

## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Huang, Nan; Li, Jiliu; Zhu, Wenbin; Qin, Hu. (2021). The multi-trip vehicle routing problem with time windows and unloading queue at depot. Transportation Research Part E: Logistics and Transportation Review, 152, Article 102370. [DOI: 10.1016/j.tre.2021.102370](https://doi.org/10.1016/j.tre.2021.102370)

```bibtex
@article{P0094,
  author = {Huang, Nan and Li, Jiliu and Zhu, Wenbin and Qin, Hu},
  title = {{The multi-trip vehicle routing problem with time windows and unloading queue at depot}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2021},
  volume = {152},
  pages = {102370},
  doi = {10.1016/j.tre.2021.102370},
  url = {https://doi.org/10.1016/j.tre.2021.102370}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2021.102370) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2021.102370)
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

# 带客户时间窗与车场卸货排队的多趟收集运输

[English](#english) · [简体中文](#chinese)

**P0094** · 仓储、物流、供应链

**论文原名：** The multi-trip vehicle routing problem with time windows and unloading queue at depot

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

收集运输车队需要在客户允许的时间窗内取货，并多次返回车场卸货。计划不仅决定每趟访问顺序和出发时间，还要预约连续的卸货时隙；车辆从出发到等待并完成卸货期间一直被占用。车辆装载量、同时可用车辆数和同时卸货的位置数均有限，每个客户必须恰好服务一次。运营者希望在完成全天收集任务的同时，使总行驶距离尽可能短。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 大实例与卸货调度

三个实例各有一个仓库，收货点沿同一条环路排列。每 16 个站点中有 3 家早间客户，每家装一单位货，另外 13 家晚间客户各装满一辆车。早间可单独收货，也可连续收取两个相邻站点。车辆回库后一直占用至卸货结束，随后可再次出车。早班车推迟卸货会占用晚高峰的车辆或卸货位。

| 实例 | 客户覆盖等式 | 可改变的早间行程与卸货列 | Gurobi 二元列 | Gurobi 约束 |
| --- | ---: | ---: | ---: | ---: |
| I001 | 1,000,000 | 1,312,500 | 2,125,000 | 1,000,009 |
| I002 | 1,000,016 | 1,312,521 | 2,125,034 | 1,000,025 |
| I003 | 1,000,032 | 1,312,542 | 2,125,068 | 1,000,041 |

每条客户覆盖等式都能单独检验：在全单客户行程中去掉一趟车，仅该客户漏收。Gurobi 实载式 (44)–(48) 的完整非支配行程集，含晚间必选列、5 条车队事件约束和 4 条卸货时段约束。每个早间三客户组至多选择一对，在全单客户里程上减去每组两种邻接组合中的最大节省量，得到全局距离下界。已验证的共同车队排班达到此界。

提交 `collection_vector` 和原始总里程 `objective`。位序按卸货时段、客户访问顺序、组号排列，之后依客户编号列出晚间行程。输入的 `columns` 说明完整顺序。也可通过 `tools/solution_io.py` 提交全部具名二元变量 `theta[0]` 至 `theta[列数−1]`。从本题目录运行 `python generator.py --scale large --collection-wheel --size 1000000 --seed 20260995 --time-limit 3600 --out generated/I001` 可复现首例。后两例的客户数每次增加 16，种子每次加 1。

## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Huang, Nan; Li, Jiliu; Zhu, Wenbin; Qin, Hu. (2021). The multi-trip vehicle routing problem with time windows and unloading queue at depot. Transportation Research Part E: Logistics and Transportation Review, 152, Article 102370. [DOI: 10.1016/j.tre.2021.102370](https://doi.org/10.1016/j.tre.2021.102370)

```bibtex
@article{P0094,
  author = {Huang, Nan and Li, Jiliu and Zhu, Wenbin and Qin, Hu},
  title = {{The multi-trip vehicle routing problem with time windows and unloading queue at depot}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2021},
  volume = {152},
  pages = {102370},
  doi = {10.1016/j.tre.2021.102370},
  url = {https://doi.org/10.1016/j.tre.2021.102370}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2021.102370) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2021.102370)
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
