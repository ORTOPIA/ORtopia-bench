<a name="english"></a>

# Parcel Delivery with Shared Trips and Dedicated Vehicles

[English](#english) · [简体中文](#chinese)

**P0193** · Warehousing, Logistics and Supply Chains

**Source paper:** Tackling the crowdsourced shared-trip delivery problem at scale with a novel decomposition heuristic

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0193 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0193 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery platform combines private motorists with dedicated delivery vehicles. It chooses complete routes so that each parcel is delivered exactly once. Motorists may decline deliveries or collect parcels at a common depot, make deliveries, and continue to their personal destinations. Routes must respect parcel readiness and delivery deadlines, motorists’ arrival deadlines, vehicle capacities, and dedicated vehicles’ return limits. The platform minimizes detour and per-parcel compensation for motorists together with travel and activation costs for dedicated vehicles.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Large instances and route submissions

A single depot serves 500,000, 500,001 and 500,002 parcels across the three cases. Each stop on the cycle has one parcel and one commuter. All commuters share the orders with one dedicated vehicle. Each depot spoke takes R units and each commuter must reach their personal destination by R+1. They can travel empty or deliver one parcel at the previous, own or next stop. The dedicated car can take any one parcel and return to the depot.

| Case | Gurobi binary route choices | Gurobi constraints | Parcel coverage and shared-driver choice rows |
| --- | ---: | ---: | ---: |
| I001 | 2,500,000 | 1,500,002 | 1,000,000 |
| I002 | 2,500,005 | 1,500,005 | 1,000,002 |
| I003 | 2,500,010 | 1,500,008 | 1,000,004 |

The counts come from the complete route matrix before Gurobi presolve. Every route occurs in a feasible dispatch. All commuters can serve their own stop or deliver one stop clockwise or counterclockwise. The dedicated car can replace any commuter. Each parcel has an own-stop cost A and adjacent service adds a positive detour. At most one dedicated discount can be taken. Summing the own-stop costs and subtracting the largest discount gives a global lower bound, attained by assigning that parcel to the dedicated car. Gurobi reached its objective stop with a native bound of zero. The independent bound certifies optimality.

Submit the complete `ring_route_plan`. The `shared` object supports a default route and overrides indexed by commuter. Codes 0, 1, 2 and 3 mean empty, previous stop, own stop and next stop. Set `dedicated_order` to the parcel served by the dedicated car, or −1 for idle. For example, `{"shared":{"default":2,"overrides":[]},"dedicated_order":-1}` dispatches each commuter to their own stop. The exporter `tools/solution_io.py` also accepts all named binary choices `route[Sdriver,code]` and `route[D0,parcel]`. Supply the objective of the submitted dispatch in `objective_value`.

From this problem directory, run `python generator.py --scale large --size 500000 --customer-cycle --seed 20261122 --time-limit 3600 --out generated/I001` for the first case. Increment the size, seed and output case number by one for each subsequent case.

## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Yang, Dingtong; Hyland, Michael F.; Jayakrishnan, R. (2024). Tackling the crowdsourced shared-trip delivery problem at scale with a novel decomposition heuristic. Transportation Research Part E: Logistics and Transportation Review, 188, Article 103633. [DOI: 10.1016/j.tre.2024.103633](https://doi.org/10.1016/j.tre.2024.103633)

```bibtex
@article{P0193,
  author = {Yang, Dingtong and Hyland, Michael F. and Jayakrishnan, R.},
  title = {{Tackling the crowdsourced shared-trip delivery problem at scale with a novel decomposition heuristic}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2024},
  volume = {188},
  pages = {103633},
  doi = {10.1016/j.tre.2024.103633},
  url = {https://doi.org/10.1016/j.tre.2024.103633}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2024.103633) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2024.103633)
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

# 共享私家车行程与专用车辆联合配送包裹

[English](#english) · [简体中文](#chinese)

**P0193** · 仓储、物流、供应链

**论文原名：** Tackling the crowdsourced shared-trip delivery problem at scale with a novel decomposition heuristic

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0193 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

配送平台利用有个人出行计划的私家车和专用配送车共同运送包裹。平台需要选择各车的完整配送路线，使每个订单只被配送一次。私家车可以不接单，也可先到公共仓库取货，再绕行投递后前往个人终点。路线须满足包裹备妥和投递截止时刻、个人行程期限、专用车回仓期限及车辆容量。目标是降低私家车绕行与逐单补偿，以及专用车行驶和启用费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 大实例与路线提交

三例的单个仓库分别服务 500,000、500,001、500,002 个包裹。每个环路站点对应一个包裹和一名通勤司机，全体司机与一辆专用车竞争同一批订单。入库后到站点的时间为 R，司机须在 R+1 内到达自己的终点。因此每名司机可以空跑，或向左邻、本站、右邻送一件。专用车可以送任意一件并返回仓库。

| 实例 | Gurobi 二元路线变量 | Gurobi 约束 | 订单覆盖与司机必选约束 |
| --- | ---: | ---: | ---: |
| I001 | 2,500,000 | 1,500,002 | 1,000,000 |
| I002 | 2,500,005 | 1,500,005 | 1,000,002 |
| I003 | 2,500,010 | 1,500,008 | 1,000,004 |

计数取自 Gurobi 预求解前的完整路线模型。每一种路线都能出现在可行配送中。全体司机各送本站或沿环同向送到邻站，均可覆盖全部订单。专用车可替代任一司机。每份订单的本站成本为 A，邻站配送须支付正的绕行费用。专用车至多节省一份订单的折扣，因此全体本站成本之和减去最大折扣为全局下界；将该订单交给专用车恰好达到此值。Gurobi 达到指定目标后停止，其原生日志的界为 0。全局最优性由此独立下界证明。

使用 `ring_route_plan` 提交完整方案。`shared` 支持默认值及按司机编号列出的例外，路线代码 0、1、2、3 分别为空跑、左邻、本站、右邻。`dedicated_order` 为专用车配送的包裹编号，空闲时填 −1。例如 `{"shared":{"default":2,"overrides":[]},"dedicated_order":-1}` 表示全部由本站司机配送。也可通过 `tools/solution_io.py` 提交全部具名二元变量 `route[S司机,代码]` 和 `route[D0,包裹]`，同时填写本方案的 `objective_value`。

在本题目录运行 `python generator.py --scale large --size 500000 --customer-cycle --seed 20261122 --time-limit 3600 --out generated/I001` 可复现首例。后两例分别将规模、种子和输出目录递增一位。

## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Yang, Dingtong; Hyland, Michael F.; Jayakrishnan, R. (2024). Tackling the crowdsourced shared-trip delivery problem at scale with a novel decomposition heuristic. Transportation Research Part E: Logistics and Transportation Review, 188, Article 103633. [DOI: 10.1016/j.tre.2024.103633](https://doi.org/10.1016/j.tre.2024.103633)

```bibtex
@article{P0193,
  author = {Yang, Dingtong and Hyland, Michael F. and Jayakrishnan, R.},
  title = {{Tackling the crowdsourced shared-trip delivery problem at scale with a novel decomposition heuristic}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2024},
  volume = {188},
  pages = {103633},
  doi = {10.1016/j.tre.2024.103633},
  url = {https://doi.org/10.1016/j.tre.2024.103633}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2024.103633) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2024.103633)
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
