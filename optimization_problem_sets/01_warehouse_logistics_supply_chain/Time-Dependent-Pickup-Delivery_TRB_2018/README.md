<a name="english"></a>

# Choosing Pickup-and-Delivery Routes with Time-Varying Travel Speeds

[English](#english) · [简体中文](#chinese)

**P0415** · Warehousing, Logistics and Supply Chains

**Source paper:** The time-dependent pickup and delivery problem with time windows

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0415 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0415 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A transport operator chooses which pickup-and-delivery requests to accept and how to route a limited fleet. Accepted requests must be collected before delivery by the same vehicle, with payload capacity and service time windows respected. Road speeds vary over time, so travel crossing several speed periods is accumulated continuously; service and waiting also consume operating time. The objective maximizes accepted-request revenue after vehicle activation and total journey-time costs, allowing requests to be declined when they do not fit a profitable feasible plan.
<!-- benchmark:scenario-summary:end -->

The large cases contain two pickup appointment windows competing for five vehicles. Each compressed request row contains the pickup and delivery positions, load and fare; distances are absolute position differences. The generator evaluates FIFO travel under all seven speed intervals for every feasible singleton and pair and solves the resulting Gurobi route master. The checker replays all events of the submitted routes using the original time-dependent travel equations. Large cases require NumPy and gurobipy.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Sun, Peng; Veelenturf, Lucas P.; Hewitt, Mike; Van Woensel, Tom. (2018). The time-dependent pickup and delivery problem with time windows. Transportation Research Part B: Methodological, 116, 1–24. [DOI: 10.1016/j.trb.2018.07.002](https://doi.org/10.1016/j.trb.2018.07.002)

```bibtex
@article{P0415,
  author = {Sun, Peng and Veelenturf, Lucas P. and Hewitt, Mike and Van Woensel, Tom},
  title = {{The time-dependent pickup and delivery problem with time windows}},
  journal = {Transportation Research Part B: Methodological},
  year = {2018},
  volume = {116},
  pages = {1--24},
  doi = {10.1016/j.trb.2018.07.002},
  url = {https://doi.org/10.1016/j.trb.2018.07.002}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2018.07.002) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2018.07.002)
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

# 行驶速度随时间变化时的取送路线选择

[English](#english) · [简体中文](#chinese)

**P0415** · 仓储、物流、供应链

**论文原名：** The time-dependent pickup and delivery problem with time windows

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0415 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

运输运营者面对具有取货点、送货点和服务时间窗的订单，决定接收哪些请求以及如何安排有限车队。接受的请求必须由同一辆车先取后送，全程载重保持在容量范围内。道路速度随时间变化，车辆跨越不同时段时需要连续累计行驶进度，服务和等待也占用运营时间。目标是使已服务订单收入扣除车辆使用费及完整行程时间费用后的净收益最高，允许放弃不合算或难以满足的请求。
<!-- benchmark:scenario-summary:end -->

大实例包含两批定时取货预约，共用五台车。每个请求的取、送位置、载重和收入由压缩表给出，距离为两位置之差的绝对值。生成器对所有可能的单请求和双请求路线计算分时速度下的最早返回时刻，再由 Gurobi 选择路线。检查器按原有七个速度时段逐段回放提交路线。大实例求解需要 NumPy 和 gurobipy。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Sun, Peng; Veelenturf, Lucas P.; Hewitt, Mike; Van Woensel, Tom. (2018). The time-dependent pickup and delivery problem with time windows. Transportation Research Part B: Methodological, 116, 1–24. [DOI: 10.1016/j.trb.2018.07.002](https://doi.org/10.1016/j.trb.2018.07.002)

```bibtex
@article{P0415,
  author = {Sun, Peng and Veelenturf, Lucas P. and Hewitt, Mike and Van Woensel, Tom},
  title = {{The time-dependent pickup and delivery problem with time windows}},
  journal = {Transportation Research Part B: Methodological},
  year = {2018},
  volume = {116},
  pages = {1--24},
  doi = {10.1016/j.trb.2018.07.002},
  url = {https://doi.org/10.1016/j.trb.2018.07.002}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2018.07.002) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2018.07.002)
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

## 实测订单实例

[美团午餐时段的五单取送计划](empirical_data/P0415_I011/README.md)使用实际下单、预计出餐、承诺送达和相对位置。七段有效速度来自 5,967 笔此前的独单波次。在给定车次与成本设定下，最优方案使用一辆车完成三单，规划净收益为 140.847164 个实验成本单位。
