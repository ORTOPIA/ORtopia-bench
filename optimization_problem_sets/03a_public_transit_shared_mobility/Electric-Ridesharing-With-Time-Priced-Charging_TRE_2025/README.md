<a name="english"></a>

# Electric ride sharing with timed charging

[English](#english) · [简体中文](#chinese)

**P0055** · Public Transit and Shared Mobility

Energy and Infrastructure. Coordinate vehicle or flight service plans with replenishment plans, choosing charging times, durations, or energy quantities.

**Source paper:** The electric vehicle dial-a-ride problem: Integrating ride-sharing and time-of-use electricity pricing

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0055 mathematical model, page 1 of 5](assets/mathematical_model/page-01.svg)

![P0055 mathematical model, page 2 of 5](assets/mathematical_model/page-02.svg)

![P0055 mathematical model, page 3 of 5](assets/mathematical_model/page-03.svg)

![P0055 mathematical model, page 4 of 5](assets/mathematical_model/page-04.svg)

![P0055 mathematical model, page 5 of 5](assets/mathematical_model/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An electric ride-sharing operator schedules passenger service and charging stops, choosing charging start and finish times under time-of-use electricity prices. All requests must be served within vehicle capacity, service windows, ride-time limits, energy requirements, and minimum return charge. Vehicles must be empty while charging. The specified service sequence also prevents a vehicle from going directly from a pickup to that request's own drop-off. The operator coordinates routes and charging to minimize electricity costs, distance-based travel costs, and the cost of passenger ride time beyond a direct journey.
<!-- benchmark:scenario-summary:end -->


One vehicle serves 512, 516 and 520 ride requests. The verifier checks the chosen arcs, passenger loads, battery levels, service times and time-of-use charging bills. The reference tours attain the original travel bound. The direct decision counts for I001, I002 and I003 are at least 1,038,360, 1,054,728 and 1,071,224, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Dong, Huichang; Luo, Zhixing; Huang, Nan; Hu, Hongjian; Qin, Hu. (2025). The electric vehicle dial-a-ride problem: Integrating ride-sharing and time-of-use electricity pricing. Transportation Research Part E: Logistics and Transportation Review, 194, Article 103946. [DOI: 10.1016/j.tre.2024.103946](https://doi.org/10.1016/j.tre.2024.103946)

```bibtex
@article{P0055,
  author = {Dong, Huichang and Luo, Zhixing and Huang, Nan and Hu, Hongjian and Qin, Hu},
  title = {{The electric vehicle dial-a-ride problem: Integrating ride-sharing and time-of-use electricity pricing}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2025},
  volume = {194},
  pages = {103946},
  doi = {10.1016/j.tre.2024.103946},
  url = {https://doi.org/10.1016/j.tre.2024.103946}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2024.103946) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2024.103946)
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

# 分时充电的电动共享乘车服务

[English](#english) · [简体中文](#chinese)

**P0055** · 公交与共享出行运营

能源与基础设施。联合选择车辆或飞行服务计划与补能计划，决定充电时机、时长或电量。

**论文原名：** The electric vehicle dial-a-ride problem: Integrating ride-sharing and time-of-use electricity pricing

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 6 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 6 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 6 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 6 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 6 页](assets/mathematical_model_zh/page-05.svg)

![数学模型，第 6 页，共 6 页](assets/mathematical_model_zh/page-06.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

电动共享乘车运营商安排车辆接送乘客，并结合分时电价决定充电站停靠和充电起止时间。所有请求都要完成，路线受车辆载客容量、服务时间窗、最长乘车时间、行驶耗电及返场保留电量限制，充电时车辆须为空载。接送次序还须遵守给定规则，包括接客后不能直接驶向该请求的下车点。运营商在保证这些服务和电量要求的同时，权衡绕行与等待充电的影响，使充电支出、行驶距离费用和乘客超出直达时间的乘车代价合计最低。
<!-- benchmark:scenario-summary:end -->


一辆电动拼车服务车分别承担 512、516、520 个订单。不同订单间的取送弧可变，车上载客量、电量、服务时间和分时充电计费逐项核验。可行路线达到原问题的行程下界。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,038,360、1,054,728、1,071,224 个。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Dong, Huichang; Luo, Zhixing; Huang, Nan; Hu, Hongjian; Qin, Hu. (2025). The electric vehicle dial-a-ride problem: Integrating ride-sharing and time-of-use electricity pricing. Transportation Research Part E: Logistics and Transportation Review, 194, Article 103946. [DOI: 10.1016/j.tre.2024.103946](https://doi.org/10.1016/j.tre.2024.103946)

```bibtex
@article{P0055,
  author = {Dong, Huichang and Luo, Zhixing and Huang, Nan and Hu, Hongjian and Qin, Hu},
  title = {{The electric vehicle dial-a-ride problem: Integrating ride-sharing and time-of-use electricity pricing}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2025},
  volume = {194},
  pages = {103946},
  doi = {10.1016/j.tre.2024.103946},
  url = {https://doi.org/10.1016/j.tre.2024.103946}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2024.103946) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2024.103946)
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
