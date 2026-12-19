<a name="english"></a>

# Dial-a-Ride Service with Interchange and Crowding Perception

[English](#english) · [简体中文](#chinese)

**P0047** · Public Transit and Shared Mobility

**Source paper:** The multi-vehicle dial-a-ride problem with interchange and perceived passenger travel times

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0047 mathematical model, page 1 of 5](assets/mathematical_model_en/page-01.svg)

![P0047 mathematical model, page 2 of 5](assets/mathematical_model_en/page-02.svg)

![P0047 mathematical model, page 3 of 5](assets/mathematical_model_en/page-03.svg)

![P0047 mathematical model, page 4 of 5](assets/mathematical_model_en/page-04.svg)

![P0047 mathematical model, page 5 of 5](assets/mathematical_model_en/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A dial-a-ride operator routes vehicles to collect and deliver passengers, allowing transfers between vehicles at a common interchange. Vehicle capacity, service windows, and route-duration limits constrain operations. Transfers require coordinated unloading, waiting, and boarding so that passengers can continue their journeys. Crowding increases perceived travel time, so the plan must respect passenger limits on perceived ride duration as well as actual timing requirements. The operator aims to complete all pickups and deliveries at minimum total vehicle travel cost while meeting these service conditions.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Gkiotsalitis, K.; Nikolopoulou, A. (2023). The multi-vehicle dial-a-ride problem with interchange and perceived passenger travel times. Transportation Research Part C: Emerging Technologies, 156, Article 104353. [DOI: 10.1016/j.trc.2023.104353](https://doi.org/10.1016/j.trc.2023.104353)

```bibtex
@article{P0047,
  author = {Gkiotsalitis, K. and Nikolopoulou, A.},
  title = {{The multi-vehicle dial-a-ride problem with interchange and perceived passenger travel times}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2023},
  volume = {156},
  pages = {104353},
  doi = {10.1016/j.trc.2023.104353},
  url = {https://doi.org/10.1016/j.trc.2023.104353}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2023.104353) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2023.104353)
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


### Large passenger and fleet instances

The three large cases schedule 150, 151 and 152 passengers with 50, 51 and 51 vehicles, respectively. Both legs use the same fleet, and the passengers' transfer times link the pickup and delivery schedules. Complete feasible trips establish at least 1,478,100, 1,576,818 and 1,584,417 selectable vehicle–road-arc assignments in these cases. Each counted directed road arc occurs in a feasible schedule that can be assigned to the specified vehicle.

The generator constructs a reference schedule, calibrates the service conditions and solves the final model. These steps share one 3,600-second limit per instance.

<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 考虑换乘与拥挤感受的拨召车辆服务

[English](#english) · [简体中文](#chinese)

**P0047** · 公交与共享出行运营

**论文原名：** The multi-vehicle dial-a-ride problem with interchange and perceived passenger travel times

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 5 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 5 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 5 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 5 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 5 页](assets/mathematical_model_zh/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

拨召车辆运营者要为乘客安排接送路线，并允许乘客在共同换乘地点改乘另一辆车。每段路线、车辆载客量和服务时间都有约束，换乘还需要协调卸客、等待和接客，确保乘客能衔接后续行程。拥挤会放大乘客对旅行时间的感受，因此安排不仅检查实际时刻，还限制计入拥挤影响的感知乘车时长。运营者希望在完成全部接送并满足这些服务要求的前提下，降低车辆行驶总费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Gkiotsalitis, K.; Nikolopoulou, A. (2023). The multi-vehicle dial-a-ride problem with interchange and perceived passenger travel times. Transportation Research Part C: Emerging Technologies, 156, Article 104353. [DOI: 10.1016/j.trc.2023.104353](https://doi.org/10.1016/j.trc.2023.104353)

```bibtex
@article{P0047,
  author = {Gkiotsalitis, K. and Nikolopoulou, A.},
  title = {{The multi-vehicle dial-a-ride problem with interchange and perceived passenger travel times}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2023},
  volume = {156},
  pages = {104353},
  doi = {10.1016/j.trc.2023.104353},
  url = {https://doi.org/10.1016/j.trc.2023.104353}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2023.104353) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2023.104353)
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


### 大实例的乘客与车队

三个大实例分别安排 150、151 和 152 名乘客，分别使用 50、51 和 51 辆车。接载行程和送达行程共用车队，各乘客的两段行程通过换乘时刻相连。可行路线检验证实，三个实例分别至少有 1,478,100、1,576,818 和 1,584,417 个可改变的车辆道路弧选择。计数只纳入能被一辆车在完整可行调度中实际驶过的有向道路弧。

生成器先构造参考路线，再标定服务条件并求解最终模型。每个实例的这些步骤合计共享 3,600 秒。

<!-- benchmark:standard-submission:start -->
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
