<a name="english"></a>

# Patient Appointment and Service Timing across Clinical Stations

[English](#english) · [简体中文](#chinese)

**P0001** · Healthcare

**Source paper:** Design of Patient Visit Itineraries in Tandem Systems

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0001 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0001 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A hospital schedules appointments for patients who visit several clinical stations in a fixed order, with one server at each station. Service durations are uncertain, so one appointment schedule must accommodate different duration scenarios while coordinating patient readiness, completion at earlier stations, and staff availability. The hospital balances ordinary patient waiting, more usable breaks between visits, staff idle time, usable staff breaks, and overtime. It seeks to reduce their combined average cost across the given scenarios.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Liu, Nan; Wan, Guohua; Wang, Shan. (2024). Design of Patient Visit Itineraries in Tandem Systems. Manufacturing & Service Operations Management, 26(3), 972–991. [DOI: 10.1287/msom.2023.0134](https://doi.org/10.1287/msom.2023.0134)

```bibtex
@article{P0001,
  author = {Liu, Nan and Wan, Guohua and Wang, Shan},
  title = {{Design of Patient Visit Itineraries in Tandem Systems}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2024},
  volume = {26},
  number = {3},
  pages = {972--991},
  doi = {10.1287/msom.2023.0134},
  url = {https://doi.org/10.1287/msom.2023.0134}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2023.0134) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2023.0134)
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

Two clinic stations serve the same patient queue. Submit an appointment at each station for every patient. The first appointment at station one is fixed at time zero. Five service scenarios share the roster. For large inputs, `clinic_appointments` contains two little-endian float64 times per patient, in input order, compressed with zlib and encoded in Base64. Include a numeric `objective`. The checker replays the earliest feasible service at each station and computes waiting, idle time and overtime in every scenario. A synchronized roster attains the overtime bound implied by total service time. Every remaining delay and excess-overtime term is nonnegative and carries a positive rate, so it vanishes in any optimal roster. Other feasible rosters are graded against the same original costs and constraints.

---

<a name="chinese"></a>

# 多站点诊疗中的患者预约与服务时间安排

[English](#english) · [简体中文](#chinese)

**P0001** · 医疗

**论文原名：** Design of Patient Visit Itineraries in Tandem Systems

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0001 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0001 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

医院要为依次经过多个诊疗站点的患者安排预约，各站只有一名医护人员，患者顺序事先固定。由于服务时长尚不确定，预约表需要在不同服务情景下都能衔接患者到达、前站结束和医护空闲时间。安排既考虑患者普通等待与可自由利用的间歇，也考虑医护空闲、可利用间歇和加班，希望降低这些时间成本在给定情景中的平均值。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Liu, Nan; Wan, Guohua; Wang, Shan. (2024). Design of Patient Visit Itineraries in Tandem Systems. Manufacturing & Service Operations Management, 26(3), 972–991. [DOI: 10.1287/msom.2023.0134](https://doi.org/10.1287/msom.2023.0134)

```bibtex
@article{P0001,
  author = {Liu, Nan and Wan, Guohua and Wang, Shan},
  title = {{Design of Patient Visit Itineraries in Tandem Systems}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2024},
  volume = {26},
  number = {3},
  pages = {972--991},
  doi = {10.1287/msom.2023.0134},
  url = {https://doi.org/10.1287/msom.2023.0134}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/msom.2023.0134) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/msom.2023.0134)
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

两处诊疗站共同服务一条患者队列。请为每位患者分别提交两站预约时间，第一位患者在第一站从零时刻开始。五种情景共用同一份预约表。大例的 `clinic_appointments` 按输入患者顺序存放两列小端 float64 时刻，再经 zlib 压缩和 Base64 编码，同时提交数值 `objective`。验解器为每种情景重建两站最早可行的服务开始时间，累加患者等待、人员空闲和加班。同步预约可以达到由总服务时长决定的加班下界。因此，求最优解时，超过该下界的所有正费率非负延误和加班均为零。其他可行预约也可提交，由相同的原始成本和约束评估。
