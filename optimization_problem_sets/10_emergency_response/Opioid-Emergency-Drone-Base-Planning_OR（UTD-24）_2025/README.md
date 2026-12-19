<a name="english"></a>

# Drone Bases and Response Delays for Opioid Overdose Requests

[English](#english) · [简体中文](#chinese)

**P0018** · Emergency Response

Unmanned Aerial Vehicles. Select drone bases, the fleet at each base, and coverage areas to control response delays.

**Source paper:** Drone-Delivery Network for Opioid Overdose: Nonlinear Integer Queueing-Optimization Models and Methods

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0018 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0018 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An emergency service locates drone bases to respond to opioid overdose requests. It chooses which candidate bases to open, assigns each demand location to an eligible base, and gives each open base either one or two drones. Coverage eligibility, a limit on open bases, a fixed drone total, and workload margins constrain the design. Request frequencies, travel distances, and service durations jointly affect response delays. The service seeks a lower overall response measure that combines flight time and workload-related waiting while satisfying these resource requirements.
<!-- benchmark:scenario-summary:end -->


Each large instance contains a single closed service ring with 500,000, 500,001 or 500,002 positive-demand regions. Every region can dispatch to its own or its next base, giving 1,000,000, 1,000,002 or 1,000,004 selectable assignment variables. All bases share one standby fleet. A full-ring dynamic program and fleet prices give a global bound. Gurobi checks the original model in sections using the shared boundaries and allocated fleet. All-own-base, all-next-base and two alternating assignments are verified against the original queue and reserve constraints.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Lejeune, Miguel A.; Ma, Wenbo. (2025). Drone-Delivery Network for Opioid Overdose: Nonlinear Integer Queueing-Optimization Models and Methods. Operations Research, 73(1), 86–108. [DOI: 10.1287/opre.2022.0489](https://doi.org/10.1287/opre.2022.0489)

```bibtex
@article{P0018,
  author = {Lejeune, Miguel A. and Ma, Wenbo},
  title = {{Drone-Delivery Network for Opioid Overdose: Nonlinear Integer Queueing-Optimization Models and Methods}},
  journal = {Operations Research},
  year = {2025},
  volume = {73},
  number = {1},
  pages = {86--108},
  doi = {10.1287/opre.2022.0489},
  url = {https://doi.org/10.1287/opre.2022.0489}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2022.0489) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2022.0489)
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

# 阿片类药物过量急救的无人机基地与响应延迟安排

[English](#english) · [简体中文](#chinese)

**P0018** · 应急响应

无人机。选择无人机基地、每个基地的机队配置及覆盖范围，以控制响应延迟。

**论文原名：** Drone-Delivery Network for Opioid Overdose: Nonlinear Integer Queueing-Optimization Models and Methods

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

急救服务机构要为阿片类药物过量求助布置无人机基地，决定开放地点、各需求地区归哪个基地负责，以及开放基地采用一架还是两架无人机。候选基地的服务范围、可开放基地数量和无人机总数均已限定，承接的求助负荷还要保留规定余量。不同地区的求助频率、飞行距离和服务耗时会共同影响响应延迟。机构希望在这些资源与负荷要求下，降低同时考虑飞行和等待的整体响应指标。
<!-- benchmark:scenario-summary:end -->


三个大实例各有一条闭合的急救服务环，包含 500,000、500,001、500,002 个有需求的服务区。每区可分配给本基地或下一基地，分别有 1,000,000、1,000,002、1,000,004 个可选分配变量。各基地共用一个备勤机队。全环动态规划及机队价格给出全局下界，Gurobi 按相邻边界和分配的机队核对原模型。全部就近、全部顺延及两种交替分配均按原排队与备勤约束验解。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Lejeune, Miguel A.; Ma, Wenbo. (2025). Drone-Delivery Network for Opioid Overdose: Nonlinear Integer Queueing-Optimization Models and Methods. Operations Research, 73(1), 86–108. [DOI: 10.1287/opre.2022.0489](https://doi.org/10.1287/opre.2022.0489)

```bibtex
@article{P0018,
  author = {Lejeune, Miguel A. and Ma, Wenbo},
  title = {{Drone-Delivery Network for Opioid Overdose: Nonlinear Integer Queueing-Optimization Models and Methods}},
  journal = {Operations Research},
  year = {2025},
  volume = {73},
  number = {1},
  pages = {86--108},
  doi = {10.1287/opre.2022.0489},
  url = {https://doi.org/10.1287/opre.2022.0489}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2022.0489) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2022.0489)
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
