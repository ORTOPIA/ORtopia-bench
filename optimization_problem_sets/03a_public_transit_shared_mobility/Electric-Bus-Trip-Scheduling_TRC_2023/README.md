<a name="english"></a>

# Electric-bus operations on a time-and-location network

[English](#english) · [简体中文](#chinese)

**P0274** · Public Transit and Shared Mobility

**Source paper:** Integrated electric bus timetabling and scheduling problem

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0274 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A bus operator selects departure, waiting, travel, and service connections for electric buses on a supplied space-time network. Each vehicle must leave the common origin, reach the destination, and maintain connected flows at intermediate nodes. Pickup and drop-off counts for each request must match on the same vehicle. Whole-trip energy limits, specified mutually exclusive connections, and required coverage groups also apply. Energy use is accumulated across each vehicle’s selected connections, and the objective minimizes their total cost while meeting the stated service requirements.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Xu, Xiaoming; Yu, Yanhong; Long, Jiancheng. (2023). Integrated electric bus timetabling and scheduling problem. Transportation Research Part C: Emerging Technologies, 149, Article 104057. [DOI: 10.1016/j.trc.2023.104057](https://doi.org/10.1016/j.trc.2023.104057)

```bibtex
@article{P0274,
  author = {Xu, Xiaoming and Yu, Yanhong and Long, Jiancheng},
  title = {{Integrated electric bus timetabling and scheduling problem}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2023},
  volume = {149},
  pages = {104057},
  doi = {10.1016/j.trc.2023.104057},
  url = {https://doi.org/10.1016/j.trc.2023.104057}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2023.104057) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2023.104057)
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

# 电动公交的时空运行与电量安排

[English](#english) · [简体中文](#chinese)

**P0274** · 公交与共享出行运营

**论文原名：** Integrated electric bus timetabling and scheduling problem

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

公交运营方在已给定的时空运行网络上选择各辆电动公交的出发、等待、行驶和服务连接。车辆必须从共同起点出发并到达终点，中间保持运行衔接，同一车辆的请求接载与送达次数需要匹配。方案还须满足每车全程电量上限，以及输入中明确指定的连接互斥和必须覆盖要求。电量按各车选中连接的全程消耗累计核算，运营方希望在满足这些服务与资源条件下，降低全部车辆所用连接的总费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Xu, Xiaoming; Yu, Yanhong; Long, Jiancheng. (2023). Integrated electric bus timetabling and scheduling problem. Transportation Research Part C: Emerging Technologies, 149, Article 104057. [DOI: 10.1016/j.trc.2023.104057](https://doi.org/10.1016/j.trc.2023.104057)

```bibtex
@article{P0274,
  author = {Xu, Xiaoming and Yu, Yanhong and Long, Jiancheng},
  title = {{Integrated electric bus timetabling and scheduling problem}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2023},
  volume = {149},
  pages = {104057},
  doi = {10.1016/j.trc.2023.104057},
  url = {https://doi.org/10.1016/j.trc.2023.104057}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2023.104057) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2023.104057)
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
