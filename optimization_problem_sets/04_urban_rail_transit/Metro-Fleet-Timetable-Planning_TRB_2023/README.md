<a name="english"></a>

# Allocating Rail Vehicles and Minute-by-Minute Services

[English](#english) · [简体中文](#chinese)

**P0409** · Urban Rail Transit

**Source paper:** Integrated optimization of rolling stock allocation and train timetables for urban rail transit networks: A benders decomposition approach

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0409 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A rail operator allocates vehicles from two depots to two lines and schedules departures, arrivals, waits, turnarounds, and depot movements at minute resolution. Depot capacities and line allocations limit vehicles operating away from each depot, and the plan must restore initial depot inventories by its end. Service departures and arrivals also satisfy minimum headways and operating cutoffs. The operator trades vehicle investment costs against deviations from target service frequencies in each period, seeking the least-cost fleet and timetable arrangement.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Yin, Jiateng; Pu, Fan; Yang, Lixing; D’Ariano, Andrea; Wang, Zhouhong. (2023). Integrated optimization of rolling stock allocation and train timetables for urban rail transit networks: A benders decomposition approach. Transportation Research Part B: Methodological, 176, Article 102815. [DOI: 10.1016/j.trb.2023.102815](https://doi.org/10.1016/j.trb.2023.102815)

```bibtex
@article{P0409,
  author = {Yin, Jiateng and Pu, Fan and Yang, Lixing and D'Ariano, Andrea and Wang, Zhouhong},
  title = {{Integrated optimization of rolling stock allocation and train timetables for urban rail transit networks: A benders decomposition approach}},
  journal = {Transportation Research Part B: Methodological},
  year = {2023},
  volume = {176},
  pages = {102815},
  doi = {10.1016/j.trb.2023.102815},
  url = {https://doi.org/10.1016/j.trb.2023.102815}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2023.102815) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2023.102815)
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

The large instances schedule 100 to 102 lines over 17 hours with one-minute steps and two shared depots. The solver differences the cumulative depot inventory equations between successive minutes. Validation rechecks the original cumulative equations. An operated line needs at least one vehicle. An unserved line incurs every target-frequency penalty in both directions. Summing the smaller cost on each line gives an independent objective lower bound.

---

<a name="chinese"></a>

# 轨道车辆配置与分钟级列车开行安排

[English](#english) · [简体中文](#chinese)

**P0409** · 城市轨道交通

**论文原名：** Integrated optimization of rolling stock allocation and train timetables for urban rail transit networks: A benders decomposition approach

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

轨道运营者从两个车场为两条线路配置车辆，并以分钟为单位安排发车、到达、等待、折返和出入场。车场容量及线路分配数量限制可同时在外运行的车辆，计划结束时各车场各线路须恢复初始车辆库存。发车和到达还需满足最小间隔与运营截止要求。运营者在投入车辆费用和各时段实际班次偏离目标班次的代价之间权衡，选择较低总费用的开行方案。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Yin, Jiateng; Pu, Fan; Yang, Lixing; D’Ariano, Andrea; Wang, Zhouhong. (2023). Integrated optimization of rolling stock allocation and train timetables for urban rail transit networks: A benders decomposition approach. Transportation Research Part B: Methodological, 176, Article 102815. [DOI: 10.1016/j.trb.2023.102815](https://doi.org/10.1016/j.trb.2023.102815)

```bibtex
@article{P0409,
  author = {Yin, Jiateng and Pu, Fan and Yang, Lixing and D'Ariano, Andrea and Wang, Zhouhong},
  title = {{Integrated optimization of rolling stock allocation and train timetables for urban rail transit networks: A benders decomposition approach}},
  journal = {Transportation Research Part B: Methodological},
  year = {2023},
  volume = {176},
  pages = {102815},
  doi = {10.1016/j.trb.2023.102815},
  url = {https://doi.org/10.1016/j.trb.2023.102815}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2023.102815) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2023.102815)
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

大实例在同一对车库和车队容量下安排 100 至 102 条线路的 17 小时服务。时间步长为 1 分钟。求解器把车库累计库存等式写成相邻时刻的库存平衡，验证器再回放原始累计等式。在每条线路上，运营至少需要一辆车，停运则须承担两个方向的全部班次偏差。各线路这两项中的较小值之和给出可独立核算的目标下界。
