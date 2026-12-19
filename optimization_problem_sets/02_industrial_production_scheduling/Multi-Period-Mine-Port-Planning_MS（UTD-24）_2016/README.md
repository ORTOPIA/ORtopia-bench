<a name="english"></a>

# Mine-plan selection and ore delivery to ports over multiple periods

[English](#english) · [简体中文](#chinese)

**P0215** · Industrial Production and Scheduling

Warehousing, Logistics and Supply Chains. Allocate ore from different mines and size classes to port products in each period.

**Source paper:** A Decomposition-Based Algorithm for Scheduling of Open-Pit Networks Over Multiple Time Periods

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0215 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A mining company selects one existing production plan for each mine and routes ore of different sizes by rail to port products. Candidate outputs, compositions, and values are already supplied; internal extraction activities are not redesigned. Shipments must follow the specified production-to-transport timing rules, applicable output accounting, and port-period capacities. Product mixtures are evaluated for deviations above or below quality ranges. The objective trades off selected-plan value against quality-deviation costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Blom, Michelle L.; Pearce, Adrian R.; Stuckey, Peter J. (2016). A Decomposition-Based Algorithm for the Scheduling of Open-Pit Networks Over Multiple Time Periods. Management Science, 62(10), 3059–3084. [DOI: 10.1287/mnsc.2015.2284](https://doi.org/10.1287/mnsc.2015.2284)

```bibtex
@article{P0215,
  author = {Blom, Michelle L. and Pearce, Adrian R. and Stuckey, Peter J.},
  title = {{A Decomposition-Based Algorithm for the Scheduling of Open-Pit Networks Over Multiple Time Periods}},
  journal = {Management Science},
  year = {2016},
  volume = {62},
  number = {10},
  pages = {3059--3084},
  doi = {10.1287/mnsc.2015.2284},
  url = {https://doi.org/10.1287/mnsc.2015.2284}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/mnsc.2015.2284) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/mnsc.2015.2284) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/mnsc.2015.2284) · [researchmgt.monash.edu](https://researchmgt.monash.edu/ws/portalfiles/portal/274842646/271022932_oa.pdf)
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

# 多期矿山计划选择与港口矿石配送

[English](#english) · [简体中文](#chinese)

**P0215** · 工业生产、作业调度

仓储、物流、供应链。按期将不同矿源、粒度的矿石调拨到港口产品。

**论文原名：** A Decomposition-Based Algorithm for Scheduling of Open-Pit Networks Over Multiple Time Periods

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 1 页](assets/mathematical_model_zh/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

矿业企业为每座矿山从已有候选生产计划中选定一套，并安排不同粒度矿石经铁路送往各港口产品。各计划的产量、成分和价值已知，本次不重新调整内部开采活动。运输安排需要符合生产与运输时间范围、相应产量核对及港口分期容量要求，并评估混配产品属性超标或不足的程度。目标是在计划价值与混配产品的质量偏差代价之间权衡，取得较好的综合经营效果。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Blom, Michelle L.; Pearce, Adrian R.; Stuckey, Peter J. (2016). A Decomposition-Based Algorithm for the Scheduling of Open-Pit Networks Over Multiple Time Periods. Management Science, 62(10), 3059–3084. [DOI: 10.1287/mnsc.2015.2284](https://doi.org/10.1287/mnsc.2015.2284)

```bibtex
@article{P0215,
  author = {Blom, Michelle L. and Pearce, Adrian R. and Stuckey, Peter J.},
  title = {{A Decomposition-Based Algorithm for the Scheduling of Open-Pit Networks Over Multiple Time Periods}},
  journal = {Management Science},
  year = {2016},
  volume = {62},
  number = {10},
  pages = {3059--3084},
  doi = {10.1287/mnsc.2015.2284},
  url = {https://doi.org/10.1287/mnsc.2015.2284}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/mnsc.2015.2284) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/mnsc.2015.2284) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/mnsc.2015.2284) · [researchmgt.monash.edu](https://researchmgt.monash.edu/ws/portalfiles/portal/274842646/271022932_oa.pdf)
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
