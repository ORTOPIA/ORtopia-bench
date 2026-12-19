<a name="english"></a>

# Battery Selection and Stop Charging for an Entire Bus Fleet

[English](#english) · [简体中文](#chinese)

**P0052** · Public Transit and Shared Mobility

Energy and Infrastructure. Plan bus charging infrastructure by choosing charger equipment, quantities, or locations.

**Source paper:** Optimization framework for integrated battery electric bus planning and charging scheduling

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0052 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0052 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A bus operator selects battery sizes for all vehicles on existing routes, chooses charger types and quantities at terminals, and schedules charging during known stops. Trip sequences and charging windows are fixed. Planning uses an upper consumption estimate for each trip, with charging reduced when actual consumption is lower. Batteries must stay within permitted charge levels, while charging respects available stopping time, charger counts, and station power capacity. The objective is to minimize annual battery and charging infrastructure costs, maintenance, daytime electricity purchases, and peak and off-peak demand charges.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Gairola, Pranav; Nezamuddin, N. (2023). Optimization framework for integrated battery electric bus planning and charging scheduling. Transportation Research Part D: Transport and Environment, 118, Article 103697. [DOI: 10.1016/j.trd.2023.103697](https://doi.org/10.1016/j.trd.2023.103697)

```bibtex
@article{P0052,
  author = {Gairola, Pranav and Nezamuddin, N.},
  title = {{Optimization framework for integrated battery electric bus planning and charging scheduling}},
  journal = {Transportation Research Part D: Transport and Environment},
  year = {2023},
  volume = {118},
  pages = {103697},
  doi = {10.1016/j.trd.2023.103697},
  url = {https://doi.org/10.1016/j.trd.2023.103697}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trd.2023.103697) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trd.2023.103697)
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

# 全公交车队的电池配置与停站充电

[English](#english) · [简体中文](#chinese)

**P0052** · 公交与共享出行运营

能源与基础设施。配置公交充电设施，选择充电设备、数量或布局。

**论文原名：** Optimization framework for integrated battery electric bus planning and charging scheduling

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

公交运营者为已有线路的全部电动公交车选择电池规格，并决定各终点站安装哪种充电器、安装多少台，以及车辆停站时何时充电、充多少电。行程顺序和可用停站时间已知，计划按每段偏高的耗电水平预留电量，实际耗电较低时可相应少充。车辆全程须保持允许的电量，充电不能超过停站窗口、站点设备数量和功率能力。目标是综合降低电池与充电设施的年度投入维护费用、日间充电电费和峰谷需量费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Gairola, Pranav; Nezamuddin, N. (2023). Optimization framework for integrated battery electric bus planning and charging scheduling. Transportation Research Part D: Transport and Environment, 118, Article 103697. [DOI: 10.1016/j.trd.2023.103697](https://doi.org/10.1016/j.trd.2023.103697)

```bibtex
@article{P0052,
  author = {Gairola, Pranav and Nezamuddin, N.},
  title = {{Optimization framework for integrated battery electric bus planning and charging scheduling}},
  journal = {Transportation Research Part D: Transport and Environment},
  year = {2023},
  volume = {118},
  pages = {103697},
  doi = {10.1016/j.trd.2023.103697},
  url = {https://doi.org/10.1016/j.trd.2023.103697}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trd.2023.103697) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trd.2023.103697)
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
