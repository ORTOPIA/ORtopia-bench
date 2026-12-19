<a name="english"></a>

# Electric-Vehicle Deliveries with Time-Dependent Charging and Discharging

[English](#english) · [简体中文](#chinese)

**P0363** · Warehousing, Logistics and Supply Chains

Energy and Infrastructure. Schedule vehicle charging and energy export under time-of-use electricity prices.

**Source paper:** Electric vehicle routing with charging/discharging under time-variant electricity prices

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0363 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0363 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery operator combines electric-vehicle routing with daytime charging and discharging under time-varying purchase and sale prices. Vehicles leave fully charged and loaded, serve customers within time windows, and respect payload, battery, and travel-to-charging timing limits. Energy must be conserved along each route and remain within battery bounds throughout every charging period. The objective minimizes daytime electricity purchases less sales revenue, plus the overnight energy needed to restore full batteries after vehicles return and finish their daytime activities.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Lin, Bo; Ghaddar, Bissan; Nathwani, Jatin. (2021). Electric vehicle routing with charging/discharging under time-variant electricity prices. Transportation Research Part C: Emerging Technologies, 130, Article 103285. [DOI: 10.1016/j.trc.2021.103285](https://doi.org/10.1016/j.trc.2021.103285)

```bibtex
@article{P0363,
  author = {Lin, Bo and Ghaddar, Bissan and Nathwani, Jatin},
  title = {{Electric vehicle routing with charging/discharging under time-variant electricity prices}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2021},
  volume = {130},
  pages = {103285},
  doi = {10.1016/j.trc.2021.103285},
  url = {https://doi.org/10.1016/j.trc.2021.103285}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2021.103285) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2021.103285)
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


The large tier retains customer time windows, payload, vehicle charge and period-specific charging and discharging on one delivery corridor. The size option controls customer count, --periods sets energy-trading resolution, and --charging-stations sets the number of public chargers. Adjacent SOC recurrences implement the original prefix bounds. Every original decision, charging interval and selected travel arc is replayed independently. The default_zero_named_v1 decision map lists its nonzero original coordinates in nonzero_values.

---

<a name="chinese"></a>

# 分时电价下的电动车配送与充放电安排

[English](#english) · [简体中文](#chinese)

**P0363** · 仓储、物流、供应链

能源与基础设施。按分时电价安排车辆充电及向外放电。

**论文原名：** Electric vehicle routing with charging/discharging under time-variant electricity prices

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 3 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 3 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 3 页](assets/mathematical_model_zh/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

配送运营者联合安排电动车客户访问路线与白天充放电活动，利用分时买卖电价控制净电费。车辆从满电满载状态出发，需要在客户时间窗内完成配送，同时满足载重、电池容量以及站点充放电与行驶之间的时间衔接。路线和每个充放电时段都须保持真实的电量守恒，避免超充或负电量。费用包括白天购电，扣除卖电收益，再加车辆回仓并结束白天活动后的夜间补满费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Lin, Bo; Ghaddar, Bissan; Nathwani, Jatin. (2021). Electric vehicle routing with charging/discharging under time-variant electricity prices. Transportation Research Part C: Emerging Technologies, 130, Article 103285. [DOI: 10.1016/j.trc.2021.103285](https://doi.org/10.1016/j.trc.2021.103285)

```bibtex
@article{P0363,
  author = {Lin, Bo and Ghaddar, Bissan and Nathwani, Jatin},
  title = {{Electric vehicle routing with charging/discharging under time-variant electricity prices}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2021},
  volume = {130},
  pages = {103285},
  doi = {10.1016/j.trc.2021.103285},
  url = {https://doi.org/10.1016/j.trc.2021.103285}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2021.103285) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2021.103285)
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


大实例为同一条电动配送线路保留客户时间窗、车辆载荷、电量和逐时充放电决策。--size 指定客户数，--periods 指定交易时段数，--charging-stations 指定公共充电点数。每一时段的电量用等价的相邻状态递推构造，原始坐标、逐时能量及所有选中行驶弧均接受独立回放。default_zero_named_v1 的 nonzero_values 列出非零原变量，其余注册坐标取零。
