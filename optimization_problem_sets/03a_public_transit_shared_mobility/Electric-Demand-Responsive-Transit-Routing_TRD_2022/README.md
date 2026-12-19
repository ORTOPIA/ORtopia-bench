<a name="english"></a>

# Multi-trip electric demand-responsive transit with opportunity charging

[English](#english) · [简体中文](#chinese)

**P0152** · Public Transit and Shared Mobility

Energy and Infrastructure. Coordinate vehicle or flight service plans with replenishment plans, choosing charging times, durations, or energy quantities.

**Source paper:** Electric demand-responsive transit routing with opportunity charging strategy

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0152 mathematical model, page 1 of 4](assets/mathematical_model_en/page-01.svg)

![P0152 mathematical model, page 2 of 4](assets/mathematical_model_en/page-02.svg)

![P0152 mathematical model, page 3 of 4](assets/mathematical_model_en/page-03.svg)

![P0152 mathematical model, page 4 of 4](assets/mathematical_model_en/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A demand-responsive electric transit operator plans multiple pickup trips, grouping passengers whose destinations match the trip’s terminal depot. Decisions cover vehicle deployment, routes, pickup times, between-trip waiting, and opportunity charging. Every request must be served within seating, battery, charging-availability, and trip-connection requirements, with energy use affected by passenger weight. The operator balances vehicle and trip activation costs, deviations from requested pickup times, driving costs, and charging costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Li, Xin; Huang, Jingou; Guan, Yu; Li, Yanhao; Yuan, Yun. (2022). Electric demand-responsive transit routing with opportunity charging strategy. Transportation Research Part D: Transport and Environment, 110, Article 103427. [DOI: 10.1016/j.trd.2022.103427](https://doi.org/10.1016/j.trd.2022.103427)

```bibtex
@article{P0152,
  author = {Li, Xin and Huang, Jingou and Guan, Yu and Li, Yanhao and Yuan, Yun},
  title = {{Electric demand-responsive transit routing with opportunity charging strategy}},
  journal = {Transportation Research Part D: Transport and Environment},
  year = {2022},
  volume = {110},
  pages = {103427},
  doi = {10.1016/j.trd.2022.103427},
  url = {https://doi.org/10.1016/j.trd.2022.103427}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trd.2022.103427) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trd.2022.103427)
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

# 电动需求响应公交的多趟接送与机会充电

[English](#english) · [简体中文](#chinese)

**P0152** · 公交与共享出行运营

能源与基础设施。联合选择车辆或飞行服务计划与补能计划，决定充电时机、时长或电量。

**论文原名：** Electric demand-responsive transit routing with opportunity charging strategy

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 4 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 4 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 4 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 4 页](assets/mathematical_model_zh/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

电动需求响应公交运营方需要安排车辆多趟接客，并把同趟乘客送往指定的目的车场。方案同时决定启用车辆、各趟路线、接车时间、趟间等待和机会充电。每个请求必须完成，车辆座位、电池电量、充电可用性以及相邻趟次的时间衔接都有限制，能耗还随载客重量变化。目标是平衡用车与趟次费用、接车时间偏差、行驶和充电成本。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Li, Xin; Huang, Jingou; Guan, Yu; Li, Yanhao; Yuan, Yun. (2022). Electric demand-responsive transit routing with opportunity charging strategy. Transportation Research Part D: Transport and Environment, 110, Article 103427. [DOI: 10.1016/j.trd.2022.103427](https://doi.org/10.1016/j.trd.2022.103427)

```bibtex
@article{P0152,
  author = {Li, Xin and Huang, Jingou and Guan, Yu and Li, Yanhao and Yuan, Yun},
  title = {{Electric demand-responsive transit routing with opportunity charging strategy}},
  journal = {Transportation Research Part D: Transport and Environment},
  year = {2022},
  volume = {110},
  pages = {103427},
  doi = {10.1016/j.trd.2022.103427},
  url = {https://doi.org/10.1016/j.trd.2022.103427}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trd.2022.103427) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trd.2022.103427)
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
