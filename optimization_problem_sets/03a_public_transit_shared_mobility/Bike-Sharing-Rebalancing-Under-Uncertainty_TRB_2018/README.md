<a name="english"></a>

# Shared-bicycle rebalancing with uncertain demand

[English](#english) · [简体中文](#chinese)

**P0068** · Public Transit and Shared Mobility

**Source paper:** The Bike sharing Rebalancing Problem with Stochastic Demands

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0068 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A bike-sharing operator redistributes bicycles among stations using a depot and rebalancing vehicles. Because demand is uncertain, it first selects common routes and then adjusts carried loads and station transfers for different demand scenarios. Vehicle capacity limits the loads, while existing bicycles, empty docks, and permitted tolerances restrict departures from each station's target transfer. The operator seeks to reduce travel costs together with the expected penalty for missing the target rebalancing quantities.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Dell’Amico, Mauro; Iori, Manuel; Novellani, Stefano; Subramanian, Anand. (2018). The Bike sharing Rebalancing Problem with Stochastic Demands. Transportation Research Part B: Methodological, 118, 362–380. [DOI: 10.1016/j.trb.2018.10.015](https://doi.org/10.1016/j.trb.2018.10.015)

```bibtex
@article{P0068,
  author = {Dell'Amico, Mauro and Iori, Manuel and Novellani, Stefano and Subramanian, Anand},
  title = {{The Bike sharing Rebalancing Problem with Stochastic Demands}},
  journal = {Transportation Research Part B: Methodological},
  year = {2018},
  volume = {118},
  pages = {362--380},
  doi = {10.1016/j.trb.2018.10.015},
  url = {https://doi.org/10.1016/j.trb.2018.10.015}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2018.10.015) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2018.10.015)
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

# 需求不确定时的共享单车再平衡

[English](#english) · [简体中文](#chinese)

**P0068** · 公交与共享出行运营

**论文原名：** The Bike sharing Rebalancing Problem with Stochastic Demands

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

共享单车运营商需要通过车场和调度车辆，在各站点之间重新分配单车。实际调配需求尚未明确，因此先确定一套共同的行驶路线，再针对不同需求情景安排沿途装载与各站净调出数量。方案需要满足车辆载量限制，各站目标调配量的偏差也受到现有单车、空闲停车桩和允许容差的限制。运营商希望降低调度行驶费用及偏离站点目标调配量的代价。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Dell’Amico, Mauro; Iori, Manuel; Novellani, Stefano; Subramanian, Anand. (2018). The Bike sharing Rebalancing Problem with Stochastic Demands. Transportation Research Part B: Methodological, 118, 362–380. [DOI: 10.1016/j.trb.2018.10.015](https://doi.org/10.1016/j.trb.2018.10.015)

```bibtex
@article{P0068,
  author = {Dell'Amico, Mauro and Iori, Manuel and Novellani, Stefano and Subramanian, Anand},
  title = {{The Bike sharing Rebalancing Problem with Stochastic Demands}},
  journal = {Transportation Research Part B: Methodological},
  year = {2018},
  volume = {118},
  pages = {362--380},
  doi = {10.1016/j.trb.2018.10.015},
  url = {https://doi.org/10.1016/j.trb.2018.10.015}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2018.10.015) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2018.10.015)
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
