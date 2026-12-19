<a name="english"></a>

# Assigning Air Cargo to Given Paths and Recording Unmet Demand

[English](#english) · [简体中文](#chinese)

**P0411** · Warehousing, Logistics and Supply Chains

**Source paper:** Integrated aircraft tail assignment and cargo routing problem with through cargo consideration

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0411 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An air-cargo manager allocates order quantities to a shared set of predetermined paths over existing flight legs. Orders may be split across several paths, and some demand may remain unfulfilled. Shipments on different paths compete for the capacities of the flight legs they use. Unit revenues, path transport costs, and penalties for unfulfilled demand are given. The manager chooses which quantities to carry and where to route them in order to maximize net revenue after transport costs and unmet-demand penalties.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Xiao, Fan; Guo, Siqi; Huang, Lin; Huang, Lei; Liang, Zhe. (2022). Integrated aircraft tail assignment and cargo routing problem with through cargo consideration. Transportation Research Part B: Methodological, 162, 328–351. [DOI: 10.1016/j.trb.2022.06.005](https://doi.org/10.1016/j.trb.2022.06.005)

```bibtex
@article{P0411,
  author = {Xiao, Fan and Guo, Siqi and Huang, Lin and Huang, Lei and Liang, Zhe},
  title = {{Integrated aircraft tail assignment and cargo routing problem with through cargo consideration}},
  journal = {Transportation Research Part B: Methodological},
  year = {2022},
  volume = {162},
  pages = {328--351},
  doi = {10.1016/j.trb.2022.06.005},
  url = {https://doi.org/10.1016/j.trb.2022.06.005}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2022.06.005) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2022.06.005)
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

# 将航空货物分配到给定路径并记录未满足量

[English](#english) · [简体中文](#chinese)

**P0411** · 仓储、物流、供应链

**论文原名：** Integrated aircraft tail assignment and cargo routing problem with through cargo consideration

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0411 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

航空货运管理者在已经确定的航段和公共候选路径上分配订单货物。每个订单可以拆分到多条路径，也可将部分需求留作未满足数量；各路径上的运输量共同占用所经过航段的货运容量。收入、路径运输费用及未满足惩罚均已给定。管理者需要在有限运力下选择各订单的承运数量和运输路径，使运输收入扣除承运费用与未满足需求惩罚后的净收益尽可能高。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Xiao, Fan; Guo, Siqi; Huang, Lin; Huang, Lei; Liang, Zhe. (2022). Integrated aircraft tail assignment and cargo routing problem with through cargo consideration. Transportation Research Part B: Methodological, 162, 328–351. [DOI: 10.1016/j.trb.2022.06.005](https://doi.org/10.1016/j.trb.2022.06.005)

```bibtex
@article{P0411,
  author = {Xiao, Fan and Guo, Siqi and Huang, Lin and Huang, Lei and Liang, Zhe},
  title = {{Integrated aircraft tail assignment and cargo routing problem with through cargo consideration}},
  journal = {Transportation Research Part B: Methodological},
  year = {2022},
  volume = {162},
  pages = {328--351},
  doi = {10.1016/j.trb.2022.06.005},
  url = {https://doi.org/10.1016/j.trb.2022.06.005}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2022.06.005) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2022.06.005)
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
