<a name="english"></a>

# Passenger Route Recommendations during Transit Disruptions

[English](#english) · [简体中文](#chinese)

**P0077** · Urban Rail Transit

Urban Road Transport. Passenger rerouting after rail disruptions includes bus alternatives and allocation of passenger flows to those routes.

**Source paper:** Robust path recommendations during public transit disruptions under demand uncertainty

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0077 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

During an extended public transit disruption, the operator recommends alternative paths and assigns passenger shares for each departure period and origin–destination pair. Actual demand can differ from forecasts, subject to individual demand bounds, period totals, and an overall uncertainty description. Every passenger group must be fully distributed across its available paths. Using fixed reference flows and marginal travel costs, the operator seeks the lowest overall travel-time assessment while accounting for the specified demand uncertainty.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Mo, Baichuan; Koutsopoulos, Haris N.; Shen, Zuo-Jun Max; Zhao, Jinhua. (2023). Robust path recommendations during public transit disruptions under demand uncertainty. Transportation Research Part B: Methodological, 169, 82–107. [DOI: 10.1016/j.trb.2023.02.004](https://doi.org/10.1016/j.trb.2023.02.004)

```bibtex
@article{P0077,
  author = {Mo, Baichuan and Koutsopoulos, Haris N. and Shen, Zuo-Jun Max and Zhao, Jinhua},
  title = {{Robust path recommendations during public transit disruptions under demand uncertainty}},
  journal = {Transportation Research Part B: Methodological},
  year = {2023},
  volume = {169},
  pages = {82--107},
  doi = {10.1016/j.trb.2023.02.004},
  url = {https://doi.org/10.1016/j.trb.2023.02.004}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2023.02.004) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2023.02.004)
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

Each origin–destination pair chooses rail, bus and transfer shares for morning, midday and evening. A single demand uncertainty set couples all routes. The decision count covers OD, period and mode choices. Inputs with `route_share_layout` use `route_share_primal` and a numeric `objective`. The string holds the shares and all robust dual values in original `share_names` order as little-endian float64, compressed with zlib and encoded in Base64. Verification covers every route simplex, demand constraint and the common norm.

---

<a name="chinese"></a>

# 公共交通中断期间的乘客路径分流推荐

[English](#english) · [简体中文](#chinese)

**P0077** · 城市轨道交通

城市道路交通。轨道中断后的乘客改道建议覆盖公交替代路径，需同时分配这些路径的客流。

**论文原名：** Robust path recommendations during public transit disruptions under demand uncertainty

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

公共交通运营者需要在长期运行中断期间，为不同时段、不同起终点的乘客推荐替代路径，并决定各条路径承担的乘客比例。实际需求可能偏离预测，既有单项需求范围，也有各时段总量和整体波动限制。方案必须完整分配乘客，并结合固定参考客流和边际出行费用评价分流效果，尽量降低考虑需求不确定性后的整体出行时间评价。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Mo, Baichuan; Koutsopoulos, Haris N.; Shen, Zuo-Jun Max; Zhao, Jinhua. (2023). Robust path recommendations during public transit disruptions under demand uncertainty. Transportation Research Part B: Methodological, 169, 82–107. [DOI: 10.1016/j.trb.2023.02.004](https://doi.org/10.1016/j.trb.2023.02.004)

```bibtex
@article{P0077,
  author = {Mo, Baichuan and Koutsopoulos, Haris N. and Shen, Zuo-Jun Max and Zhao, Jinhua},
  title = {{Robust path recommendations during public transit disruptions under demand uncertainty}},
  journal = {Transportation Research Part B: Methodological},
  year = {2023},
  volume = {169},
  pages = {82--107},
  doi = {10.1016/j.trb.2023.02.004},
  url = {https://doi.org/10.1016/j.trb.2023.02.004}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2023.02.004) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2023.02.004)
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

每个起讫点对在早、午、晚三个时段分别选择铁路、公交和换乘的分流比例，所有线路共同面对一个需求不确定集。直接决策按起讫点对、时段和线路选择计数。带有 `route_share_layout` 的输入使用 `route_share_primal` 和数值 `objective`。字符串依 `share_names` 的原始顺序，以小端 float64 保存线路比例和所有鲁棒对偶量，经 zlib 压缩和 Base64 编码。验证包含各时段分流总和、需求约束及公共范数。
