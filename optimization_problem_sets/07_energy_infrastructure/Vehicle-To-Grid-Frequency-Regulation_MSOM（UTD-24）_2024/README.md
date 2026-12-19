<a name="english"></a>

# Vehicle Batteries Providing Reliable Frequency Regulation

[English](#english) · [简体中文](#chinese)

**P0035** · Energy and Infrastructure

Finance and Business. Choose regulation-market bid capacity jointly with baseline charging power.

**Source paper:** Reliable Frequency Regulation Through Vehicle-to-Grid: Encoding Legislation with Robust Constraints

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0035 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0035 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0035 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A vehicle-battery operator schedules baseline charging and offers frequency-regulation capacity during a fixed operating window. Driving consumes energy, regulation calls are uncertain, and charging efficiency and power limits affect available storage. The plan must keep battery levels within their limits under the specified uncertainty windows while also considering a desired end-of-window charge level. Using time-dependent prices and the supplied billing rules, the operator seeks to minimize operating charges and the cost of departing from that terminal target while providing reliable regulation service.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Lauinger, Dirk; Vuille, François; Kuhn, Daniel. (2024). Reliable Frequency Regulation Through Vehicle-to-Grid: Encoding Legislation with Robust Constraints. Manufacturing & Service Operations Management, 26(2), 722–738. [DOI: 10.1287/msom.2022.0154](https://doi.org/10.1287/msom.2022.0154)

```bibtex
@article{P0035,
  author = {Lauinger, Dirk and Vuille, Fran{\c{c}}ois and Kuhn, Daniel},
  title = {{Reliable Frequency Regulation Through Vehicle-to-Grid: Encoding Legislation with Robust Constraints}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2024},
  volume = {26},
  number = {2},
  pages = {722--738},
  doi = {10.1287/msom.2022.0154},
  url = {https://doi.org/10.1287/msom.2022.0154}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2022.0154) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2022.0154)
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

The three large instances follow one vehicle through 500,001, 500,002 and 500,003 consecutive five-minute bidding intervals, approximately 4.75 years each. This synthetic long-horizon stress case retains the source battery, efficiencies, driving demand and power ranges. Each interval has a baseline charging decision, a reserve offer and separately sampled tariffs. The same battery carries energy across all dates. Use `--bid-calendar --periods` to select the calendar and its number of bids.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 车辆电池提供可靠调频服务的充放电安排

[English](#english) · [简体中文](#chinese)

**P0035** · 能源与基础设施

金融与商业。决定调频市场申报的容量，并与基线充电功率联合优化。

**论文原名：** Reliable Frequency Regulation Through Vehicle-to-Grid: Encoding Legislation with Robust Constraints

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

车辆电池运营方要在给定运营窗口内安排基础充电计划，并决定向电网提供多大的调频能力。车辆行驶持续消耗电量，实际调频调用存在不确定性，充放电效率和功率上限也会影响可用储能。安排需要在规定的不确定性窗口内保持电量安全，并兼顾结束时的目标电量。运营方依据分时价格和既定计费规则，在可靠提供调频服务的同时降低运营费用及偏离期末目标的代价。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Lauinger, Dirk; Vuille, François; Kuhn, Daniel. (2024). Reliable Frequency Regulation Through Vehicle-to-Grid: Encoding Legislation with Robust Constraints. Manufacturing & Service Operations Management, 26(2), 722–738. [DOI: 10.1287/msom.2022.0154](https://doi.org/10.1287/msom.2022.0154)

```bibtex
@article{P0035,
  author = {Lauinger, Dirk and Vuille, Fran{\c{c}}ois and Kuhn, Daniel},
  title = {{Reliable Frequency Regulation Through Vehicle-to-Grid: Encoding Legislation with Robust Constraints}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2024},
  volume = {26},
  number = {2},
  pages = {722--738},
  doi = {10.1287/msom.2022.0154},
  url = {https://doi.org/10.1287/msom.2022.0154}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/msom.2022.0154) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/msom.2022.0154)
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

三个大实例均为单辆车的连续五分钟调频报价，分别有 500,001、500,002 和 500,003 个区间，覆盖约 4.75 年。这个合成长周期压力场景沿用原模型的电池、效率、行驶耗电和分时功率范围。每个区间分别确定基准充电功率和备用报价，时价分别采样，同一电池的电量跨越全部日期。生成器使用 `--bid-calendar --periods` 指定报价日历及区间数。


<!-- benchmark:standard-submission:start -->
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
