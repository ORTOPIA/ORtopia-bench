<a name="english"></a>

# Advance Flight Cancellation and Aircraft Recovery After Disruption

[English](#english) · [简体中文](#chinese)

**P0080** · Aviation, Railways and Maritime Ports

**Source paper:** Aircraft recovery with precancellation

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0080 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An airline decides which flights to cancel before a disruption is revealed, then selects aircraft routes, delays, and further cancellations for the realized scenario. Recovery routes must respect aircraft availability, airport connections, turnaround times, slot capacities, and end-of-horizon base requirements. Advance cancellation is cheaper than cancellation during recovery, but cannot use information revealed later. The airline balances those advance decisions against expected reassignment, delay, later cancellation, and aircraft-shortage costs across the disruption scenarios.
<!-- benchmark:scenario-summary:end -->


One aircraft uses a common advance-cancellation plan across two connected flight banks. The cases contain 170,001, 170,002 and 170,003 scenarios. After identical operating conditions are merged by available windows, feasible routes and their costs, six nonempty dispatches remain possible in each distinct situation. This gives at least 1,016,640, 1,016,532 and 1,016,772 actual route choices, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Su, Yi; Xie, Kexin; Huang, Lei; Zhang, Xiaoning; Chen, Chutian; Liang, Zhe. (2025). Aircraft recovery with precancellation. Transportation Research Part B: Methodological, 199, Article 103279. [DOI: 10.1016/j.trb.2025.103279](https://doi.org/10.1016/j.trb.2025.103279)

```bibtex
@article{P0080,
  author = {Su, Yi and Xie, Kexin and Huang, Lei and Zhang, Xiaoning and Chen, Chutian and Liang, Zhe},
  title = {{Aircraft recovery with precancellation}},
  journal = {Transportation Research Part B: Methodological},
  year = {2025},
  volume = {199},
  pages = {103279},
  doi = {10.1016/j.trb.2025.103279},
  url = {https://doi.org/10.1016/j.trb.2025.103279}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2025.103279) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2025.103279)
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

# 提前取消与扰动发生后的飞机恢复安排

[English](#english) · [简体中文](#chinese)

**P0080** · 民航、铁路与海运港口

**论文原名：** Aircraft recovery with precancellation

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

航空公司需要在扰动发生前决定哪些航班提前取消，随后根据实际扰动选择飞机航线、航班延误和临时取消安排。恢复航线必须满足飞机可用时间、机场衔接、周转时间和时隙容量，并兼顾期末各基地的飞机需求。提前取消费用低于临时取消费用，但必须在未知情景前确定。目标是权衡提前取消与后续换机、延误、临时取消和基地缺机的预期总成本。
<!-- benchmark:scenario-summary:end -->


一架飞机在两轮航班中共享同一套提前取消决策。三个大实例分别生成 170,001、170,002、170,003 个运行情景。按可用时隙、航线及相应成本合并重复情形后，每种情形均有六条可执行的非空航线。三例分别至少有 1,016,640、1,016,532、1,016,772 个实际航线选择。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Su, Yi; Xie, Kexin; Huang, Lei; Zhang, Xiaoning; Chen, Chutian; Liang, Zhe. (2025). Aircraft recovery with precancellation. Transportation Research Part B: Methodological, 199, Article 103279. [DOI: 10.1016/j.trb.2025.103279](https://doi.org/10.1016/j.trb.2025.103279)

```bibtex
@article{P0080,
  author = {Su, Yi and Xie, Kexin and Huang, Lei and Zhang, Xiaoning and Chen, Chutian and Liang, Zhe},
  title = {{Aircraft recovery with precancellation}},
  journal = {Transportation Research Part B: Methodological},
  year = {2025},
  volume = {199},
  pages = {103279},
  doi = {10.1016/j.trb.2025.103279},
  url = {https://doi.org/10.1016/j.trb.2025.103279}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2025.103279) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2025.103279)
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
