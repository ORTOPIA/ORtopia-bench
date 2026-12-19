<a name="english"></a>

# Regular and On-Call Anesthesiologist Staffing Across Hospitals

[English](#english) · [简体中文](#chinese)

**P0025** · Healthcare

**Source paper:** Multilocation, Dynamic Staff Planning for a Healthcare System: Methodology and Application

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0025 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0025 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A healthcare system staffs one surgery day across several hospitals. It first assigns regular anesthesiologists and selects an on-call roster, then decides whom to call and where to send them once hospital demand becomes known. Availability, regular-site eligibility, and rotation priorities limit staffing choices, while final billed hours remain uncertain even after demand is revealed. The system balances call-out charges, unused-roster payments, overtime from insufficient staffing, and idle time from excess staffing. Its goal is to limit total cost under adverse demand and workload conditions.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Rath, Sandeep; Rajaram, Kumar; Hudson, Mark E.; Mahajan, Aman. (2026). Multilocation, Dynamic Staff Planning for a Healthcare System: Methodology and Application. Operations Research, 74(1), 199–223. [DOI: 10.1287/opre.2023.0438](https://doi.org/10.1287/opre.2023.0438)

```bibtex
@article{P0025,
  author = {Rath, Sandeep and Rajaram, Kumar and Hudson, Mark E. and Mahajan, Aman},
  title = {{Multilocation, Dynamic Staff Planning for a Healthcare System: Methodology and Application}},
  journal = {Operations Research},
  year = {2026},
  volume = {74},
  number = {1},
  pages = {199--223},
  doi = {10.1287/opre.2023.0438},
  url = {https://doi.org/10.1287/opre.2023.0438}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2023.0438) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2023.0438)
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

# 多院区手术日麻醉医师常规与候召安排

[English](#english) · [简体中文](#chinese)

**P0025** · 医疗

**论文原名：** Multilocation, Dynamic Staff Planning for a Healthcare System: Methodology and Application

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0025 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0025 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

医疗系统要为多个医院的同一手术日安排麻醉医师，先确定常规工作地点和候召名单，再在临近手术、各院需求明确后决定调用谁以及派往哪里。人员安排受到当日可用性、常规地点资格和轮值先后顺序限制，最终实际需要结算的工时仍有不确定性。系统希望兼顾调用费用、未调用候召人员费用，以及人员不足导致的加班和人员过多造成的闲置，压低不利需求与工时情况下的总成本。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Rath, Sandeep; Rajaram, Kumar; Hudson, Mark E.; Mahajan, Aman. (2026). Multilocation, Dynamic Staff Planning for a Healthcare System: Methodology and Application. Operations Research, 74(1), 199–223. [DOI: 10.1287/opre.2023.0438](https://doi.org/10.1287/opre.2023.0438)

```bibtex
@article{P0025,
  author = {Rath, Sandeep and Rajaram, Kumar and Hudson, Mark E. and Mahajan, Aman},
  title = {{Multilocation, Dynamic Staff Planning for a Healthcare System: Methodology and Application}},
  journal = {Operations Research},
  year = {2026},
  volume = {74},
  number = {1},
  pages = {199--223},
  doi = {10.1287/opre.2023.0438},
  url = {https://doi.org/10.1287/opre.2023.0438}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2023.0438) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2023.0438)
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
