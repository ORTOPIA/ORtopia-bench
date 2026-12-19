<a name="english"></a>

# Treatment Facility Placement and Periodic Budgets for Opioid Care

[English](#english) · [简体中文](#chinese)

**P0053** · Healthcare

**Source paper:** Equitable Data-Driven Facility Location and Resource Allocation to Fight the Opioid Epidemic

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0053 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0053 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A public health department chooses how many opioid treatment facilities each county has and allocates a statewide treatment budget over successive periods. Every county retains existing facilities and has at least one; budgets face local bounds, statewide limits, and restrictions on reductions between periods. Exceeding the reference facility total incurs an additional cost. Given ranges for per-facility budget assessment and population transitions connect spending to addiction, recovery, and deaths. The department seeks a better overall outcome by balancing mortality and addiction burdens with county priorities, social vulnerability, population considerations, and facility expansion costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Luo, Joyce; Stellato, Bartolomeo. (2024). Frontiers in Operations: Equitable Data-Driven Facility Location and Resource Allocation to Fight the Opioid Epidemic. Manufacturing & Service Operations Management, 26(4), 1229–1244. [DOI: 10.1287/msom.2023.0042](https://doi.org/10.1287/msom.2023.0042)

```bibtex
@article{P0053,
  author = {Luo, Joyce and Stellato, Bartolomeo},
  title = {{Frontiers in Operations: Equitable Data-Driven Facility Location and Resource Allocation to Fight the Opioid Epidemic}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2024},
  volume = {26},
  number = {4},
  pages = {1229--1244},
  doi = {10.1287/msom.2023.0042},
  url = {https://doi.org/10.1287/msom.2023.0042}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2023.0042) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2023.0042) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/msom.2023.0042) · [joyceluo.netlify.app](https://joyceluo.netlify.app/publication/thesis/)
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

# 阿片类药物治疗设施布局与分期预算

[English](#english) · [简体中文](#chinese)

**P0053** · 医疗

**论文原名：** Equitable Data-Driven Facility Location and Resource Allocation to Fight the Opioid Epidemic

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

公共卫生部门决定各县配置多少家阿片类药物治疗设施，并逐期分配全州治疗预算。每县须保留现有设施且至少设一家，预算有上下限、全州总额限制和逐期削减幅度限制，超过设施参考总数会增加代价。计划按给定的单设施预算评估范围及人群变化关系，衡量投入对成瘾、恢复和死亡情况的影响。部门在减少累计死亡与持续成瘾负担的同时，结合县域优先程度、社会脆弱程度、人口及设施扩张代价，寻求综合评价更好的配置。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Luo, Joyce; Stellato, Bartolomeo. (2024). Frontiers in Operations: Equitable Data-Driven Facility Location and Resource Allocation to Fight the Opioid Epidemic. Manufacturing & Service Operations Management, 26(4), 1229–1244. [DOI: 10.1287/msom.2023.0042](https://doi.org/10.1287/msom.2023.0042)

```bibtex
@article{P0053,
  author = {Luo, Joyce and Stellato, Bartolomeo},
  title = {{Frontiers in Operations: Equitable Data-Driven Facility Location and Resource Allocation to Fight the Opioid Epidemic}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2024},
  volume = {26},
  number = {4},
  pages = {1229--1244},
  doi = {10.1287/msom.2023.0042},
  url = {https://doi.org/10.1287/msom.2023.0042}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/msom.2023.0042) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/msom.2023.0042) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/msom.2023.0042) · [joyceluo.netlify.app](https://joyceluo.netlify.app/publication/thesis/)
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
