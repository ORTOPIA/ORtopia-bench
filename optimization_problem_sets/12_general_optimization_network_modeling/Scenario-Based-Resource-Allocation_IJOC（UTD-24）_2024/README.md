<a name="english"></a>

# Allocation using supplied scenario assessments

[English](#english) · [简体中文](#chinese)

**P0060** · General Optimization and Network Modeling

**Source paper:** A Column Generation Scheme for Distributionally Robust Multi-Item Newsvendor Problems

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0060 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A planner allocates resources among several categories so that their combined resource use exactly meets a specified total. Different allocations offer different returns and receive different evaluations under a set of scenarios. Each scenario has supplied assessment records, and a shared risk allowance can also be adjusted. The planner considers all of these records when balancing allocation returns, the cost of the risk allowance, and the combined scenario evaluations, seeking an allocation with a lower overall assessed cost.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Wang, Shanshan; Delage, Erick. (2024). A Column Generation Scheme for Distributionally Robust Multi-Item Newsvendor Problems. INFORMS Journal on Computing, 36(3), 849–867. [DOI: 10.1287/ijoc.2022.0010](https://doi.org/10.1287/ijoc.2022.0010)

```bibtex
@article{P0060,
  author = {Wang, Shanshan and Delage, Erick},
  title = {{A Column Generation Scheme for Distributionally Robust Multi-Item Newsvendor Problems}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {3},
  pages = {849--867},
  doi = {10.1287/ijoc.2022.0010},
  url = {https://doi.org/10.1287/ijoc.2022.0010}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2022.0010) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2022.0010)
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

# 依据给定情景评估进行资源配置

[English](#english) · [简体中文](#chinese)

**P0060** · 通用优化与网络建模

**论文原名：** A Column Generation Scheme for Distributionally Robust Multi-Item Newsvendor Problems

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

规划者需要在若干类别之间配置资源，使各类投入合起来恰好达到规定的资源总量。不同配置具有不同收益，并会在多种情景下得到不同评价；各情景的评估记录事先给定，所有情景还共用一项可调整的风险额度。规划者需要综合考虑配置收益、风险额度的费用和全部情景的评价结果，选择整体评价成本较低的资源安排。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Wang, Shanshan; Delage, Erick. (2024). A Column Generation Scheme for Distributionally Robust Multi-Item Newsvendor Problems. INFORMS Journal on Computing, 36(3), 849–867. [DOI: 10.1287/ijoc.2022.0010](https://doi.org/10.1287/ijoc.2022.0010)

```bibtex
@article{P0060,
  author = {Wang, Shanshan and Delage, Erick},
  title = {{A Column Generation Scheme for Distributionally Robust Multi-Item Newsvendor Problems}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {3},
  pages = {849--867},
  doi = {10.1287/ijoc.2022.0010},
  url = {https://doi.org/10.1287/ijoc.2022.0010}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2022.0010) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2022.0010)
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
