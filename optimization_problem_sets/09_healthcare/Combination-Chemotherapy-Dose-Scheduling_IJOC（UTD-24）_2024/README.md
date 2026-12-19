<a name="english"></a>

# Discrete Combination Chemotherapy Dosing with Toxicity and Surgery Targets

[English](#english) · [简体中文](#chinese)

**P0437** · Healthcare

**Source paper:** Combination Chemotherapy Optimization with Discrete Dosing

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0437 mathematical model, page 1 of 3](assets/mathematical_model/page-01.svg)

![P0437 mathematical model, page 2 of 3](assets/mathematical_model/page-02.svg)

![P0437 mathematical model, page 3 of 3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

The three large cases use one patient’s three-day administration grid and contain 19,231, 19,232 and 19,233 response categories. Gurobi builds 1,000,456, 1,000,508 and 1,000,560 variables with 1,077,632, 1,077,688 and 1,077,744 constraints, respectively. All categories and scenarios share a treatment schedule. Each of two oral medications has nine permitted meal times. The third has 13 grid points, including the terminal point, after which there is no modeled state transition. These prescribed courses therefore have at most 31 administration coordinates and three daily rest switches. Thirty of the administration coordinates precede a modeled transition. This bound applies to the specified course and administration windows.

An oncology research team schedules doses and timing for preoperative combination chemotherapy over a fixed treatment horizon. It considers drug concentrations and cell dynamics under different tumor-composition scenarios. Plans must follow per-dose and daily limits, meal-time oral dosing, tablet quantities, and rest-day rules, while using the specified toxicity approximation and conservative surgical-readiness assessment. A common treatment schedule applies across scenarios. The objective focuses on improving tumor suppression at the end of treatment in the most likely tumor scenario.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Ajayi, Temitayo; Hosseinian, Seyedmohammadhossein; Schaefer, Andrew J.; Fuller, Clifton D. (2024). Combination Chemotherapy Optimization with Discrete Dosing. INFORMS Journal on Computing, 36(2), 434–455. [DOI: 10.1287/ijoc.2022.0207](https://doi.org/10.1287/ijoc.2022.0207)

```bibtex
@article{P0437,
  author = {Ajayi, Temitayo and Hosseinian, Seyedmohammadhossein and Schaefer, Andrew J. and Fuller, Clifton D.},
  title = {{Combination Chemotherapy Optimization with Discrete Dosing}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {2},
  pages = {434--455},
  doi = {10.1287/ijoc.2022.0207},
  url = {https://doi.org/10.1287/ijoc.2022.0207}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2022.0207) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2022.0207) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.2022.0207) · [pubmed.ncbi.nlm.nih.gov](https://pubmed.ncbi.nlm.nih.gov/38883557/)
<!-- benchmark:paper-citation:end -->


| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Standalone construction, solving and validation |
| [data_instances/README.en.md](data_instances/README.md) | 3 small, 4 medium and 3 large instances with results |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solver, checker and source manifest |

The selected discrete-dose model, printed white-cell approximation and three-drug operational rules are retained. Instances are synthetic experimental inputs.

Construction freezes base data, constructs a complete feasible witness, calibrates controlled bounds, and checks every original equation and constraint effectiveness. Public `instance.json` files exclude construction witnesses and answers; results are stored separately in `solution.json`.

All 10 native incumbents passed independent feasibility checks and were then stopped with status `INTERRUPTED`. This certifies feasibility, not optimality.

Run `python generator.py --help` for generation, solve and check options. Generation does not optimize by default; explicit solves require `gurobipy` and a valid license.

```shell
python generator.py --output-dir generated --scale all --seed 20261113
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json
```


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

The large instances retain 12 time steps and four scenarios. A single shared synthetic schedule governs 19,231 to 19,233 response categories. Use `--categories` to choose the count. Generation freezes the random primitives, propagates a complete nonzero witness, calibrates the original bounds and checks the witness together with both selective counterexamples. The solver substitutes the linear state recurrence to obtain a lower bound, then supplies the candidate to the complete native Gurobi model with all category, time and scenario states. The public checker replays every original constraint and the objective.

---

<a name="chinese"></a>

# 兼顾毒性与手术目标的组合化疗离散给药安排

[English](#english) · [简体中文](#chinese)

**P0437** · 医疗

**论文原名：** Combination Chemotherapy Optimization with Discrete Dosing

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

三个大实例使用同一患者的三天给药时间网格，分别含 19,231、19,232、19,233 个治疗反应类别。三项 Gurobi 模型分别有 1,000,456、1,000,508、1,000,560 个变量，1,077,632、1,077,688、1,077,744 条约束。各类别和情景共享一份给药方案。两种口服药各有 9 个许可餐时，第三种药有 13 个网格点，其中末点不进入后续状态转移。就这些实例而言，最多有 31 个给药坐标和 3 个休息开关；30 个给药坐标后面还有模型内的状态转移。该上界对应这里规定的疗程与给药窗口。

肿瘤治疗研究团队在给定治疗期内安排术前组合化疗的剂量和日程，考虑不同肿瘤组成情景下的药物浓度与细胞变化。计划须遵守单次和每日剂量、口服用餐时点、药片数量及休息日规则，并通过给定的毒性近似控制白细胞相关风险、满足保守的手术准备评估要求。研究重点是改善最可能肿瘤情景下治疗结束时的肿瘤抑制效果，各情景共用同一治疗安排。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Ajayi, Temitayo; Hosseinian, Seyedmohammadhossein; Schaefer, Andrew J.; Fuller, Clifton D. (2024). Combination Chemotherapy Optimization with Discrete Dosing. INFORMS Journal on Computing, 36(2), 434–455. [DOI: 10.1287/ijoc.2022.0207](https://doi.org/10.1287/ijoc.2022.0207)

```bibtex
@article{P0437,
  author = {Ajayi, Temitayo and Hosseinian, Seyedmohammadhossein and Schaefer, Andrew J. and Fuller, Clifton D.},
  title = {{Combination Chemotherapy Optimization with Discrete Dosing}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {2},
  pages = {434--455},
  doi = {10.1287/ijoc.2022.0207},
  url = {https://doi.org/10.1287/ijoc.2022.0207}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2022.0207) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2022.0207) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/ijoc.2022.0207) · [pubmed.ncbi.nlm.nih.gov](https://pubmed.ncbi.nlm.nih.gov/38883557/)
<!-- benchmark:paper-citation:end -->


| 文件或目录 | 内容 |
| --- | --- |
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 数学模型 |
| [generator.py](generator.py) | 单文件实例构造、求解与校验 |
| [data_instances/README.md](data_instances/README.md#chinese) | 小规模3例、中规模4例、大规模3例与对应结果 |
| [problem_description/with_symbols](problem_description/with_symbols) | 中英文有符号描述 |
| [problem_description/without_symbols](problem_description/without_symbols) | 中英文无符号描述 |
| [solver_code](solver_code) | 求解代码、校验器和来源清单 |

保留所选论文的离散剂量模型、白细胞近似和三种药物的运行条件；数据为合成实验输入。

构造顺序：冻结基础数据，构造完整可行见证，再设置较紧的可调约束，最后逐式校验及检查约束有效性。公开 `instance.json` 不包含构造见证或解；对应结果单独保存在 `solution.json`。

本题10个结果均取得原生可行解，在独立校验后停止，保留 `INTERRUPTED` 状态；通过可行性验收，不声称最优性证明。

运行 `python generator.py --help` 查看生成、求解及校验参数。生成默认不调用优化器；显式求解需要安装 `gurobipy` 并配置有效许可证。

```shell
python generator.py --output-dir generated --scale all --seed 20261113
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json
```


<!-- benchmark:standard-submission:start -->
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->

大实例保留 12 个时间步及 4 个随机情景，把共同采用同一计划的合成响应类别数扩展到 19,231 至 19,233。生成器可用 `--categories` 指定类别数。生成过程仍先固定原始随机参数，再传播完整非零见证、设置边界，并逐行检验正例及两个反例。求解器先代入线性状态递推式，得到共用计划的目标下界，再把候选解交给保留每个类别、时间点和情景的完整原生 Gurobi 模型。公共检查器逐项重算原始约束及目标。
