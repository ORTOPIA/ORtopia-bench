<a name="english"></a>

# Connected Automated Vehicle Acceleration and Spacing Planning in Mixed Traffic

[English](#english) · [简体中文](#chinese)

**P0442** · Road Planning and Vehicle Control

**Source paper:** Distributed data-driven predictive control for cooperatively smoothing mixed traffic flow

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 5 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 5 pages](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3 of 5 pages](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4 of 5 pages](assets/mathematical_model/page-04.svg)

![Mathematical model, page 5 of 5 pages](assets/mathematical_model/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A traffic controller coordinates connected automated vehicles traveling among human-driven vehicles behind a leading vehicle. Recorded local driving data and current observations support acceleration and spacing plans for the upcoming prediction horizon. Neighboring vehicle groups must agree on shared speed predictions, while acceleration and actual gaps remain within specified limits. The objective balances deviations from desired speeds and gaps against acceleration effort and mismatch with noisy observations, producing a coordinated control plan for the current prediction horizon.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Wang, Jiawei; Lian, Yingzhao; Jiang, Yuning; Xu, Qing; Li, Keqiang; Jones, Colin N. (2023). Distributed data-driven predictive control for cooperatively smoothing mixed traffic flow. Transportation Research Part C: Emerging Technologies, 155, Article 104274. [DOI: 10.1016/j.trc.2023.104274](https://doi.org/10.1016/j.trc.2023.104274)

```bibtex
@article{P0442,
  author = {Wang, Jiawei and Lian, Yingzhao and Jiang, Yuning and Xu, Qing and Li, Keqiang and Jones, Colin N.},
  title = {{Distributed data-driven predictive control for cooperatively smoothing mixed traffic flow}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2023},
  volume = {155},
  pages = {104274},
  doi = {10.1016/j.trc.2023.104274},
  url = {https://doi.org/10.1016/j.trc.2023.104274}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2023.104274) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2023.104274) · [www.sciencedirect.com](https://www.sciencedirect.com/science/article/pii/S0968090X23002632)
<!-- benchmark:paper-citation:end -->


| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Complete selected model and source qualifications |
| [generator.py](generator.py) | Standalone instance construction, solving and checking |
| [data_instances/README.en.md](data_instances/README.md) | Three small, four medium and three large instances, with results |
| [problem_description/with_symbols](problem_description/with_symbols) | Chinese and English symbolic descriptions |
| [problem_description/without_symbols](problem_description/without_symbols) | Chinese and English plain-language descriptions |
| [solver_code](solver_code) | Solver, mathematical checker and source manifest |

## Selected model and input scope

Small instances I001, I002 and I003 contain 120 × 102, 120 × 102, 120 × 102 variables × constraints, respectively.

The complete decomposed formulation (50) retains all copy variables, inherited affine domains, neighbor coupling and input/spacing bounds. The objective uses the explicitly selected author-supported velocity weights and full horizon expansion. Dimensional problems in the printed cost and unavailable external proofs remain disclosed; literal equality to the malformed printed expression is not claimed.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is preprint arXiv:2210.13171v2 (April 28, 2023). The reference on this page identifies the corresponding published article; the modeled scope remains that of the attached source and the disclosures in this problem.

## Generate, solve and check

Run these commands from this problem directory. Generation does not run an optimizer unless `--solve` is specified. Install the dependencies used by the bundled source; optimization with Gurobi requires `gurobipy` and a valid license.

If independent quality checks explicitly reject a batch, the generator changes the seed for the whole batch, with at most 8 attempts. The manifest records `requested_seed`, `effective_seed` and rejection reasons; use `--max-generation-attempts 1` to use only the supplied seed. Public inputs are written only after all selected instances pass validation.

Install the runtime dependencies for this batch with the following command. Gurobi optimization also requires a valid license.

```shell
python -m pip install gurobipy numpy mpmath
```

```shell
python generator.py --output-dir generated --scale all --seed 20261117
python generator.py --output-dir generated_solved --scale small --seed 20261117 --solve
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
```

<!-- benchmark:standard-submission:start -->
## Standard submissions

Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. The evaluator can use the local checker or `tools/check_added_problems.py`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 混合车流中网联自动驾驶车辆加速度与车间距规划问题

[English](#english) · [简体中文](#chinese)

**P0442** · 道路规划与车辆控制

**论文原名：** Distributed data-driven predictive control for cooperatively smoothing mixed traffic flow

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 6 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 6 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 6 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 6 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 6 页](assets/mathematical_model_zh/page-05.svg)

![数学模型，第 6 页，共 6 页](assets/mathematical_model_zh/page-06.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

交通控制方协调混合车流中的联网自动驾驶车辆，使其与人工驾驶车辆共同跟随前车行驶。控制方利用已记录的局部行驶数据和当前观测，为接下来一段时间安排加速度和跟车间距，并使相邻车辆之间共享的速度预测保持一致。车辆加速度和实际间距须符合给定上下限。目标是在当前预测时段内减少速度、间距偏离及加速控制投入，同时兼顾预测对含噪观测数据的贴合程度。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Wang, Jiawei; Lian, Yingzhao; Jiang, Yuning; Xu, Qing; Li, Keqiang; Jones, Colin N. (2023). Distributed data-driven predictive control for cooperatively smoothing mixed traffic flow. Transportation Research Part C: Emerging Technologies, 155, Article 104274. [DOI: 10.1016/j.trc.2023.104274](https://doi.org/10.1016/j.trc.2023.104274)

```bibtex
@article{P0442,
  author = {Wang, Jiawei and Lian, Yingzhao and Jiang, Yuning and Xu, Qing and Li, Keqiang and Jones, Colin N.},
  title = {{Distributed data-driven predictive control for cooperatively smoothing mixed traffic flow}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2023},
  volume = {155},
  pages = {104274},
  doi = {10.1016/j.trc.2023.104274},
  url = {https://doi.org/10.1016/j.trc.2023.104274}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2023.104274) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2023.104274) · [www.sciencedirect.com](https://www.sciencedirect.com/science/article/pii/S0968090X23002632)
<!-- benchmark:paper-citation:end -->


| 文件或目录 | 内容 |
| --- | --- |
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 完整所选模型及来源限制说明 |
| [generator.py](generator.py) | 单文件实例构造、求解与校验 |
| [data_instances/README.md](data_instances/README.md#chinese) | 小规模 3 例、中规模 4 例、大规模 3 例及对应结果 |
| [problem_description/with_symbols](problem_description/with_symbols) | 中英文有符号描述 |
| [problem_description/without_symbols](problem_description/without_symbols) | 中英文无符号描述 |
| [solver_code](solver_code) | 求解器、数学检查器及来源清单 |

## 所选模型与输入范围

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 120 × 102, 120 × 102, 120 × 102。

采用完整分解式（50），包含所有复制变量、继承的仿射域、邻居耦合和输入/间距边界。目标使用已明确选择的作者实现所支持的速度权重与完整时域展开；印刷成本式的维度问题与未提供的外部证明保持披露，不声称与有误印刷式逐字等同。

上方完整模型保留来源限制说明。公开输入将数学数据与构造见证、生成过程审核元数据分离；参考结果保留实际求解状态与目标值。检查器重新计算模型约束和所提交的目标值，允许提交其他可行解，不凭状态标签判定全局最优性。

**来源版本说明：** 所附 PDF 为 arXiv:2210.13171v2（2023 年 4 月 28 日）预印本；本页引用为对应正式发表论文的书目信息，模型范围仍以本题所附来源及已披露说明为准。

## 生成、求解与检查

以下命令在本题目录运行。默认生成不调用优化器，只有显式指定 `--solve` 才求解。请安装随包源代码所需的依赖；使用 Gurobi 求解须安装 `gurobipy` 并配置有效许可证。

独立质量检查明确拒绝时，生成器会整批更换种子，最多尝试 8 次；清单记录 `requested_seed`、`effective_seed` 和拒绝原因，设置 `--max-generation-attempts 1` 可严格只用给定种子。全部选中实例通过验证后才写入公开输入。

可用以下命令统一安装本批运行依赖；使用 Gurobi 优化还需配置有效许可证。

```shell
python -m pip install gurobipy numpy mpmath
```

```shell
python generator.py --output-dir generated --scale all --seed 20261117
python generator.py --output-dir generated_solved --scale small --seed 20261117 --solve
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
```

<!-- benchmark:standard-submission:start -->
## 标准提交

标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。测评端可使用本题检查器或 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
