<a name="english"></a>

# Preventive AC Dispatch with Generator and Voltage Responses to Contingencies

[English](#english) · [简体中文](#chinese)

**P0438** · Energy and Infrastructure

**Source paper:** Recent Developments in Security-Constrained AC Optimal Power Flow: Overview of Challenge 1 in the ARPA-E Grid Optimization Competition

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0438 mathematical model, page 1 of 4](assets/mathematical_model/page-01.svg)

![P0438 mathematical model, page 2 of 4](assets/mathematical_model/page-02.svg)

![P0438 mathematical model, page 3 of 4](assets/mathematical_model/page-03.svg)

![P0438 mathematical model, page 4 of 4](assets/mathematical_model/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A power-system operator jointly selects normal and contingency operating points for generation, voltages, line flows, and reactive compensation. Outages remove specified equipment, while remaining generators respond to frequency decline and voltage-control requirements within output, voltage, and line-rating limits. All operating states follow alternating-current network relationships. Supply-demand imbalances and overload allowances at line ends incur costs. The objective combines normal generation and normal-state violation costs with the average penalty across the supplied contingency set.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Aravena, Ignacio; Molzahn, Daniel K.; Zhang, Shixuan; Petra, Cosmin G.; Curtis, Frank E.; Tu, Shenyinying; Wächter, Andreas; Wei, Ermin; Wong, Elizabeth; Gholami, Amin; Sun, Kaizhao; Sun, Xu Andy; Elbert, Stephen T.; Holzer, Jesse T.; Veeramany, Arun. (2023). Recent Developments in Security-Constrained AC Optimal Power Flow: Overview of Challenge 1 in the ARPA-E Grid Optimization Competition. Operations Research, 71(6), 1997–2014. [DOI: 10.1287/opre.2022.0315](https://doi.org/10.1287/opre.2022.0315)

```bibtex
@article{P0438,
  author = {Aravena, Ignacio and Molzahn, Daniel K. and Zhang, Shixuan and Petra, Cosmin G. and Curtis, Frank E. and Tu, Shenyinying and W{\"{a}}chter, Andreas and Wei, Ermin and Wong, Elizabeth and Gholami, Amin and Sun, Kaizhao and Sun, Xu Andy and Elbert, Stephen T. and Holzer, Jesse T. and Veeramany, Arun},
  title = {{Recent Developments in Security-Constrained AC Optimal Power Flow: Overview of Challenge 1 in the ARPA-E Grid Optimization Competition}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {1997--2014},
  doi = {10.1287/opre.2022.0315},
  url = {https://doi.org/10.1287/opre.2022.0315}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2022.0315) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2022.0315) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.2022.0315)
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

This is the explicitly amended main-paper model B: contingency averaging and terminal-voltage definitions, equation (7), squared active-flow self terms, online equipment domains, and a frequency-drop convention. It is not the full official competition model.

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

The large cases have 1,000, 1,002 and 1,004 buses and the same numbers of distinct single-circuit outages. All conditions share the preventive active dispatch. The generator calibrates equipment and line limits against the AC power flow. Every bus can adjust shunt susceptance in every condition with compensating local generator output. Use --size to select the bus count. Gurobi optimizes the controls at fixed reference voltages and angles. The public checker recomputes polar flows, nodal balance, equipment limits and the original objective. The resulting schedules are feasible, with global optimality of the full nonlinear model open.

---

<a name="chinese"></a>

# 考虑事故后机组与电压响应的预防性交流调度

[English](#english) · [简体中文](#chinese)

**P0438** · 能源与基础设施

**论文原名：** Recent Developments in Security-Constrained AC Optimal Power Flow: Overview of Challenge 1 in the ARPA-E Grid Optimization Competition

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 5 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 5 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 5 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 5 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 5 页](assets/mathematical_model_zh/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

电网运营者联合选择正常运行点和一组给定事故下的发电、电压、线路潮流及无功补偿安排。事故使部分设备停运，剩余机组按频率下降和电压控制要求响应，并受出力、正常或紧急电压及线路额定值限制。各工况遵循交流网络的功率关系，供需失衡和线路两端过载通过费用体现。目标是降低正常发电与正常运行违规费用，再加所有事故处罚的平均值。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Aravena, Ignacio; Molzahn, Daniel K.; Zhang, Shixuan; Petra, Cosmin G.; Curtis, Frank E.; Tu, Shenyinying; Wächter, Andreas; Wei, Ermin; Wong, Elizabeth; Gholami, Amin; Sun, Kaizhao; Sun, Xu Andy; Elbert, Stephen T.; Holzer, Jesse T.; Veeramany, Arun. (2023). Recent Developments in Security-Constrained AC Optimal Power Flow: Overview of Challenge 1 in the ARPA-E Grid Optimization Competition. Operations Research, 71(6), 1997–2014. [DOI: 10.1287/opre.2022.0315](https://doi.org/10.1287/opre.2022.0315)

```bibtex
@article{P0438,
  author = {Aravena, Ignacio and Molzahn, Daniel K. and Zhang, Shixuan and Petra, Cosmin G. and Curtis, Frank E. and Tu, Shenyinying and W{\"{a}}chter, Andreas and Wei, Ermin and Wong, Elizabeth and Gholami, Amin and Sun, Kaizhao and Sun, Xu Andy and Elbert, Stephen T. and Holzer, Jesse T. and Veeramany, Arun},
  title = {{Recent Developments in Security-Constrained AC Optimal Power Flow: Overview of Challenge 1 in the ARPA-E Grid Optimization Competition}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {1997--2014},
  doi = {10.1287/opre.2022.0315},
  url = {https://doi.org/10.1287/opre.2022.0315}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2022.0315) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2022.0315) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/opre.2022.0315)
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

此处采用公开标注的主文修订模型 B：补事故平均求和和端电压定义、补式(7)、修正有功潮流平方项及停运设备适用域，并将频率变量定义为频率下降量；不等同于官方完整竞赛模型。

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

三个大实例分别包含 1,000、1,002、1,004 个母线和同样数量的单线路退出工况。每个工况与基态共用同一套预防性有功调度。设备和线路限值由实际交流潮流校准，每个母线在每个工况下都能通过在线机组配合调节电纳。使用 --size 指定母线数量。Gurobi 在固定电压和相角的交流参考点优化控制量，公开检查器重新计算极坐标潮流、母线平衡、设备限值和原目标。结果为可行解，尚未证明整个非线性模型的全局最优性。
