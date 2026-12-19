<a name="english"></a>

# Operating a Transmission Network with Fixed Line Availability

[English](#english) · [简体中文](#chinese)

**P0201** · Energy and Infrastructure

**Source paper:** Dynamic Transmission Line Switching Amid Wildfire-Prone Weather Under Decision-Dependent Uncertainty

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0201 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0201 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An electricity-network operator plans operation at a specified node using known line availability and generation at the preceding node. It chooses generator outputs, line switching, power flows, and load shedding. Each bus must balance supply and demand, generators must satisfy output and ramping limits, and line flows must respect switching states, angle relationships, and prescribed ratings. The operator can also select the prescribed overload-rating options. The objective minimizes the costs of the designated generators and load shedding across the network.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language. This paper has been formally published online by the journal (Articles in Advance); volume, issue and page numbers have not yet been assigned.

Estrada-Garcia, Juan-Alberto; Jiang, Ruiwei; Moreira, Alexandre. (2026). Dynamic Transmission Line Switching Amid Wildfire-Prone Weather Under Decision-Dependent Uncertainty. INFORMS Journal on Computing. Advance online publication (Articles in Advance). [DOI: 10.1287/ijoc.2025.1210](https://doi.org/10.1287/ijoc.2025.1210)

```bibtex
@article{P0201,
  author = {Estrada-Garcia, Juan-Alberto and Jiang, Ruiwei and Moreira, Alexandre},
  title = {{Dynamic Transmission Line Switching Amid Wildfire-Prone Weather Under Decision-Dependent Uncertainty}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  note = {Advance online publication (Articles in Advance)},
  doi = {10.1287/ijoc.2025.1210},
  url = {https://doi.org/10.1287/ijoc.2025.1210}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2025.1210) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2025.1210) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.2025.1210)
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

# 给定线路可用状态下的输电网运行安排

[English](#english) · [简体中文](#chinese)

**P0201** · 能源与基础设施

**论文原名：** Dynamic Transmission Line Switching Amid Wildfire-Prone Weather Under Decision-Dependent Uncertainty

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

电网运营者在某个给定运行节点，依据已知线路可用状态和上一节点的发电水平，安排发电量、线路通断、潮流及负荷削减。每个母线必须维持供需平衡，发电机须满足出力及爬坡限制，线路潮流须符合通断状态、相角关系和给定额定值要求。运营者还可在给定规则下选择线路的超载额定状态。目标是降低指定发电机的发电费用与全网负荷削减费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。 本文已由期刊正式在线发表（Articles in Advance），尚未分配卷期页码。

Estrada-Garcia, Juan-Alberto; Jiang, Ruiwei; Moreira, Alexandre. (2026). Dynamic Transmission Line Switching Amid Wildfire-Prone Weather Under Decision-Dependent Uncertainty. INFORMS Journal on Computing. Advance online publication (Articles in Advance). [DOI: 10.1287/ijoc.2025.1210](https://doi.org/10.1287/ijoc.2025.1210)

```bibtex
@article{P0201,
  author = {Estrada-Garcia, Juan-Alberto and Jiang, Ruiwei and Moreira, Alexandre},
  title = {{Dynamic Transmission Line Switching Amid Wildfire-Prone Weather Under Decision-Dependent Uncertainty}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  note = {Advance online publication (Articles in Advance)},
  doi = {10.1287/ijoc.2025.1210},
  url = {https://doi.org/10.1287/ijoc.2025.1210}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2025.1210) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2025.1210) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/ijoc.2025.1210)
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

## Large-instance generation units

The large instances resolve each bus supply contract into individually dispatchable metered devices. Each device has a physical lower and upper generation limit, previous output, and upward and downward ramp allowances. The original nodal balance, line conditions, tariff and load-shedding objective connect every device to the same network. The input stores the existing contracts and bus membership, the number of devices per contract, and the seed. The public solver helper reconstructs every device’s operating thresholds with `device_limits(instance)`. Output coordinates use `p[contract_u0]`, `p[contract_u1]`, and subsequent zero-based indices. The solver reports source constraints and native Gurobi matrix dimensions separately.
