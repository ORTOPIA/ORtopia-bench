<a name="english"></a>

# Electricity Dispatch with Network Fault Responses

[English](#english) · [简体中文](#chinese)

**P0104** · Energy and Infrastructure

**Source paper:** An ADMM-Based Distributed Optimization Method for Solving Security-Constrained AC Optimal Power Flow

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0104 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0104 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A power operator plans base generation settings and bus voltages together with responses to equipment failures. The plan represents active and reactive power flows, equipment availability, generator limits, and the prescribed output and voltage-control responses after a contingency. Supply–demand deviations and line or transformer overloads may be accommodated through penalized allowances. The operator balances normal generation expense against deviation and overload costs in the base case and across the specified contingency states.
<!-- benchmark:scenario-summary:end -->


One 32-bus grid shares a day-ahead schedule across all single-line outages. The cases have 1,024, 1,025 and 1,026 independently controlled units per bus. Validation covers AC balance, contingency limits and individual reactive dispatch. The direct decision counts for I001, I002 and I003 are at least 1,047,552, 1,048,576 and 1,049,600, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Gholami, Amin; Sun, Kaizhao; Zhang, Shixuan; Sun, Xu Andy. (2023). An ADMM-Based Distributed Optimization Method for Solving Security-Constrained Alternating Current Optimal Power Flow. Operations Research, 71(6), 2045–2060. [DOI: 10.1287/opre.2023.2486](https://doi.org/10.1287/opre.2023.2486)

```bibtex
@article{P0104,
  author = {Gholami, Amin and Sun, Kaizhao and Zhang, Shixuan and Sun, Xu Andy},
  title = {{An ADMM-Based Distributed Optimization Method for Solving Security-Constrained Alternating Current Optimal Power Flow}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {2045--2060},
  doi = {10.1287/opre.2023.2486},
  url = {https://doi.org/10.1287/opre.2023.2486}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2023.2486) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2023.2486) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.2023.2486)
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

# 考虑设备故障响应的电网交流运行安排

[English](#english) · [简体中文](#chinese)

**P0104** · 能源与基础设施

**论文原名：** An ADMM-Based Distributed Optimization Method for Solving Security-Constrained AC Optimal Power Flow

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

电力运营者需要同时考虑正常运行与设备故障情景，安排发电设定、母线电压及故障后的响应。方案必须反映交流网络中的有功与无功潮流、可用设备和机组出力范围，故障时按给定规则调整出力与电压控制模式。供需偏差和线路、变压器过载可计入惩罚费用。运营者希望平衡正常发电成本与各情景下的偏差和过载代价。
<!-- benchmark:scenario-summary:end -->


同一张 32 节点电网采用一个日前调度，并针对每条线路的单一故障调节各台机组。每个节点分别有 1,024、1,025、1,026 台可独立调节的机组。求解器检查交流网络平衡、事故后限值和机组无功分配。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,047,552、1,048,576、1,049,600 个。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Gholami, Amin; Sun, Kaizhao; Zhang, Shixuan; Sun, Xu Andy. (2023). An ADMM-Based Distributed Optimization Method for Solving Security-Constrained Alternating Current Optimal Power Flow. Operations Research, 71(6), 2045–2060. [DOI: 10.1287/opre.2023.2486](https://doi.org/10.1287/opre.2023.2486)

```bibtex
@article{P0104,
  author = {Gholami, Amin and Sun, Kaizhao and Zhang, Shixuan and Sun, Xu Andy},
  title = {{An ADMM-Based Distributed Optimization Method for Solving Security-Constrained Alternating Current Optimal Power Flow}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {2045--2060},
  doi = {10.1287/opre.2023.2486},
  url = {https://doi.org/10.1287/opre.2023.2486}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2023.2486) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2023.2486) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/opre.2023.2486)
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
