<a name="english"></a>

# Resilient distribution-grid and control-network investment

[English](#english) · [简体中文](#chinese)

**P0165** · Energy and Infrastructure

Information and Quantum Technology. Choose construction or hardening investments in the control communication network to provide connectivity for remote control.

**Source paper:** Communication-Constrained Expansion Planning for Resilient Distribution Systems

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0165 mathematical model, page 1 of 4](assets/mathematical_model/page-01.svg)

![P0165 mathematical model, page 2 of 4](assets/mathematical_model/page-02.svg)

![P0165 mathematical model, page 3 of 4](assets/mathematical_model/page-03.svg)

![P0165 mathematical model, page 4 of 4](assets/mathematical_model/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A utility jointly plans investments in distribution and control-communication networks, selecting new lines, switches, generators, and hardening measures. Equipment operation after damage depends on both electrical availability and communication access to its controls. Every specified damage scenario must meet minimum service shares for critical demand and overall demand while respecting voltage, line-capacity, and network-operating requirements. The utility seeks the least costly investment plan that provides these resilience guarantees across all scenarios.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Byeon, Geunyeong; Van Hentenryck, Pascal; Bent, Russell; Nagarajan, Harsha. (2020). Communication-Constrained Expansion Planning for Resilient Distribution Systems. INFORMS Journal on Computing, 32(4), 968–985. [DOI: 10.1287/ijoc.2019.0899](https://doi.org/10.1287/ijoc.2019.0899)

```bibtex
@article{P0165,
  author = {Byeon, Geunyeong and Van Hentenryck, Pascal and Bent, Russell and Nagarajan, Harsha},
  title = {{Communication-Constrained Expansion Planning for Resilient Distribution Systems}},
  journal = {INFORMS Journal on Computing},
  year = {2020},
  volume = {32},
  number = {4},
  pages = {968--985},
  doi = {10.1287/ijoc.2019.0899},
  url = {https://doi.org/10.1287/ijoc.2019.0899}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2019.0899) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2019.0899) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.2019.0899)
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

# 韧性配电与控制通信网络投资

[English](#english) · [简体中文](#chinese)

**P0165** · 能源与基础设施

信息与量子技术。选择控制通信网络的建设或加固投资，使远程控制具备通信连接。

**论文原名：** Communication-Constrained Expansion Planning for Resilient Distribution Systems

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

公用事业公司需要联合规划配电网和控制通信网的投资，选择新增线路、开关、发电设备以及加固位置。设备在损坏情景下能否运行，不仅取决于电气连接和抗损能力，也受控制通信是否连通影响。每个情景都要满足关键负荷及全网的最低供电比例，并遵守电压、线路容量和网络运行要求。公司希望用尽可能低的投资成本获得这些韧性保障。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Byeon, Geunyeong; Van Hentenryck, Pascal; Bent, Russell; Nagarajan, Harsha. (2020). Communication-Constrained Expansion Planning for Resilient Distribution Systems. INFORMS Journal on Computing, 32(4), 968–985. [DOI: 10.1287/ijoc.2019.0899](https://doi.org/10.1287/ijoc.2019.0899)

```bibtex
@article{P0165,
  author = {Byeon, Geunyeong and Van Hentenryck, Pascal and Bent, Russell and Nagarajan, Harsha},
  title = {{Communication-Constrained Expansion Planning for Resilient Distribution Systems}},
  journal = {INFORMS Journal on Computing},
  year = {2020},
  volume = {32},
  number = {4},
  pages = {968--985},
  doi = {10.1287/ijoc.2019.0899},
  url = {https://doi.org/10.1287/ijoc.2019.0899}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2019.0899) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2019.0899) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/ijoc.2019.0899)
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
