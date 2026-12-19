<a name="english"></a>

# Generation and branch flows in an alternating-current network

[English](#english) · [简体中文](#chinese)

**P0176** · Energy and Infrastructure

**Source paper:** Solving AC Optimal Power Flow with Discrete Decisions to Global Optimality

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0176 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A grid operator schedules active and reactive generation, bus voltages, and branch flows for a given alternating-current network. Every bus must satisfy power balance, branches must remain within thermal ratings, and generator outputs, voltage magnitudes, and angle relationships must meet their permitted ranges. Voltages and power flows are physically linked rather than independent choices. The operator seeks the lowest total generation cost while satisfying all of these operating requirements together.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Aigner, Kevin-Martin; Burlacu, Robert; Liers, Frauke; Martin, Alexander. (2023). Solving AC Optimal Power Flow with Discrete Decisions to Global Optimality. INFORMS Journal on Computing, 35(2), 458–474. [DOI: 10.1287/ijoc.2023.1270](https://doi.org/10.1287/ijoc.2023.1270)

```bibtex
@article{P0176,
  author = {Aigner, Kevin-Martin and Burlacu, Robert and Liers, Frauke and Martin, Alexander},
  title = {{Solving AC Optimal Power Flow with Discrete Decisions to Global Optimality}},
  journal = {INFORMS Journal on Computing},
  year = {2023},
  volume = {35},
  number = {2},
  pages = {458--474},
  doi = {10.1287/ijoc.2023.1270},
  url = {https://doi.org/10.1287/ijoc.2023.1270}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2023.1270) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2023.1270)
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

## Million-variable large instances

Generators receive distinct real-power dispatch instructions on one connected AC network. AC balance and generator limits couple the dispatches. The direct count below uses active generation alone. The three cases have at least 1,000,008, 1,016,008, 1,032,008 direct decision variables, respectively.

```bash
python generator.py --scale large --connected-ac --size 125001 --seed 20261761 --time-limit 3600 --out generated/I001
```

---

<a name="chinese"></a>

# 交流电网的发电出力与支路潮流安排

[English](#english) · [简体中文](#chinese)

**P0176** · 能源与基础设施

**论文原名：** Solving AC Optimal Power Flow with Discrete Decisions to Global Optimality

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

电网运营方需要为给定交流网络安排各发电节点的有功和无功出力，并确定母线电压及支路潮流。各节点必须满足电力平衡，支路传输不能超过热容量，发电机出力、电压幅值和相角关系也要保持在允许范围内。电压与潮流相互关联，不能独立任意指定。运营方希望在全部运行条件同时满足的情况下，尽可能降低总发电费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Aigner, Kevin-Martin; Burlacu, Robert; Liers, Frauke; Martin, Alexander. (2023). Solving AC Optimal Power Flow with Discrete Decisions to Global Optimality. INFORMS Journal on Computing, 35(2), 458–474. [DOI: 10.1287/ijoc.2023.1270](https://doi.org/10.1287/ijoc.2023.1270)

```bibtex
@article{P0176,
  author = {Aigner, Kevin-Martin and Burlacu, Robert and Liers, Frauke and Martin, Alexander},
  title = {{Solving AC Optimal Power Flow with Discrete Decisions to Global Optimality}},
  journal = {INFORMS Journal on Computing},
  year = {2023},
  volume = {35},
  number = {2},
  pages = {458--474},
  doi = {10.1287/ijoc.2023.1270},
  url = {https://doi.org/10.1287/ijoc.2023.1270}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2023.1270) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2023.1270)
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

## 百万变量大实例

每台发电机独立提交有功出力，受同一个连通电网的交流潮流和机组上下限约束。全网按发电机下达调度指令，线路潮流和节点电压另计。 三个大实例分别有至少 1,000,008, 1,016,008, 1,032,008 个直接决策变量。

```bash
python generator.py --scale large --connected-ac --size 125001 --seed 20261761 --time-limit 3600 --out generated/I001
```
