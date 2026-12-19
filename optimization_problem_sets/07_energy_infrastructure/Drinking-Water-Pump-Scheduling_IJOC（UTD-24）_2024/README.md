<a name="english"></a>

# Scheduling Pumps and Water Flows with Reference-Point Checks

[English](#english) · [简体中文](#chinese)

**P0208** · Energy and Infrastructure

**Source paper:** Polyhedral Relaxations for Optimal Pump Scheduling of Potable Water Distribution Networks

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0208 mathematical model, page 1 of 3](assets/mathematical_model/page-01.svg)

![P0208 mathematical model, page 2 of 3](assets/mathematical_model/page-02.svg)

![P0208 mathematical model, page 3 of 3](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A drinking-water operator uses a prescribed hydraulic approximation to schedule pumps, valves, pipe flows, and tank storage over several operating intervals. The plan must meet demand, balance flows, respect head and flow limits, and restore at least the initial tank storage by the end. Pump start limits and minimum running and stopping periods also apply. Reference-point bounds assess pipe losses and pump heads. The objective is to minimize pumping electricity costs under these operating requirements.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Tasseff, Byron; Bent, Russell; Coffrin, Carleton; Barrows, Clayton; Sigler, Devon; Stickel, Jonathan; Zamzam, Ahmed S.; Liu, Yang; Van Hentenryck, Pascal. (2024). Polyhedral Relaxations for Optimal Pump Scheduling of Potable Water Distribution Networks. INFORMS Journal on Computing, 36(4), 1040–1063. [DOI: 10.1287/ijoc.2022.0233](https://doi.org/10.1287/ijoc.2022.0233)

```bibtex
@article{P0208,
  author = {Tasseff, Byron and Bent, Russell and Coffrin, Carleton and Barrows, Clayton and Sigler, Devon and Stickel, Jonathan and Zamzam, Ahmed S. and Liu, Yang and Van Hentenryck, Pascal},
  title = {{Polyhedral Relaxations for Optimal Pump Scheduling of Potable Water Distribution Networks}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {4},
  pages = {1040--1063},
  doi = {10.1287/ijoc.2022.0233},
  url = {https://doi.org/10.1287/ijoc.2022.0233}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2022.0233) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2022.0233)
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

The large instances use a dual-feed extension (`coupled_extension`). The original 12-period radial network has at most 24 single-pump flow and on/off coordinates, and its branch withdrawals are prescribed. The new instances supply 10,417, 10,418 or 10,419 districts from the same reservoir, pump, storage tank and main. Each district has two pipes with different lengths and head loss, each with a physical valve. At least one feeder supplies the district in each of the 48 half-hour periods, and both may be used together. The original tank-level calibration, tariffs and daily demand profiles remain in force. Use `--dual-feed --size` to set the number of districts.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 采用参考点校核的水泵与配水运行安排

[English](#english) · [简体中文](#chinese)

**P0208** · 能源与基础设施

**论文原名：** Polyhedral Relaxations for Optimal Pump Scheduling of Potable Water Distribution Networks

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 4 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 4 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 4 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 4 页](assets/mathematical_model_zh/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

饮用水运营者依据给定的近似水力评估，安排多个运行区间内的水泵启停、阀门状态、管网流向和水箱蓄水，以满足各节点用水需求。计划须保持流量平衡、水头与流量范围、水箱动态及期末储水要求，还要遵守水泵最短连续运行和停机时间、启动次数限制。管道损失与泵扬程通过参考点构成的上下界共同检查，运营者希望在这些条件下使泵运行电费最低。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Tasseff, Byron; Bent, Russell; Coffrin, Carleton; Barrows, Clayton; Sigler, Devon; Stickel, Jonathan; Zamzam, Ahmed S.; Liu, Yang; Van Hentenryck, Pascal. (2024). Polyhedral Relaxations for Optimal Pump Scheduling of Potable Water Distribution Networks. INFORMS Journal on Computing, 36(4), 1040–1063. [DOI: 10.1287/ijoc.2022.0233](https://doi.org/10.1287/ijoc.2022.0233)

```bibtex
@article{P0208,
  author = {Tasseff, Byron and Bent, Russell and Coffrin, Carleton and Barrows, Clayton and Sigler, Devon and Stickel, Jonathan and Zamzam, Ahmed S. and Liu, Yang and Van Hentenryck, Pascal},
  title = {{Polyhedral Relaxations for Optimal Pump Scheduling of Potable Water Distribution Networks}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {4},
  pages = {1040--1063},
  doi = {10.1287/ijoc.2022.0233},
  url = {https://doi.org/10.1287/ijoc.2022.0233}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2022.0233) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2022.0233)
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

大实例采用双馈供水区扩展（`coupled_extension`）。原径向网络中，12 个时段的单台泵至多提供 24 个泵流量和开关坐标，各支路的需水量由输入确定。扩展后的 10,417、10,418 或 10,419 个用水区共用同一座水库、泵站、调节水箱和主干。每区有两条长度与水头损失不同的进水管，各由一个实体阀控制，48 个半小时时段内至少开一条，也允许两条同时供水。原水箱水位标定、电价和 24 小时需求曲线均保留。`--dual-feed --size` 指定双馈区数量。


<!-- benchmark:standard-submission:start -->
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
