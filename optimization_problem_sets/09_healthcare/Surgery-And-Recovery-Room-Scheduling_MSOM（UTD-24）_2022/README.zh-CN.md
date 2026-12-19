# 固定手术室与恢复室容量下的无等待手术安排

[English](README.md) · **简体中文**

**P0012** · 医疗

**论文原名：** Adaptive Capacity Planning for Ambulatory Surgery Centers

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

日间手术中心要在既定数量的手术室和恢复室中，为当天全部患者分配房间并安排开始时间。每位患者完成手术后必须立即进入恢复阶段，不能等待空房，因此两个阶段需要同步衔接。各房间同时只能服务一人，患者要连续完成所需服务，并在计划结束前完成全部流程。中心在这些容量与时间要求下安排房间使用，尽量降低超过正常下班时间的加班费用，既定房间的容量费用仍照常计入。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Youn, Seokjun; Geismar, H. Neil; Sriskandarajah, Chelliah; Tiwari, Vikram. (2022). Adaptive Capacity Planning for Ambulatory Surgery Centers. Manufacturing & Service Operations Management, 24(6), 3135–3157. [DOI: 10.1287/msom.2022.1109](https://doi.org/10.1287/msom.2022.1109)

```bibtex
@article{P0012,
  author = {Youn, Seokjun and Geismar, H. Neil and Sriskandarajah, Chelliah and Tiwari, Vikram},
  title = {{Adaptive Capacity Planning for Ambulatory Surgery Centers}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2022},
  volume = {24},
  number = {6},
  pages = {3135--3157},
  doi = {10.1287/msom.2022.1109},
  url = {https://doi.org/10.1287/msom.2022.1109}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/msom.2022.1109) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/msom.2022.1109) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/msom.2022.1109)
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
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。本题按患者和阶段填写房间及开始时间。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->

## 大实例的决策与验解

同一天的手术室和复苏室由全部患者共享。患者接受完手术即转入复苏室。每例按患者、房间和可行开工时段统计原模型的预订变量。带有 `surgery_primal_layout` 的输入采用 `surgery_primal` 和数值 `objective`。该字符串依次包含 `surgery_layout` 返回的全部原始坐标，以小端 float64 排列，经 zlib 压缩和 Base64 编码。验解器复算房间占用、无等待转运和加班费用。
