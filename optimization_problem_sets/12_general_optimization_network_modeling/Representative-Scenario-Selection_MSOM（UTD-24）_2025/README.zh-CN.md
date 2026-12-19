# 用共享代表场景拟合分组观测

[English](README.md) · **简体中文**

**P0427** · 通用优化与网络建模

**论文原名：** Decarbonizing OCP

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 1 页](assets/mathematical_model_zh/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

规划团队希望用少量代表场景概括已经分组的观测资料，例如为后续能源规划整理太阳能发电形态。各组共用同一套代表场景，但可拥有不同的场景概率；每条观测允许按权重分配给多个代表。团队需要同时确定代表值、分配权重和各组概率，使所有组的观测与代表之间的加权拟合误差尽可能小。重叠分组中的同一观测会按各次成员关系参与评估。
<!-- benchmark:scenario-summary:end -->

[大规模实例 I011 的复算记录](validation/2026-11-19-p0427-i011.md)

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Bertsimas, Dimitris; Cory-Wright, Ryan; Digalakis, Vassilis, Jr. (2025). Decarbonizing OCP. Manufacturing & Service Operations Management, 27(6), 1760–1778. [DOI: 10.1287/msom.2022.0467](https://doi.org/10.1287/msom.2022.0467)

```bibtex
@article{P0427,
  author = {Bertsimas, Dimitris and Cory-Wright, Ryan and Digalakis, Jr., Vassilis},
  title = {{Decarbonizing OCP}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2025},
  volume = {27},
  number = {6},
  pages = {1760--1778},
  doi = {10.1287/msom.2022.0467},
  url = {https://doi.org/10.1287/msom.2022.0467}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/msom.2022.0467) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/msom.2022.0467)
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
