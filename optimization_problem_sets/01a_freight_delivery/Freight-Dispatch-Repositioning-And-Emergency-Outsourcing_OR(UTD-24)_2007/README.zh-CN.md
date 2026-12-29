# 车队载货运输与空车调拨决策问题

[English](README.md) · **简体中文**

**P0449** · 货运与配送调度

**论文原名：** Sensitivity Analysis of a Dynamic Fleet Management Model Using Approximate Dynamic Programming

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

根据各起点的可用车辆和线路货量安排载货运输与空车调拨。

<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Topaloglu, Huseyin; Powell, Warren B. (2007). Sensitivity Analysis of a Dynamic Fleet Management Model Using Approximate Dynamic Programming. Operations Research, 55(2), 319–331. [DOI: 10.1287/opre.1060.0347](https://doi.org/10.1287/opre.1060.0347)

```bibtex
@article{P0449,
  author = {Topaloglu, Huseyin and Powell, Warren B.},
  title = {{Sensitivity Analysis of a Dynamic Fleet Management Model Using Approximate Dynamic Programming}},
  journal = {Operations Research},
  year = {2007},
  volume = {55},
  number = {2},
  pages = {319--331},
  doi = {10.1287/opre.1060.0347},
  url = {https://doi.org/10.1287/opre.1060.0347}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.1060.0347) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.1060.0347) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/abs/10.1287/opre.1060.0347)
<!-- benchmark:paper-citation:end -->


| 文件或目录 | 内容 |
| --- | --- |
| [mathematical_model_CN.tex](mathematical_model_CN.tex) | 中文数学模型 |
| [generator.py](generator.py) | 配合仓库工具生成实例 |
| [data_instances](data_instances) | 各档实例的输入文件 |
| [problem_description/with_symbols](problem_description/with_symbols) | 中英文有符号描述 |
| [problem_description/without_symbols](problem_description/without_symbols) | 中英文无符号描述 |
| [solver_code](solver_code) | 求解器、数学检查器及来源清单 |

## 各档任务

小中档逐期调度单一车型。每期最小化当期调度成本与给定延续价值之和，轨迹总成本只累计实际调度成本。大档为两种车型共享货量上限的单期调度，目标同时计入调度成本与延续成本。

[带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [模型说明](problem_description/model_details_CN.md)

**来源版本说明：** 所附 PDF 为作者稿，记载 2006 年 2 月接收；本页引用为 2007 年正式发表信息。

## 生成、求解与检查

在本题目录运行以下命令，按小档已发布实例逐期求解。每期同时考虑调度成本和延续成本。检查器验证该期无改进环，再累计实际调度成本。

```shell
python solver_code/small/I001/solve.py data_instances/small/I001/instance.json dispatch.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --scale small --case I001 --solution dispatch.json
```

<!-- benchmark:standard-submission:start -->
## 提交格式

选择与实例对应的格式模板。

[小档 I001](solutions/small/I001/solution_template.json) · [中档 I001](solutions/medium/I001/solution_template.json) · [大档](solution_template.json)
<!-- benchmark:standard-submission:end -->
