# 燃料限额下的发电启停安排

[English](README.md) · **简体中文**

**P0057** · 能源与基础设施

**论文原名：** A Polyhedral Study on Fuel-Constrained Unit Commitment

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

发电企业在燃料总量有限的情况下，为一台机组安排各时段的开停机和发电水平。企业需要考虑已经确定的初始状态、最短连续运行与停机时间、发电能力，以及正常运行和启停过程中的出力变化限制。不同时间的电价和生产费用会影响安排，企业希望在遵守燃料与运行要求的同时，权衡售电收入和生产、开机、启动及停机支出，降低净运营费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Pan, Kai; Zhao, Ming; Li, Chung-Lun; Qiu, Feng. (2022). A Polyhedral Study on Fuel-Constrained Unit Commitment. INFORMS Journal on Computing, 34(6), 3309–3324. [DOI: 10.1287/ijoc.2022.1235](https://doi.org/10.1287/ijoc.2022.1235)

```bibtex
@article{P0057,
  author = {Pan, Kai and Zhao, Ming and Li, Chung-Lun and Qiu, Feng},
  title = {{A Polyhedral Study on Fuel-Constrained Unit Commitment}},
  journal = {INFORMS Journal on Computing},
  year = {2022},
  volume = {34},
  number = {6},
  pages = {3309--3324},
  doi = {10.1287/ijoc.2022.1235},
  url = {https://doi.org/10.1287/ijoc.2022.1235}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2022.1235) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2022.1235)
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

## 大实例的决策与验解

一台机组连续运行 500,010、500,011、500,012 个时段。相邻时段受爬坡速度和最短开停机时间约束，全时域共用一个燃料上限。提交每期的启停、启动、出力及分段成本，检查器逐期复算。I001 按原完整 Gurobi MIP 运行，默认入口执行与 solver_code/commitment_generator_v1.py 逐字相同的程序。可用 `python generator.py --extract-original extracted.py` 复核两个文件的 SHA-256。I002 和 I003 的复现命令加入 `--priced-ramp`，需要 Numba。该选项对共同燃料约束取对偶价格，在保留所有跨期约束的最短路上求下界和可行热启动，并将该方案交给完整原 Gurobi MIP。表中分列原生状态、原始可行目标和独立界。
