# 双结算电力市场中的发电与储能售电安排

[English](README.md) · **简体中文**

**P0013** · 能源与基础设施

金融与商业。分别决定日前和实时市场的售电量。

**论文原名：** Integrated Stochastic Optimal Self-Scheduling for Two-Settlement Electricity Markets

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

电力运营者需要提前确定日前售电计划，并随实时情况变化调整售电、火电出力及储能充放电。安排必须持续满足电力收支平衡，同时遵守机组启停后的最短运行或停机时间、出力范围、爬坡能力和储能容量限制。风电供给与实时市场情况通过不同情景体现，各情景共用事先承诺的日前计划。运营者希望在考虑发电、启停和储能操作费用后，提高日前与实时交易合计的预期利润。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Pan, Kai; Guan, Yongpei. (2022). Integrated Stochastic Optimal Self-Scheduling for Two-Settlement Electricity Markets. INFORMS Journal on Computing, 34(3), 1819–1840. [DOI: 10.1287/ijoc.2021.1150](https://doi.org/10.1287/ijoc.2021.1150)

```bibtex
@article{P0013,
  author = {Pan, Kai and Guan, Yongpei},
  title = {{Integrated Stochastic Optimal Self-Scheduling for Two-Settlement Electricity Markets}},
  journal = {INFORMS Journal on Computing},
  year = {2022},
  volume = {34},
  number = {3},
  pages = {1819--1840},
  doi = {10.1287/ijoc.2021.1150},
  url = {https://doi.org/10.1287/ijoc.2021.1150}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2021.1150) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2021.1150)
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
