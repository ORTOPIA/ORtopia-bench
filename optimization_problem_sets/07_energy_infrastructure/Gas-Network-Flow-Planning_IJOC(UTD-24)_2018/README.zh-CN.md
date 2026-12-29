# 稳态水力压力与流量安排

[English](README.md) · **简体中文**

**P0213** · 能源与基础设施

**论文原名：** Solving Highly Detailed Gas Transport MINLPs: Block Separability and Penalty Alternating Direction Methods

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

网络运营商为由入口、出口和内部节点组成的有向管网安排稳态压力与流量。需要决定各节点压力、入口出口外部流量以及连接上的流量，使每个节点满足流量平衡，并符合给定管道和水力阻力器的压力损失关系。所有压力与流量都必须保持在指定范围内，各连接允许的流动方向也由这些范围确定。运营商按照既定运行评价规则比较整体方案，选择综合评价最低的压力与流量配置。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Geißler, Björn; Morsi, Antonio; Schewe, Lars; Schmidt, Martin. (2018). Solving Highly Detailed Gas Transport MINLPs: Block Separability and Penalty Alternating Direction Methods. INFORMS Journal on Computing, 30(2), 309–323. [DOI: 10.1287/ijoc.2017.0780](https://doi.org/10.1287/ijoc.2017.0780)

```bibtex
@article{P0213,
  author = {Gei{\ss}ler, Bj{\"{o}}rn and Morsi, Antonio and Schewe, Lars and Schmidt, Martin},
  title = {{Solving Highly Detailed Gas Transport MINLPs: Block Separability and Penalty Alternating Direction Methods}},
  journal = {INFORMS Journal on Computing},
  year = {2018},
  volume = {30},
  number = {2},
  pages = {309--323},
  doi = {10.1287/ijoc.2017.0780},
  url = {https://doi.org/10.1287/ijoc.2017.0780}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2017.0780) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2017.0780)
<!-- benchmark:paper-citation:end -->

| 文件或目录 | 内容 |
| --- | --- |
| [mathematical_model.tex](mathematical_model.tex) | 数学模型 |
| [generator.py](generator.py) | 实例生成入口 |
| [data_instances](data_instances/) | 小、中、大三档及实证数据，分别存放在 small、medium、large 和 real 目录 |
| [problem_description/with_symbols](problem_description/with_symbols) | 有符号问题描述，中英文 |
| [problem_description/without_symbols](problem_description/without_symbols) | 无符号问题描述，中英文 |
| [solver_code](solver_code) | 求解器及可行性检查 |

在题目目录内运行 `python generator.py --help` 查看实例生成参数。求解程序位于 `solver_code/`，可行性检查入口是 [check_feasibility.py](solver_code/check_feasibility.py)。


<!-- benchmark:standard-submission:start -->
在仓库根目录用 [prepare.py](../../../prepare.py) 选择题号、规模和实例号。使用它输出的 `solution_template.json`。优先使用实例目录或 `solutions/<规模>/<实例号>/` 中的专用模板，其次使用[题目根模板](solution_template.json)。按模板填写决策，保留对应实例的哈希值。若模板带有 `template` 标记，请在提交前移除。
<!-- benchmark:standard-submission:end -->
