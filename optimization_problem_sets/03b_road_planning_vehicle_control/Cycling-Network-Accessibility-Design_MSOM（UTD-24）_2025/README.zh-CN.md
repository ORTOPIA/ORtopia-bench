# 选择交通路段与节点改善以提高可达性

[English](README.md) · **简体中文**

**P0429** · 道路规划与车辆控制

**论文原名：** Machine Learning-Augmented Optimization of Large Bilevel and Two-Stage Stochastic Programs: Application to Cycling Network Design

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

交通规划者希望通过改善候选路段和节点提升出行可达性，例如建设更适合舒适骑行的网络。路段与节点各有独立预算，所选项目决定哪些候选连接可供使用，以及相关节点连接是否具备改善条件。规划者还为各起终点对安排满足给定流量关系的出行分布，并依据行驶时间评估可达性。目标是使各起终点对按重要性加权后的总体可达性尽可能高。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Chan, Timothy C. Y.; Lin, Bo; Saxe, Shoshanna. (2025). Machine Learning–Augmented Optimization of Large Bilevel and Two-Stage Stochastic Programs: Application to Cycling Network Design. Manufacturing & Service Operations Management, 27(6), 1851–1868. [DOI: 10.1287/msom.2024.1317](https://doi.org/10.1287/msom.2024.1317)

```bibtex
@article{P0429,
  author = {Chan, Timothy C. Y. and Lin, Bo and Saxe, Shoshanna},
  title = {{Machine Learning--Augmented Optimization of Large Bilevel and Two-Stage Stochastic Programs: Application to Cycling Network Design}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2025},
  volume = {27},
  number = {6},
  pages = {1851--1868},
  doi = {10.1287/msom.2024.1317},
  url = {https://doi.org/10.1287/msom.2024.1317}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/msom.2024.1317) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/msom.2024.1317)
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

大实例保留生成器随机抽取的费用、弧时长和起讫需求。环上每个节点只有两条正向弧，对每项需求可列出所有符合时限的短路径。求解器先在共用改造预算下求解精确的路径投影，再把选择展开为原始逐弧流量，交给完整的 Gurobi 网络设计模型和公共检查器。
