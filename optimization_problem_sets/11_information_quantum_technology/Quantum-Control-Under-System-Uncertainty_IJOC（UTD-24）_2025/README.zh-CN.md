# 不确定量子演化下的连续控制强度安排

[English](README.md) · **简体中文**

**P0056** · 信息与量子技术

**论文原名：** Binary Quantum Control Optimization with Uncertain Hamiltonians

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

量子控制实验的规划者需要为多个控制通道安排随时间变化的作用强度，同一套安排用于多种可能的扰动情形。系统自身的演化和控制作用都可能偏离预期，因此需要按给定的逐步近似评估最终状态与期望目标的差距。规划者在平均表现、较差情形的风险和总控制强度偏离参考水平的代价之间权衡，选择整体评价较好的控制安排。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Fei, Xinyu; Brady, Lucas T.; Larson, Jeffrey; Leyffer, Sven; Shen, Siqian. (2025). Binary Quantum Control Optimization with Uncertain Hamiltonians. INFORMS Journal on Computing, 37(1), 86–106. [DOI: 10.1287/ijoc.2024.0560](https://doi.org/10.1287/ijoc.2024.0560)

```bibtex
@article{P0056,
  author = {Fei, Xinyu and Brady, Lucas T. and Larson, Jeffrey and Leyffer, Sven and Shen, Siqian},
  title = {{Binary Quantum Control Optimization with Uncertain Hamiltonians}},
  journal = {INFORMS Journal on Computing},
  year = {2025},
  volume = {37},
  number = {1},
  pages = {86--106},
  doi = {10.1287/ijoc.2024.0560},
  url = {https://doi.org/10.1287/ijoc.2024.0560}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2024.0560) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2024.0560)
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
