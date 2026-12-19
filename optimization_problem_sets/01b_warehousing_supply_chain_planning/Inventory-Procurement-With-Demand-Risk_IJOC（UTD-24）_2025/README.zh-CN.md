# 需求分布不确定时的库存采购安排

[English](README.md) · **简体中文**

**P0036** · 仓储与供应链规划

**论文原名：** The Terminator: An Integration of Inner and Outer Approximations for Solving Wasserstein Distributionally Robust Chance Constrained Programs via Variable Fixing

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

库存管理者利用已观察到的需求样本制定采购安排，但还要防范实际需求分布偏离这些样本所反映的情况。采购活动受到各类资源上限约束，不同需求之间可以相关，允许承担的风险和分布变化范围均事先给定。管理者需要让足够多的样本通过需求保障检查，并为需求变化保留规定的风险余量。在共同满足资源与风险要求的采购方案中，目标是压低统一的费用上界。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Jiang, Nan; Xie, Weijun. (2025). The Terminator: An Integration of Inner and Outer Approximations for Solving Wasserstein Distributionally Robust Chance Constrained Programs via Variable Fixing. INFORMS Journal on Computing, 37(2), 381–412. [DOI: 10.1287/ijoc.2023.0299](https://doi.org/10.1287/ijoc.2023.0299)

```bibtex
@article{P0036,
  author = {Jiang, Nan and Xie, Weijun},
  title = {{The Terminator: An Integration of Inner and Outer Approximations for Solving Wasserstein Distributionally Robust Chance Constrained Programs via Variable Fixing}},
  journal = {INFORMS Journal on Computing},
  year = {2025},
  volume = {37},
  number = {2},
  pages = {381--412},
  doi = {10.1287/ijoc.2023.0299},
  url = {https://doi.org/10.1287/ijoc.2023.0299}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2023.0299) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2023.0299)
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
