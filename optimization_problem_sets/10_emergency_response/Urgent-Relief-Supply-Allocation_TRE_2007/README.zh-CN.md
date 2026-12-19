# 按区域紧急程度分配救灾物资

[English](README.md) · **简体中文**

**P0310** · 应急响应

仓储、物流、供应链。分配各供应点向受灾地区运送的物资数量。

**论文原名：** An emergency logistics distribution approach for quick response to urgent relief demand in disasters

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0310 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

救灾协调者在一个固定决策周期内，将不同物资从配送中心分给受灾区域。区域分组、需求预测和紧急程度已经确定，本次只决定配送数量。各中心不能超用现有库存，地区不能收到超过需求的物资，配送总体积还受本期已给车次运力限制。评价同时考虑各区域组的需求满足程度和配送费用，并按紧急程度加权。目标是在现有库存和运力允许的范围内，优先改善紧急区域的综合救援效果。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Sheu, Jiuh-Biing. (2007). An emergency logistics distribution approach for quick response to urgent relief demand in disasters. Transportation Research Part E: Logistics and Transportation Review, 43(6), 687–709. [DOI: 10.1016/j.tre.2006.04.004](https://doi.org/10.1016/j.tre.2006.04.004)

```bibtex
@article{P0310,
  author = {Sheu, Jiuh-Biing},
  title = {{An emergency logistics distribution approach for quick response to urgent relief demand in disasters}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2007},
  volume = {43},
  number = {6},
  pages = {687--709},
  doi = {10.1016/j.tre.2006.04.004},
  url = {https://doi.org/10.1016/j.tre.2006.04.004}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2006.04.004) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2006.04.004)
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
