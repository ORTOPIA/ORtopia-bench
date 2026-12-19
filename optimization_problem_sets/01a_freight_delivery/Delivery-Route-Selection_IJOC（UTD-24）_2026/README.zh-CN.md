# 为每位客户恰好服务一次的配送路径选择

[English](README.md) · **简体中文**

**P0433** · 货运与配送调度

**论文原名：** RouteOpt: An Open-Source Modular Exact Solver for Vehicle Routing Problems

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

配送管理者从一组已经给定的可行路径中选择配送方案。每条候选路径都具有固定费用和明确的服务客户清单，单条路径的载重或服务时间要求已体现在候选范围内。选择时必须保证每位客户恰好由一条采用的路径服务，不能遗漏，也不能让不同路径重复覆盖。目标是找到总费用最低的路径组合，比较范围以本次提供的候选路径为准。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。 本文已由期刊正式在线发表（Articles in Advance），尚未分配卷期页码。

You, Zhengzhong; Yang, Yu. (2026). RouteOpt: An Open-Source Modular Exact Solver for Vehicle Routing Problems. INFORMS Journal on Computing. Advance online publication (Articles in Advance). [DOI: 10.1287/ijoc.2025.1415](https://doi.org/10.1287/ijoc.2025.1415)

```bibtex
@article{P0433,
  author = {You, Zhengzhong and Yang, Yu},
  title = {{RouteOpt: An Open-Source Modular Exact Solver for Vehicle Routing Problems}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  note = {Advance online publication (Articles in Advance)},
  doi = {10.1287/ijoc.2025.1415},
  url = {https://doi.org/10.1287/ijoc.2025.1415}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2025.1415) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2025.1415) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/ijoc.2025.1415)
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

大实例有 1,000,000 至 1,000,002 位顾客，所有配送路线共用一组逐顾客覆盖等式。生成器在原价格范围内为基础路线定价，为其他路线设定至少覆盖所含顾客成本份额的报价。求解器优化含基础路线与单顾客路线的整数主问题，再逐条计算全部约 450 万条路线的约化成本，并以完整覆盖向量和原始目标验证最优性。
