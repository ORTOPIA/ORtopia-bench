# 多种运输方式的高铁货运安排

[English](README.md) · **简体中文**

**P0353** · 民航、铁路与海运港口

仓储、物流、供应链。在组织铁路货运运力的同时，把不同起讫点的货单分配给列车服务。

**论文原名：** Integrated optimization for high-speed railway express system with multiple modes

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 4 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 4 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 4 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 4 页](assets/mathematical_model_zh/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

铁路货运运营商根据给定需求，在客车捎带、预留车厢和货运专列之间分配不同货类，并决定预留数量、专列开行、发车时刻及运输路径。方案须符合货物与列车兼容性、货物备妥和交付期限、站点与列车容量、装卸能力以及线路通行容量。部分需求可以不承运并承担拒收费。运营商希望在运输收入中扣除装卸、距离运输、车厢预留、专列启用、等待及拒收费用后获得最大净收益。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Zhen, Lu; Zhang, Nianzu; Yang, Zhiyuan. (2023). Integrated optimization for high-speed railway express system with multiple modes. Transportation Research Part E: Logistics and Transportation Review, 180, Article 103336. [DOI: 10.1016/j.tre.2023.103336](https://doi.org/10.1016/j.tre.2023.103336)

```bibtex
@article{P0353,
  author = {Zhen, Lu and Zhang, Nianzu and Yang, Zhiyuan},
  title = {{Integrated optimization for high-speed railway express system with multiple modes}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {180},
  pages = {103336},
  doi = {10.1016/j.tre.2023.103336},
  url = {https://doi.org/10.1016/j.tre.2023.103336}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2023.103336) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2023.103336)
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


大实例使用同一起讫点的一个铁路货运市场。两吨货类在客运列车、预留车厢和包列三种模式之间竞争共同的站内装卸容量。实例中相同的系数以标量表示，p 列表与 R 中的货类顺序一一对应。original_rail_arrays_v1 解保留原变量，alpha、delta 按模式及货类排列，zeta、iota 和 eta 可用 constant_across_classes 表示每个货类均使用的同一组数值。检查器按原约束复算包括包列在内的全部目标项。
