# 日前分区电力市场出清

[English](README.md) · **简体中文**

**P0209** · 能源与基础设施

金融与商业。联合确定市场报价的接受量和分区出清价格。

**论文原名：** Transmission Capacity Allocation in Zonal Electricity Markets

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

日前电力市场需要同时决定慢速机组母块是否接受、发电与备用报价的接受程度，以及消费者和备用需求的响应安排。不同交易分区之间的净交换必须平衡，并符合给定的完整网络安全边界。出清还受到机组最低出力、总容量及各控制区备用要求限制，价格和盈余记录必须与接受结果一致。目标是在供电、备用保障和网络安全条件下，降低发电、机组启用及需求响应相关的日前出清费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Aravena, Ignacio; Lété, Quentin; Papavasiliou, Anthony; Smeers, Yves. (2021). Transmission Capacity Allocation in Zonal Electricity Markets. Operations Research, 69(4), 1240–1255. [DOI: 10.1287/opre.2020.2082](https://doi.org/10.1287/opre.2020.2082)

```bibtex
@article{P0209,
  author = {Aravena, Ignacio and L{\'{e}}t{\'{e}}, Quentin and Papavasiliou, Anthony and Smeers, Yves},
  title = {{Transmission Capacity Allocation in Zonal Electricity Markets}},
  journal = {Operations Research},
  year = {2021},
  volume = {69},
  number = {4},
  pages = {1240--1255},
  doi = {10.1287/opre.2020.2082},
  url = {https://doi.org/10.1287/opre.2020.2082}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2020.2082) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2020.2082)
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

两个区域以同一条受限联络线交换电力，各自在同一市场中出清供电和备用。大实例给每台机组提供可调报价和可调备用余量；区内更换供给机组仍保持原始电力平衡、备用充足和统一价格支持。`paired_market` 中的 `energy_offer_factor` 和 `area_reserve_requirement` 可重现这组物理报价与分区需求。
