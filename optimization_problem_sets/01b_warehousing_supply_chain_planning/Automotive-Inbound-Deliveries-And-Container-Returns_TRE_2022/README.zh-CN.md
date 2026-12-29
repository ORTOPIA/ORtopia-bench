# 汽车入厂配送与循环载具安排

[English](README.md) · **简体中文**

**P0183** · 仓储与供应链规划

**论文原名：** Optimizing automotive inbound logistics: A mixed-integer linear programming approach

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

汽车工厂需要统筹供应商的入厂配送和循环载具使用，为每家供应商选择运输模式、配送日期、频率与货量，并安排空箱回运。方案既要保持生产所需的库存与安全储备，也要满足入厂入口、仓储空间以及车辆重量和体积限制。部分配送还需遵守前后半周期的重复节奏。工厂希望综合降低运输、空箱回运、下单以及载具租赁和投资费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Baller, Reinhard; Fontaine, Pirmin; Minner, Stefan; Lai, Zhen. (2022). Optimizing automotive inbound logistics: A mixed-integer linear programming approach. Transportation Research Part E: Logistics and Transportation Review, 163, Article 102734. [DOI: 10.1016/j.tre.2022.102734](https://doi.org/10.1016/j.tre.2022.102734)

```bibtex
@article{P0183,
  author = {Baller, Reinhard and Fontaine, Pirmin and Minner, Stefan and Lai, Zhen},
  title = {{Optimizing automotive inbound logistics: A mixed-integer linear programming approach}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2022},
  volume = {163},
  pages = {102734},
  doi = {10.1016/j.tre.2022.102734},
  url = {https://doi.org/10.1016/j.tre.2022.102734}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2022.102734) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2022.102734)
<!-- benchmark:paper-citation:end -->

| 文件或目录 | 内容 |
| --- | --- |
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 数学模型 |
| [generator.py](generator.py) | 实例生成入口 |
| [data_instances](data_instances/) | 按规模和实例号组织的输入数据 |
| [problem_description/with_symbols](problem_description/with_symbols) | 有符号问题描述，中英文 |
| [problem_description/without_symbols](problem_description/without_symbols) | 无符号问题描述，中英文 |
| [solver_code](solver_code) | 求解器及可行性检查 |

在仓库内的本题目录运行 `python generator.py --help` 查看生成参数。已发布的输入按规模和实例号存放在 `data_instances/` 下。用 `solver_code/check_feasibility.py` 核验解。

大档实例 H001 有 5,123 家供应商，计划期为 24 天，共用 42 个运输分区和 12 项仓储资源。每家供应商选择整车运输（FTL）、CES 或零担拼车（LTL），并记录交货、空箱返还、库存和运价档位。


<!-- benchmark:standard-submission:start -->
优先使用 `solutions/<tier>/<case>/` 下的实例专用模板，未提供时使用题目根目录的 [solution_template.json](solution_template.json)。按模板填写决策。若含 `instance_sha256`，请填写当前实例文件的 SHA-256。提交前删除顶层 `template` 标记。
<!-- benchmark:standard-submission:end -->
