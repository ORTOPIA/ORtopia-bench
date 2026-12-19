# 灾害救援物资配送与伤员转运

[English](README.md) · **简体中文**

**P0322** · 应急响应

仓储、物流、供应链。分配各供应点向受灾地区运送的物资数量。

**论文原名：** A hierarchical clustering and routing procedure for large scale disaster relief logistics planning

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

救援协调中心在可通行道路上统筹物资配送与伤员送医，决定道路运输量、车辆使用次数以及各需求点承担的物资和转运缺口。全网总缺口由现有物资供应和医院接收能力确定，不能为节省里程任意扩大。安排须满足需求点流量平衡、物资与伤员分别对应的车辆容量、医院能力和车辆出发次数限制。目标是以尽可能低的行驶距离或费用完成给定资源能够支持的救援运输。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Özdamar, Linet; Demir, Onur. (2012). A hierarchical clustering and routing procedure for large scale disaster relief logistics planning. Transportation Research Part E: Logistics and Transportation Review, 48(3), 591–602. [DOI: 10.1016/j.tre.2011.11.003](https://doi.org/10.1016/j.tre.2011.11.003)

```bibtex
@article{P0322,
  author = {{\"{O}}zdamar, Linet and Demir, Onur},
  title = {{A hierarchical clustering and routing procedure for large scale disaster relief logistics planning}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2012},
  volume = {48},
  number = {3},
  pages = {591--602},
  doi = {10.1016/j.tre.2011.11.003},
  url = {https://doi.org/10.1016/j.tre.2011.11.003}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2011.11.003) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2011.11.003)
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


大实例的各需求区共用一个救援仓库、同一车队和两所医院的接收容量。每个区域有一条物资进入道路及两条转运选择，接收能力有限时，部分车辆需驶向较远的医院。legal_relief_arcs_v1 按 CD 顺序列出供给点至各区、各区至第一和第二医院三组合法道路的货物、伤员及车辆值。原模型中不存在的道路固定为零。
