# 飓风救援物资生产、配送与应急安排

[English](README.md) · **简体中文**

**P0009** · 应急响应

仓储、物流、供应链。分配各供应点向受灾地区运送的物资数量。
工业生产、作业调度。按灾情阶段决定各中心的生产量。

**论文原名：** Markov Chain-Based Policies for Multistage Stochastic Integer Linear Programming with an Application to Disaster Relief Logistics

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

救援机构需要随着飓风形势变化，安排配送中心生产物资并向避难所送货。机构根据已经观察到的情况调整生产、运输和库存，也可以启动一种应急模式扩大后续产能。应急模式一旦启动便持续生效，在以后的阶段继续增加产能并产生费用，不能立即提高当前产能。安排受到物资库存和生产能力限制，并对未满足的避难所需求计入代价，目标是降低各可能灾情下生产、运输、库存、短缺和应急措施的预期总费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Castro, Margarita; Bodur, Merve; Song, Yongjia. (2026). Markov Chain–Based Policies for Multistage Stochastic Integer Linear Programming with an Application to Disaster Relief Logistics. Manufacturing & Service Operations Management, 28(3), 956–974. [DOI: 10.1287/msom.2023.0658](https://doi.org/10.1287/msom.2023.0658)

```bibtex
@article{P0009,
  author = {Castro, Margarita and Bodur, Merve and Song, Yongjia},
  title = {{Markov Chain--Based Policies for Multistage Stochastic Integer Linear Programming with an Application to Disaster Relief Logistics}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2026},
  volume = {28},
  number = {3},
  pages = {956--974},
  doi = {10.1287/msom.2023.0658},
  url = {https://doi.org/10.1287/msom.2023.0658}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/msom.2023.0658) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/msom.2023.0658)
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
