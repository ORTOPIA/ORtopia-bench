# 利用公交车队线路与站点运输包裹

[English](README.md) · **简体中文**

**P0279** · 货运与配送调度

**论文原名：** Freight-on-Transit for urban last-mile deliveries: A strategic planning approach

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0279 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

城市物流管理者考虑利用公共交通资源运输包裹，需要决定启用哪些车队、线路和上下货站点，并分配各类包裹运输量。每件包裹只能沿一条线路按给定站序运输，上下货站还需属于该商品可接受的范围。车队、线路和站点的启用相互关联，并受预算、数量上限、线路总运量与站点处理能力限制。目标是在这些资源条件下运送尽可能多的包裹，允许部分需求暂不覆盖。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Delle Donne, Diego; Alfandari, Laurent; Archetti, Claudia; Ljubić, Ivana. (2023). Freight-on-Transit for urban last-mile deliveries: A strategic planning approach. Transportation Research Part B: Methodological, 169, 53–81. [DOI: 10.1016/j.trb.2023.01.004](https://doi.org/10.1016/j.trb.2023.01.004)

```bibtex
@article{P0279,
  author = {Delle Donne, Diego and Alfandari, Laurent and Archetti, Claudia and Ljubi{\'{c}}, Ivana},
  title = {{Freight-on-Transit for urban last-mile deliveries: A strategic planning approach}},
  journal = {Transportation Research Part B: Methodological},
  year = {2023},
  volume = {169},
  pages = {53--81},
  doi = {10.1016/j.trb.2023.01.004},
  url = {https://doi.org/10.1016/j.trb.2023.01.004}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2023.01.004) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2023.01.004)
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
