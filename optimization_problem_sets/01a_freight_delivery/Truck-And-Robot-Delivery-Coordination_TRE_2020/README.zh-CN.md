# 卡车与配送机器人的共同出发和会合安排

[English](README.md) · **简体中文**

**P0177** · 货运与配送调度

**论文原名：** Optimization and analysis of a robot-assisted last mile delivery system

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0177 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

配送运营者使用一辆卡车和一台配送机器人，从仓库共同出发并最终一同返回。行程由多次共同出发、分别配送和重新会合的操作组成，机器人每次携带的包裹数量有限，不出任务时可以随车行驶。每次操作需要等待较慢的一方完成，还要计入客户服务以及机器人的装卸时间。目标是在覆盖全部客户并保持行程连通的前提下，缩短总配送时间。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Simoni, Michele D.; Kutanoglu, Erhan; Claudel, Christian G. (2020). Optimization and analysis of a robot-assisted last mile delivery system. Transportation Research Part E: Logistics and Transportation Review, 142, Article 102049. [DOI: 10.1016/j.tre.2020.102049](https://doi.org/10.1016/j.tre.2020.102049)

```bibtex
@article{P0177,
  author = {Simoni, Michele D. and Kutanoglu, Erhan and Claudel, Christian G.},
  title = {{Optimization and analysis of a robot-assisted last mile delivery system}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2020},
  volume = {142},
  pages = {102049},
  doi = {10.1016/j.tre.2020.102049},
  url = {https://doi.org/10.1016/j.tre.2020.102049}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2020.102049) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2020.102049)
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


<!-- benchmark:standard-submission:start -->
优先使用 `solutions/<tier>/<case>/` 下的实例专用模板，未提供时使用题目根目录的 [solution_template.json](solution_template.json)。按模板填写决策。若含 `instance_sha256`，请填写当前实例文件的 SHA-256。提交前删除顶层 `template` 标记。
<!-- benchmark:standard-submission:end -->
