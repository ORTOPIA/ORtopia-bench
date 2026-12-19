# 固定线路与需求响应交通协调安排

[English](README.md) · **简体中文**

**P0123** · 公交与共享出行运营

**论文原名：** Integrated timetabling and vehicle scheduling of an intermodal urban transit network: A distributionally robust optimization approach

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0123 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0123 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

三个大实例使用一张两日全停时刻表和沿线 8 座接驳始发站，应对 52、53、54 种正概率客流情景。每种情景都记录乘客实际到达时刻和团体人数。同一起讫站、不同出发分钟的按需接驳可以接走原本搭乘下一列定班车的乘客。生成器仍按乘客到达顺序尝试插入班次，并重新核对车辆编组、到站客流、沿线库存和期望总成本。

交通运营商需要在同一走廊协调固定线路班次与点到点需求响应服务。需求明确前先确定共用时刻表和停站方案，再按实际情景调整车辆模块编组与直达行程。乘客组必须整体乘坐最早可用服务，车辆容量和中间站模块库存均有限，班次还需满足最小间隔。运营商希望综合减少乘客候车、乘车时间与不同编组服务的预期运营费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Xia, Dongyang; Ma, Jihui; Sharif Azadeh, Sh. (2024). Integrated timetabling and vehicle scheduling of an intermodal urban transit network: A distributionally robust optimization approach. Transportation Research Part C: Emerging Technologies, 162, Article 104610. [DOI: 10.1016/j.trc.2024.104610](https://doi.org/10.1016/j.trc.2024.104610)

```bibtex
@article{P0123,
  author = {Xia, Dongyang and Ma, Jihui and Sharif Azadeh, Sh.},
  title = {{Integrated timetabling and vehicle scheduling of an intermodal urban transit network: A distributionally robust optimization approach}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {162},
  pages = {104610},
  doi = {10.1016/j.trc.2024.104610},
  url = {https://doi.org/10.1016/j.trc.2024.104610}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2024.104610) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2024.104610)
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
