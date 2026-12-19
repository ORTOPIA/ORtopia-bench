# 卡车与无人机协同多点取送货安排

[English](README.md) · **简体中文**

**P0041** · 无人机

仓储、物流、供应链。安排地面卡车的配送路径或停靠点，与无人机服务的客户和飞行任务衔接。

**论文原名：** The multi-visit drone routing problem for pickup and delivery services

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

配送运营方要协调卡车与随车无人机完成客户的取送货，决定哪些客户由卡车服务、哪些由无人机连续飞往多个地点服务，并安排发射、会合和换电。每位客户只能得到一次服务，部分客户只能由卡车访问。卡车和无人机都有载重限制，无人机能耗还随负载、飞行距离、服务与悬停时间变化。运营方需要同步两者的路线和时刻，在续航与交接要求下减少卡车里程、无人机能耗和组合车辆使用费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Meng, Shanshan; Guo, Xiuping; Li, Dong; Liu, Guoquan. (2023). The multi-visit drone routing problem for pickup and delivery services. Transportation Research Part E: Logistics and Transportation Review, 169, Article 102990. [DOI: 10.1016/j.tre.2022.102990](https://doi.org/10.1016/j.tre.2022.102990)

```bibtex
@article{P0041,
  author = {Meng, Shanshan and Guo, Xiuping and Li, Dong and Liu, Guoquan},
  title = {{The multi-visit drone routing problem for pickup and delivery services}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {169},
  pages = {102990},
  doi = {10.1016/j.tre.2022.102990},
  url = {https://doi.org/10.1016/j.tre.2022.102990}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2022.102990) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2022.102990)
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
