# 选择现有停靠点的卡车与无人机联合配送

[English](README.md) · **简体中文**

**P0085** · 无人机

仓储、物流、供应链。安排地面卡车的配送路径或停靠点，与无人机服务的客户和飞行任务衔接。

**论文原名：** Joint optimization of customer location clustering and drone-based routing for last-mile deliveries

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

配送运营商使用一辆载有无人机的卡车服务客户，需要从仓库和客户现有位置中选择停靠点，确定携带无人机数量、客户归属及卡车巡回路线。停靠点自身订单由卡车完成，其余客户由无人机往返配送，卡车必须等待回收。方案受停靠点数量、无人机数量和客户载荷对应飞行距离限制，每架无人机在一个停靠点至多执行一次任务，目标是降低设备与行驶飞行总费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Salama, Mohamed; Srinivas, Sharan. (2020). Joint optimization of customer location clustering and drone-based routing for last-mile deliveries. Transportation Research Part C: Emerging Technologies, 114, 620–642. [DOI: 10.1016/j.trc.2020.01.019](https://doi.org/10.1016/j.trc.2020.01.019)

```bibtex
@article{P0085,
  author = {Salama, Mohamed and Srinivas, Sharan},
  title = {{Joint optimization of customer location clustering and drone-based routing for last-mile deliveries}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2020},
  volume = {114},
  pages = {620--642},
  doi = {10.1016/j.trc.2020.01.019},
  url = {https://doi.org/10.1016/j.trc.2020.01.019}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2020.01.019) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2020.01.019)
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
