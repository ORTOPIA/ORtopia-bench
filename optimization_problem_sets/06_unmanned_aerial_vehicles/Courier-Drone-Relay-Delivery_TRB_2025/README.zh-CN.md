# 无人机与配送员接力的订单接收和运输安排

[English](README.md) · **简体中文**

**P0010** · 无人机

仓储、物流、供应链。选择接受的订单并安排快递员与无人机的接力交接。

**论文原名：** Column-and-row generation based exact algorithm for relay-based on-demand delivery systems

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0010 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0010 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

配送平台面对已经到达的一批订单，要决定接收哪些订单，并把取件配送员、站间无人机和末端配送员衔接起来。平台选择每单的取送站点与作业组合，为配送员安排顺序，并协调无人机起降与交接时刻。安排必须满足人员和无人机的可用时间、订单时限、配送员行驶预算及无人机剩余续航；配送员逐单完成作业，无人机本批次最多承担一次接力。目标是使接单收入扣除运输费用后的净收益最高。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

He, Xueting; Zhen, Lu. (2025). Column-and-row generation based exact algorithm for relay-based on-demand delivery systems. Transportation Research Part B: Methodological, 196, Article 103223. [DOI: 10.1016/j.trb.2025.103223](https://doi.org/10.1016/j.trb.2025.103223)

```bibtex
@article{P0010,
  author = {He, Xueting and Zhen, Lu},
  title = {{Column-and-row generation based exact algorithm for relay-based on-demand delivery systems}},
  journal = {Transportation Research Part B: Methodological},
  year = {2025},
  volume = {196},
  pages = {103223},
  doi = {10.1016/j.trb.2025.103223},
  url = {https://doi.org/10.1016/j.trb.2025.103223}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2025.103223) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2025.103223)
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

## 百万变量大实例

每一对取件和送件任务之间的路线由骑手选择。两名骑手可以交换送件任务，无人机仍运送各自包裹。 三个大实例分别有至少 1,050,804, 1,114,048, 1,179,780 个直接决策变量。

```bash
python generator.py --scale large --relay-wave --size 102 --seed 20260101 --time-limit 3600 --out generated/I001
```
