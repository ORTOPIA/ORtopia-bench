# 混合车流中网联自动驾驶车辆加速度与车间距规划问题

[English](README.md) · **简体中文**

**P0442** · 道路规划与车辆控制

**论文原名：** Distributed data-driven predictive control for cooperatively smoothing mixed traffic flow

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 6 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 6 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 6 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 6 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 6 页](assets/mathematical_model_zh/page-05.svg)

![数学模型，第 6 页，共 6 页](assets/mathematical_model_zh/page-06.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

交通控制方协调混合车流中的联网自动驾驶车辆，使其与人工驾驶车辆共同跟随前车行驶。控制方利用已记录的局部行驶数据和当前观测，为接下来一段时间安排加速度和跟车间距，并使相邻车辆之间共享的速度预测保持一致。车辆加速度和实际间距须符合给定上下限。目标是在当前预测时段内减少速度、间距偏离及加速控制投入，同时兼顾预测对含噪观测数据的贴合程度。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Wang, Jiawei; Lian, Yingzhao; Jiang, Yuning; Xu, Qing; Li, Keqiang; Jones, Colin N. (2023). Distributed data-driven predictive control for cooperatively smoothing mixed traffic flow. Transportation Research Part C: Emerging Technologies, 155, Article 104274. [DOI: 10.1016/j.trc.2023.104274](https://doi.org/10.1016/j.trc.2023.104274)

```bibtex
@article{P0442,
  author = {Wang, Jiawei and Lian, Yingzhao and Jiang, Yuning and Xu, Qing and Li, Keqiang and Jones, Colin N.},
  title = {{Distributed data-driven predictive control for cooperatively smoothing mixed traffic flow}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2023},
  volume = {155},
  pages = {104274},
  doi = {10.1016/j.trc.2023.104274},
  url = {https://doi.org/10.1016/j.trc.2023.104274}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2023.104274) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2023.104274) · [www.sciencedirect.com](https://www.sciencedirect.com/science/article/pii/S0968090X23002632)
<!-- benchmark:paper-citation:end -->


| 文件或目录 | 内容 |
| --- | --- |
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 完整所选模型及来源限制说明 |
| [generator.py](generator.py) | 单文件实例构造、求解与校验 |
| [data_instances/README.md](data_instances/README.md#chinese) | 小规模 3 例、中规模 4 例、大规模 3 例及对应结果 |
| [problem_description/with_symbols](problem_description/with_symbols) | 中英文有符号描述 |
| [problem_description/without_symbols](problem_description/without_symbols) | 中英文无符号描述 |
| [solver_code](solver_code) | 求解器、数学检查器及来源清单 |

## 所选模型与输入范围

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 120 × 102, 120 × 102, 120 × 102。

采用完整分解式（50），包含所有复制变量、继承的仿射域、邻居耦合和输入/间距边界。目标使用已明确选择的作者实现所支持的速度权重与完整时域展开；印刷成本式的维度问题与未提供的外部证明保持披露，不声称与有误印刷式逐字等同。

上方完整模型保留来源限制说明。公开输入将数学数据与构造见证、生成过程审核元数据分离；参考结果保留实际求解状态与目标值。检查器重新计算模型约束和所提交的目标值，允许提交其他可行解，不凭状态标签判定全局最优性。

**来源版本说明：** 所附 PDF 为 arXiv:2210.13171v2（2023 年 4 月 28 日）预印本；本页引用为对应正式发表论文的书目信息，模型范围仍以本题所附来源及已披露说明为准。

## 生成、求解与检查

以下命令在本题目录运行。默认生成不调用优化器，只有显式指定 `--solve` 才求解。请安装随包源代码所需的依赖；使用 Gurobi 求解须安装 `gurobipy` 并配置有效许可证。

独立质量检查明确拒绝时，生成器会整批更换种子，最多尝试 8 次；清单记录 `requested_seed`、`effective_seed` 和拒绝原因，设置 `--max-generation-attempts 1` 可严格只用给定种子。全部选中实例通过验证后才写入公开输入。

可用以下命令统一安装本批运行依赖；使用 Gurobi 优化还需配置有效许可证。

```shell
python -m pip install gurobipy numpy mpmath
```

```shell
python generator.py --output-dir generated --scale all --seed 20261117
python generator.py --output-dir generated_solved --scale small --seed 20261117 --solve
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
```

<!-- benchmark:standard-submission:start -->
## 标准提交

标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。测评端可使用本题检查器或 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
