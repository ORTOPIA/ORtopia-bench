# 航空公司旅程预订接受决策问题

[English](README.md) · **简体中文**

**P0446** · 民航、铁路与海运港口

跨领域研究：金融与商业。

**论文原名：** An Analysis of Bid-Price Controls for Network Revenue Management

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

航空公司在航班起飞前依次接收不同出行路线的订票请求，观察当次行程和票款后决定接受还是拒绝。一个行程可能同时占用多个航段，团体预订还可能需要多个座位；所有已接受订单都须由有限的航段座位容量支持。请求类型和票款具有随机性，后续请求不能提前获知，期间不考虑取消、未到场或超售。航空公司权衡立即获得票款与保留座位供后续请求使用，使整个订票期的预期总收入最大。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Talluri, Kalyan; van Ryzin, Garrett. (1998). An Analysis of Bid-Price Controls for Network Revenue Management. Management Science, 44(11-part-1), 1577–1593. [DOI: 10.1287/mnsc.44.11.1577](https://doi.org/10.1287/mnsc.44.11.1577)

```bibtex
@article{P0446,
  author = {Talluri, Kalyan and van Ryzin, Garrett},
  title = {{An Analysis of Bid-Price Controls for Network Revenue Management}},
  journal = {Management Science},
  year = {1998},
  volume = {44},
  number = {11-part-1},
  pages = {1577--1593},
  doi = {10.1287/mnsc.44.11.1577},
  url = {https://doi.org/10.1287/mnsc.44.11.1577}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/mnsc.44.11.1577) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/mnsc.44.11.1577) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/abs/10.1287/mnsc.44.11.1577)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 124 × 124, 124 × 124, 124 × 124。

采用完整适应性随机控制及精确 Bellman 刻画。数值族使用整数容量、互斥航程到达分支与连续均匀票价，票价期望精确积分；不把双向比较中的某个确定性或竞价近似替代为原控制问题。

上方完整模型保留来源限制说明。公开输入将数学数据与构造见证、生成过程审核元数据分离；参考结果保留实际求解状态与目标值。检查器重新计算模型约束和所提交的目标值，允许提交其他可行解，不凭状态标签判定全局最优性。

**来源版本说明：** 所附 PDF 为正式期刊版本。

## 生成、求解与检查

以下命令在本题目录运行。默认生成不调用优化器，只有显式指定 `--solve` 才求解。请安装随包源代码所需的依赖；使用 Gurobi 求解须安装 `gurobipy` 并配置有效许可证。

独立质量检查明确拒绝时，生成器会整批更换种子，最多尝试 8 次；清单记录 `requested_seed`、`effective_seed` 和拒绝原因，设置 `--max-generation-attempts 1` 可严格只用给定种子。全部选中实例通过验证后才写入公开输入。

可用以下命令统一安装本批运行依赖；使用 Gurobi 优化还需配置有效许可证。

```shell
python -m pip install gurobipy numpy scipy mpmath
```

```shell
python generator.py --output-dir generated --scale all --seed 20261117
python generator.py --output-dir generated_solved --scale small --seed 20261117 --solve
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
```

三个大实例各含一个连通航线网络，分别有 1,000,000、1,000,002、1,000,004 种行程。每种行程使用两个相邻的衔接航段，偶数编号的行程还共用一个枢纽航段。每个航段在两个销售期内只有一个座位。第一期接受一个报价，会影响第二期仍可销售的行程。每个行程的首期接受阈值均可独立设置。首例的 Gurobi 等价二次规划实际载入 2,000,001 个变量、1,000,001 条约束，精确动态规划独立核对最优收益。参赛者可提交不同阈值，验解器按报价分布和实际剩余座位重算其期望收益。

<!-- benchmark:standard-submission:start -->
## 标准提交

标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。测评端可使用本题检查器或 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
