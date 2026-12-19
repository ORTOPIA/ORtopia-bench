# 用户分群广告资源分配与广告活动投放规划问题

[English](README.md) · **简体中文**

**P0454** · 金融与商业

**论文原名：** Integrated Ad Delivery Planning for Targeted Display Advertising

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 5 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 5 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 5 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 5 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 5 页](assets/mathematical_model_zh/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

在线广告发布商在一个规划期内，决定各用户分群的展示机会如何分配给保量合同和现货广告活动。每项活动只能使用其定向分群，同一分群的总分配不能超过可用份额。保量合同同时要求展示次数和预期触达的不同用户人数，现货活动则受到各自收入预算限制。各分群供给存在波动，发布商按照给定风险范围和触达近似进行保守评估，在满足调整后的展示量与触达要求时，提高现货广告收入的保守估计值。
<!-- benchmark:scenario-summary:end -->


8,000 份保量广告合同和 8 份竞价合同共享 128 个受众群。完整 ADP-2 模型有 3,090,057 个变量和 9,233,296 条约束。三例分别有 4、5、6 类相同条款，Gurobi 按条款合并求解。提交时可以为每一份合同单独指定投放。检查器逐合同、逐受众核对展示量、覆盖率和可用广告位。每例至少有 1,024,000 个直接决策变量。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Shen, Huaxiao; Li, Yanzhi; Chen, Youhua (Frank); Pan, Kai. (2021). Integrated Ad Delivery Planning for Targeted Display Advertising. Operations Research, 69(5), 1409–1429. [DOI: 10.1287/opre.2021.2136](https://doi.org/10.1287/opre.2021.2136)

```bibtex
@article{P0454,
  author = {Shen, Huaxiao and Li, Yanzhi and Chen, Youhua (Frank) and Pan, Kai},
  title = {{Integrated Ad Delivery Planning for Targeted Display Advertising}},
  journal = {Operations Research},
  year = {2021},
  volume = {69},
  number = {5},
  pages = {1409--1429},
  doi = {10.1287/opre.2021.2136},
  url = {https://doi.org/10.1287/opre.2021.2136}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2021.2136) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2021.2136) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/opre.2021.2136)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 190 × 396, 190 × 396, 190 × 396。

采用完整单期 ADP-2 线性规划（10）—（23）。投放量变换及分段触达鲁棒化各有明确适用范围，而收入和触达构造含下界近似；不能称其与原机会约束模型普遍精确等价。未提供的官方电子附录及原文自由变量范围保持披露。

上方完整模型保留来源限制说明。公开输入将数学数据与构造见证、生成过程审核元数据分离；参考结果保留实际求解状态与目标值。检查器重新计算模型约束和所提交的目标值，允许提交其他可行解，不凭状态标签判定全局最优性。

**来源版本说明：** 所附 PDF 明确标注为已接收的预发表稿；本页引用采用其注明的正式期刊书目信息。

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
