# 有限资源的动态估值与客户请求收益分配

[English](README.md) · **简体中文**

**P0448** · 金融与商业

**论文原名：** Dynamic Bid Prices in Revenue Management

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

收益管理运营者面对逐期随机到达的不同类别客户，评估有限资源在销售期内能够带来的收入。第一项决策为各期资源状态和可行接受方案分配概率份额，在资源数量的期望衔接下提高近似总收入。另一项独立决策估计每期的基础价值及每单位资源价值，要求估值覆盖当前收入与后续资源价值，并尽量压低初始估值。两种方式共同评估资源的收益潜力，接受方案须满足对应状态的容量要求，销售结束后的价值归零。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Adelman, Daniel. (2007). Dynamic Bid Prices in Revenue Management. Operations Research, 55(4), 647–661. [DOI: 10.1287/opre.1060.0368](https://doi.org/10.1287/opre.1060.0368)

```bibtex
@article{P0448,
  author = {Adelman, Daniel},
  title = {{Dynamic Bid Prices in Revenue Management}},
  journal = {Operations Research},
  year = {2007},
  volume = {55},
  number = {4},
  pages = {647--661},
  doi = {10.1287/opre.1060.0368},
  url = {https://doi.org/10.1287/opre.1060.0368}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.1060.0368) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.1060.0368) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/abs/10.1287/opre.1060.0368)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 1,361 × 102, 1,402 × 105, 1,443 × 108（完整订舱配额模型）。

采用完整规范化 P1 与配对 D1 两个线性规划，分别检查各自目标和约束。两者的原对偶关系不意味着仿射价值近似与原动态规划完全等价；不加入实验性单调性限制或额外竞价符号限制。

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

大实例以 50 万个订票时段扩展单个库存，两个请求类别竞争同一份资源。参考程序分别建立完整 P1 与 D1，两个优化共用 3600 秒。独立检查器重建各时段的状态质量，并检查每一种报价对应的对偶不等式。

<!-- benchmark:standard-submission:start -->
## 标准提交

标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。测评端可使用本题检查器或 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
