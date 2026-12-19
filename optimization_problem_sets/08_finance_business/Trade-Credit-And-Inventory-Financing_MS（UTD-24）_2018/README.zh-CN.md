# 供应商现金与赊购定价及零售商库存融资决策问题

[English](README.md) · **简体中文**

**P0440** · 金融与商业

跨领域研究：仓储、物流、供应链。

**论文原名：** Trade Credit, Risk Sharing, and Inventory Financing Portfolios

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

供应商先制定现款进货价和赊购价，资金有限的零售商再决定订货量，以及自有资金、银行借款和供应商赊账的组合。市场需求不确定，销售所得先偿还银行，再用于偿还供应商，违约回收还会发生损失。各项价格须符合给定边界，零售商从不同融资安排中选择使自身预期利润最高的方案。供应商据此权衡销售回款、生产成本和欠款回收风险，选择使自身预期利润最高的价格安排。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Yang, S. Alex; Birge, John R. (2018). Trade Credit, Risk Sharing, and Inventory Financing Portfolios. Management Science, 64(8), 3667–3689. [DOI: 10.1287/mnsc.2017.2799](https://doi.org/10.1287/mnsc.2017.2799)

```bibtex
@article{P0440,
  author = {Yang, S. Alex and Birge, John R.},
  title = {{Trade Credit, Risk Sharing, and Inventory Financing Portfolios}},
  journal = {Management Science},
  year = {2018},
  volume = {64},
  number = {8},
  pages = {3667--3689},
  doi = {10.1287/mnsc.2017.2799},
  url = {https://doi.org/10.1287/mnsc.2017.2799}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/mnsc.2017.2799) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/mnsc.2017.2799) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/abs/10.1287/mnsc.2017.2799)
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

采用完整合同设计问题（7），保留不融资、银行融资和赊购三种响应。数值输入为已说明的均匀需求族，响应图在该族内精确构造；不把阈值分析的必要条件替代为完整合同约束。原文记号与分支范围的差异保留在模型说明中。

上方完整模型保留来源限制说明。公开输入将数学数据与构造见证、生成过程审核元数据分离；参考结果保留实际求解状态与目标值。检查器重新计算模型约束和所提交的目标值，允许提交其他可行解，不凭状态标签判定全局最优性。

**来源版本说明：** 所附 PDF 为作者稿，正文标注 2017 年 2 月版本；本页引用采用 2018 年卷期信息（2017 年在线发表）。文章页码为 3667–3689，未沿用附稿封面的整期页码。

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

## 大实例 · 原需求分布的显式市场状态

合同或补贴及零售商响应保留原题维数。大实例显式描述同一笔随机需求可能来自哪些潜在市场类型。领导者和零售商决策时均未观察到类型，各类型有相同的正先验概率。类型 i 以 1−bᵢ 的概率来自自身需求区间，其余从共同市场抽取。共同市场按 bₖ/Σb 选择区间 k，再在其内均匀抽样；不同类型的 bᵢ 在输入给定的两个端点之间递增。区间覆盖当前价格对应的完整需求支撑。其转移矩阵对称且每行和为一，因此在任意可行价格下，无条件需求恰为原来的连续均匀分布，原合同响应图和求解器仍然适用。随后构建一个稀疏原生模型，为每个类型求取条件商业信用回收额，所有类型共享后备市场的期望值。模型逐类约束条件值，并把所有结果汇总为原合同的无条件值。验解器逐个区间积分，核对条件值、汇总结果和原零售商响应。输出保持原单位，整条条件结果向量使用小端双精度数及 deflate 编码。
