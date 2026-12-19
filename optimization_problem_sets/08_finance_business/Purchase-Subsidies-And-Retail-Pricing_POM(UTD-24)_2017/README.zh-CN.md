# 产品采购补贴、销售定价与分销数量决策问题

[English](README.md) · **简体中文**

**P0441** · 金融与商业

跨领域研究：仓储、物流、供应链。

**论文原名：** The Effects of Subsidies on Increasing Consumption through For-Profit and Not-For-Profit Newsvendors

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

补贴提供方希望在有限预算内增加产品的实际消费量，先确定每件进货的补贴额，再由营利企业选择售价和投放市场的数量。需求随售价变化且具有不确定性，企业按全部投放数量获得补贴，包括最终未售出的产品，并以自身预期利润最大为目标。售价须处于给定范围，补贴总支出不能超过预算。补贴提供方预判企业的定价和备货反应，权衡增加供应与刺激销售的效果，使预期实际成交数量尽可能大。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Berenguer, Gemma; Feng, Qi; Shanthikumar, Jeyaveerasingam George; Xu, Lei. (2017). The Effects of Subsidies on Increasing Consumption through For‐Profit and Not‐For‐Profit Newsvendors. Production and Operations Management, 26(6), 1191–1206. [DOI: 10.1111/poms.12632](https://doi.org/10.1111/poms.12632)

```bibtex
@article{P0441,
  author = {Berenguer, Gemma and Feng, Qi and Shanthikumar, Jeyaveerasingam George and Xu, Lei},
  title = {{The Effects of Subsidies on Increasing Consumption through For‐Profit and Not‐For‐Profit Newsvendors}},
  journal = {Production and Operations Management},
  year = {2017},
  volume = {26},
  number = {6},
  pages = {1191--1206},
  doi = {10.1111/poms.12632},
  url = {https://doi.org/10.1111/poms.12632}
}
```

来源：[DOI / 出版页](https://doi.org/10.1111/poms.12632) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1111/poms.12632) · [journals.sagepub.com](https://journals.sagepub.com/doi/10.1111/poms.12632) · [onlinelibrary.wiley.com](https://onlinelibrary.wiley.com/doi/full/10.1111/poms.12632)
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

采用采购补贴下的完整企业最优响应与资助方消费目标。数值输入限定为支持上界随价格变化的连续均匀需求族，售价仍是内生决策；保留有限响应条件及全额补贴时的最小最优数量选择，不以固定价格或需求离散化替代原问题。

上方完整模型保留来源限制说明。公开输入将数学数据与构造见证、生成过程审核元数据分离；参考结果保留实际求解状态与目标值。检查器重新计算模型约束和所提交的目标值，允许提交其他可行解，不凭状态标签判定全局最优性。

**来源版本说明：** 所附 PDF 为 2016 年 8 月 21 日的同行评审稿；本页引用采用正式期刊的 2017 年卷期信息。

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

合同或补贴及零售商响应保留原题维数。大实例显式描述同一笔随机需求可能来自哪些潜在市场类型。领导者和零售商决策时均未观察到类型，各类型有相同的正先验概率。类型 i 以 1−bᵢ 的概率来自自身需求区间，其余从共同市场抽取。共同市场按 bₖ/Σb 选择区间 k，再在其内均匀抽样；不同类型的 bᵢ 在输入给定的两个端点之间递增。区间覆盖当前价格对应的完整需求支撑。其转移矩阵对称且每行和为一，因此在任意可行价格下，无条件需求恰为原来的连续均匀分布，原合同响应图和求解器仍然适用。随后构建一个稀疏原生模型，为每个类型求取条件实际销量，所有类型共享后备市场的期望值。模型逐类约束条件值，并把所有结果汇总为原合同的无条件值。验解器逐个区间积分，核对条件值、汇总结果和原零售商响应。输出保持原单位，整条条件结果向量使用小端双精度数及 deflate 编码。
