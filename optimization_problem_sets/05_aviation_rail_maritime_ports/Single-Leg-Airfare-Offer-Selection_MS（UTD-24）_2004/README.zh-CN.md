# 单一航段机票产品开放决策问题

[English](README.md) · **简体中文**

**P0447** · 民航、铁路与海运港口

跨领域研究：金融与商业。

**论文原名：** Revenue Management Under a General Discrete Choice Model of Consumer Behavior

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

航空公司为单一航段销售有限座位，各类票价产品的价格已经给定。公司根据剩余座位和距起飞的时间，决定当前开放哪些产品供顾客选择。顾客随机到达，可能在开放产品之间替代选择，也可能不购买；每笔购买占用一个座位，售罄后不再成交，销售结束后的余座没有价值。公司结合给定的顾客选择概率，权衡当前产品组合的成交收入和座位留待以后销售的价值，使销售期预期总收入尽可能高。
<!-- benchmark:scenario-summary:end -->


每例有 540 个座位和 2,160 个销售期。航空公司根据剩余座位与售票时间选择报价组合。求解器用精确的贝尔曼递推计算整张报价策略，检查器回放可达状态的转移与收益。每例至少有 1,020,870 个直接决策变量。

`python generator.py --scale large --output-dir generated --seed 20261117`

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Talluri, Kalyan; van Ryzin, Garrett. (2004). Revenue Management Under a General Discrete Choice Model of Consumer Behavior. Management Science, 50(1), 15–33. [DOI: 10.1287/mnsc.1030.0147](https://doi.org/10.1287/mnsc.1030.0147)

```bibtex
@article{P0447,
  author = {Talluri, Kalyan and van Ryzin, Garrett},
  title = {{Revenue Management Under a General Discrete Choice Model of Consumer Behavior}},
  journal = {Management Science},
  year = {2004},
  volume = {50},
  number = {1},
  pages = {15--33},
  doi = {10.1287/mnsc.1030.0147},
  url = {https://doi.org/10.1287/mnsc.1030.0147}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/mnsc.1030.0147) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/mnsc.1030.0147) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/abs/10.1287/mnsc.1030.0147)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 172 × 190, 172 × 190, 172 × 190。

采用一般顾客选择概率下的完整非支配集合动态规划，非支配集合从全部产品子集构造，不能任意删减或假定嵌套。原文未单独赋值的零时零库存角点及其处理范围保留说明，不额外施加正到达率假设。

上方完整模型保留来源限制说明。公开输入将数学数据与构造见证、生成过程审核元数据分离；参考结果保留实际求解状态与目标值。检查器重新计算模型约束和所提交的目标值，允许提交其他可行解，不凭状态标签判定全局最优性。

**来源版本说明：** 所附 PDF 为 2001 年 10 月 21 日作者稿；本页引用为 2004 年正式发表信息，模型仍依据所附版本。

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
