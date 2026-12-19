# 居家护理转介接收、访问排程、转交与护士路径决策问题

[English](README.md) · **简体中文**

**P0452** · 医疗

跨领域研究：仓储、物流、供应链。

**论文原名：** Dynamic Home Care Routing and Scheduling with Uncertain Number of Visits per Referral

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

居家护理机构每天决定是否接收新转介、何时首次上门，并安排一名常规护士的当天访问、转交待命护士的服务及加班。转介到达和患者所需总访问次数不确定，是否继续护理要在当前访问时才得知；已经接收的患者须服务至结束，后续访问按规定间隔安排。机构先校准不同排程和转介带来的近似长期费用，再依照首次访问期限、给定行程和工时要求选择每日安排，权衡拒收、转交、行程与加班费用及未来护理负担。
<!-- benchmark:scenario-summary:end -->


大实例把状态容量参数提高到 7，完整 D-ALP 阶段有 2,052,000 个变量和 2,052,006 条约束。原求解器先求 D-ALP，再求当天的贪心决策。结果文件中的目标值对应第二步。

`python generator.py --scale large --output-dir generated --seed 20260727`

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Khorasanian, Danial; Patrick, Jonathan; Sauré, Antoine. (2024). Dynamic Home Care Routing and Scheduling with Uncertain Number of Visits per Referral. Transportation Science, 58(4), 841–859. [DOI: 10.1287/trsc.2023.0120](https://doi.org/10.1287/trsc.2023.0120)

```bibtex
@article{P0452,
  author = {Khorasanian, Danial and Patrick, Jonathan and Saur{\'{e}}, Antoine},
  title = {{Dynamic Home Care Routing and Scheduling with Uncertain Number of Visits per Referral}},
  journal = {Transportation Science},
  year = {2024},
  volume = {58},
  number = {4},
  pages = {841--859},
  doi = {10.1287/trsc.2023.0120},
  url = {https://doi.org/10.1287/trsc.2023.0120}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/trsc.2023.0120) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/trsc.2023.0120) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/trsc.2023.0120)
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

采用完整 D-ALP 后接利用其最优对偶价格的日常贪心优化；这是折扣无限期价值的仿射近似，不是精确动态规划。保留全部排程患者特征与动作约束，并披露状态权重、调参端点及后续展开式边界索引的来源限制。

上方完整模型保留来源限制说明。公开输入将数学数据与构造见证、生成过程审核元数据分离；参考结果保留实际求解状态与目标值。检查器重新计算模型约束和所提交的目标值，允许提交其他可行解，不凭状态标签判定全局最优性。

**来源版本说明：** 所附 PDF 为 2024 年 3 月 12 日预印本（arXiv:2403.11410v1，3 月 18 日提交）；本页引用为对应正式发表论文的书目信息。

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
