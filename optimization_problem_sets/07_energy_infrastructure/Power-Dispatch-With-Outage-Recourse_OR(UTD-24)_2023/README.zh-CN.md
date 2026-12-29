# 单母线发电调度与单机故障响应

[English](README.md) · **简体中文**

**P0210** · 能源与基础设施

**论文原名：** A Surrogate-Based Asynchronous Decomposition Technique for Realistic Security-Constrained Optimal Power Flow Problems

<!-- benchmark:scenario-summary:start -->
调度员在一个时段内安排一组发电机的正常出力，并为给定清单中的每种单机停运分别制定响应方案。所有机组接入同一母线。每种故障只使清单中相应的一台机组停运。清单非空、无重复，各种故障等权。另有一台指定响应机组，不在停运清单内。

给定非负需求和各机组的非负容量。所有工况下出力均为连续量，介于零和各自容量之间。正常运行时，总出力必须等于需求。故障时，停运机组出力归零，响应机组在正常出力基础上加一个可正可负的连续调整量，其余机组出力不变。每种故障下，总出力加上该工况非负的连续缺供量必须等于同一需求。调整量和缺供量没有独立的额外上限。

各机组正常发电费用为该机组出力的平方乘二次系数，加出力乘线性系数。故障缺供费用以同样方式使用给定的公共缺供系数。二次系数均为正，线性系数均非负。按原系数直接计费。故障出力和调整量不另收费。请选择正常出力和各故障的调整量及缺供量，使正常发电总费用加上各故障缺供费用的算术平均值最低。
<!-- benchmark:scenario-summary:end -->

[题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [提交模板](solution_template.json) · [检查器](solver_code/check_feasibility.py)

## 实例与提交

| 档位 | 实例 | 机组数 | 故障数 | 需求 |
|---|---|---:|---:|---:|
| 小 | I001 | 3 | 1 | 2.1956 |
| 中 | I001 | 10,000 | 2 | 207.39759254455566 |
| 大 | H002 | 50,000 | 2,048 | 39,888.5625 |
| 实证 | P0210-ERCO-20250617-PEAK | 1,865 | 526 | 75,920 MW |

按机组顺序提交 `base`，按 `outages` 的输入顺序提交 `delta` 和 `shortage`。下标从零开始。

实证档使用 [EIA-860M 机组清单](https://www.eia.gov/electricity/data/eia860m/archive/xls/june_generator2025.xlsx) 和 [EIA-930 逐小时负荷](https://www.eia.gov/electricity/gridmonitor/sixMonthFiles/EIA930_BALANCE_2025_Jan_Jun.csv)。取 2025 年 6 月 ERCO 在运、夏季净容量为正的非电池机组，以及 6 月 17 日当日峰值负荷。以夏季净容量为出力上限，选最大天然气燃气轮机响应，其余容量不小于 100 MW 的机组逐台停运。费用曲线、可用容量假设、响应和故障清单是评测设定。

[生成器](generator.py)默认大档种子为 189303402。实证档重建需要将上述工作簿和压缩为 gzip 的负荷 CSV 分别命名为 `eia-june-2025-generator-inventory.xlsx` 与 `eia930-2025h1.csv.gz`，通过 `--source` 指定目录。求解器依赖 NumPy 和 Gurobi。

四档共用一个独立的求解脚本。也可将其作为 `tools/evaluate_solution.py --solver` 的参数使用。

```bash
python solver_code/solver.py --instance data_instances/large/H002/instance.json --output answer.json
python solver_code/check_feasibility.py --scale large --strict --solution answer.json
```

<!-- benchmark:compiled-math:start -->
## 数学模型

[LaTeX](mathematical_model_CN.tex)

![P0210 数学模型](assets/mathematical_model_zh/page-01.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Petra, Cosmin G.; Aravena, Ignacio. (2023). A Surrogate-Based Asynchronous Decomposition Technique for Realistic Security-Constrained Optimal Power Flow Problems. Operations Research, 71(6), 2015–2030. [DOI: 10.1287/opre.2022.0229](https://doi.org/10.1287/opre.2022.0229)

```bibtex
@article{P0210,
  author = {Petra, Cosmin G. and Aravena, Ignacio},
  title = {{A Surrogate-Based Asynchronous Decomposition Technique for Realistic Security-Constrained Optimal Power Flow Problems}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {2015--2030},
  doi = {10.1287/opre.2022.0229},
  url = {https://doi.org/10.1287/opre.2022.0229}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2022.0229) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2022.0229)
<!-- benchmark:paper-citation:end -->
