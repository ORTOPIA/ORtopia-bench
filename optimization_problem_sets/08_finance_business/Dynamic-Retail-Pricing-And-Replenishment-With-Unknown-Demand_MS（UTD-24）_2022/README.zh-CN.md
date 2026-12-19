# 零售商每期应定什么价、把库存补到多少？

[English](README.md) · **简体中文**

**P0465** · 金融与商业

跨领域研究：仓储、物流、供应链。

**论文原名：** Dynamic Pricing and Inventory Control with Fixed Ordering Cost and Incomplete Demand Information

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

零售商先根据现存库存与历史需求选择售价和补货目标，再面对当期需求。

图中数量仅为场景示意，不代表某个实例的求解结果。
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

零售商在每期需求揭晓前，依据期初库存和历次售价、补货与需求记录，决定本期售价和补货目标。一次订货即产生固定费用，剩余库存与欠交订单均结转到下期。零售商一边从需求记录中学习，一边权衡售价、订货频率和库存水平，使给定销售期内扣除订货、持有与欠交成本后的期望平均利润最大。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Chen, Boxiao; Simchi-Levi, David; Wang, Yining; Zhou, Yuan. (2022). Dynamic Pricing and Inventory Control with Fixed Ordering Cost and Incomplete Demand Information. Management Science, 68(8), 5684–5703. [DOI: 10.1287/mnsc.2021.4171](https://doi.org/10.1287/mnsc.2021.4171)

```bibtex
@article{P0465,
  author = {Chen, Boxiao and Simchi-Levi, David and Wang, Yining and Zhou, Yuan},
  title = {{Dynamic Pricing and Inventory Control with Fixed Ordering Cost and Incomplete Demand Information}},
  journal = {Management Science},
  year = {2022},
  volume = {68},
  number = {8},
  pages = {5684--5703},
  doi = {10.1287/mnsc.2021.4171},
  url = {https://doi.org/10.1287/mnsc.2021.4171}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/mnsc.2021.4171) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/mnsc.2021.4171) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/mnsc.2021.4171) · [论文 PDF](paper.pdf)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 200 × 100, 216 × 108, 240 × 120（全期离线经营基准）。

大实例依次有 1,000,000、1,000,100 和 1,000,200 个销售期。每期有两个变量和一条跨期库存约束；Gurobi 求解完整二次规划并报告最优。


十个样例的销售期为 100 至 1,024 期，采用均匀需求扰动。核验针对该样例族中达到离线基准的固定售价、双补货目标策略。论文学习算法首期缺少构造残差分布所需的历史观测，因此样例单独评估有完整定义的策略。

[完整模型说明与符号](problem_description/model_details_CN.md) · [有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

## 生成、求解与检查

在本题目录运行以下命令。使用 Gurobi 求解需要有效许可证。

```shell
python -m pip install "gurobipy>=13" numpy scipy
```

生成器将分级实例写入新目录 `new_inputs`。求解和检查示例使用随附的小规模实例 I001。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

<!-- benchmark:standard-submission:start -->
## 标准提交

本题的 10 个实例共用 [solution_template.json](solution_template.json)。复制模板，将所选实例文件原始字节的 SHA-256 填入 `instance_sha256`，在 `decisions` 中填写以下字段，删除顶层 `template` 标记，另存为 `my_solution.json`。

决策字段为 `policy`。

在 `policy` 中填写有理数常价 `price`、常规期订货目标 `ordinary_target` 和末期订货目标 `terminal_target`。

固定需求环境的最优基准采用常数价格和两个补货目标。本例的在线学习策略另行评价。

可使用上方本题检查器，或从仓库根目录调用 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
