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

![数学模型，第 1 页，共 2 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 2 页](assets/mathematical_model_zh/page-02.svg)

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
| [mathematical_model_CN.tex](mathematical_model_CN.tex) | 中文数学模型 |
| [generator.py](generator.py) | 单文件实例构造、求解与校验 |
| [data_instances](data_instances) | 各档实例的输入文件 |
| [problem_description/with_symbols](problem_description/with_symbols) | 中英文有符号描述 |
| [problem_description/without_symbols](problem_description/without_symbols) | 中英文无符号描述 |
| [solver_code](solver_code) | 求解器、数学检查器及来源清单 |

## 各档任务

小中档核验统一售价、常规补货目标和末期补货目标。大档根据周期长度、分状态的价格、库存目标和需求阈值评价平均期望利润的下界。

[带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [模型说明](problem_description/model_details_CN.md)

## 生成、求解与检查

在本题目录运行以下命令。使用 Gurobi 求解需要有效许可证。

```shell
python -m pip install "gurobipy>=13" numpy scipy
```

生成器将分级实例写入新目录 `new_inputs`。求解和检查示例使用随附的小规模实例 I003。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I003/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I003/instance.json --solution my_solution.json
```

[大档策略](solver_code/large/H001/inventory41.py) · [求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](generator.py) · [数学校验器](feasibility_checker/archive/publication_check.py)

小中档按给出的售价、常规目标与末期目标复算期望平均利润，允许提交任意可行组合。

<!-- benchmark:standard-submission:start -->
## 提交格式

选择与实例对应的格式模板。

[小档 I003](solutions/small/I003/solution_template.json) · [中档 I003](solutions/medium/I003/solution_template.json) · [大档](solution_template.json)
<!-- benchmark:standard-submission:end -->
