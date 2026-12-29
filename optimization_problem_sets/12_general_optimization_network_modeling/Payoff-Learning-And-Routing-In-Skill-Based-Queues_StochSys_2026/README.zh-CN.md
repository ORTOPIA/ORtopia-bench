# 顾客路由、服务器分配与收益学习决策问题

[English](README.md) · **简体中文**

**P0468** · 通用优化与网络建模

**论文原名：** Learning Payoffs While Routing in Skill-Based Queues

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

路由员把等待顾客分配到兼容柜台。每次服务完成后才观察到该匹配的收益，并用这一反馈改进后续分流。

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

服务系统为不同类型的顾客匹配服务人员，只有完成服务后才能观察该组合产生的实际收益。仍在等待的顾客可以改派，已经开始的服务必须继续。调度员依据已完成服务的记录，在尝试未知组合与利用高收益组合之间作出选择，并满足人员兼容性、队列稳定性和工作负荷余量要求，使长期每单位时间的期望服务完成收益最大。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

van Kempen, Sanne; Sanders, Jaron; Sloothaak, Fiona; Wolf, Maarten G. (2026). Learning Payoffs While Routing in Skill-Based Queues. Stochastic Systems, 16(2), 140–164. [DOI: 10.1287/stsy.2024.0095](https://doi.org/10.1287/stsy.2024.0095)

```bibtex
@article{P0468,
  author = {van Kempen, Sanne and Sanders, Jaron and Sloothaak, Fiona and Wolf, Maarten G.},
  title = {{Learning Payoffs While Routing in Skill-Based Queues}},
  journal = {Stochastic Systems},
  year = {2026},
  volume = {16},
  number = {2},
  pages = {140--164},
  doi = {10.1287/stsy.2024.0095},
  url = {https://doi.org/10.1287/stsy.2024.0095}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/stsy.2024.0095) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/stsy.2024.0095) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/stsy.2024.0095) · [论文 PDF](paper.pdf)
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

小中档按长期流量评价收益率。大档按有限观测期内单位时间期望完工收益的下界评价。

[带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [模型说明](problem_description/model_details_CN.md)

## 生成、求解与检查

在本题目录运行以下命令。

```shell
python -m pip install numpy
```

生成器将分级实例写入新目录 `new_inputs`。求解和检查示例使用随附的小规模实例 I001。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

[大档策略](solver_code/large/H002/solve.py) · [求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](generator.py) · [数学校验器](feasibility_checker/archive/publication_check.py)

中档的容量和收益还原规则见[模型说明](problem_description/model_details_CN.md)。检查器核验长期流量，真实收益均值仅供评测。

大档由评测方使用 `--official-dir` 指定登记实例和配套的私有数据文件，复算该策略的评分。

<!-- benchmark:standard-submission:start -->
## 提交格式

选择与实例对应的格式模板。

[小档 I001](solutions/small/I001/solution_template.json) · [中档 I001](solutions/medium/I001/solution_template.json) · [大档](solution_template.json)
<!-- benchmark:standard-submission:end -->
