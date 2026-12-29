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

![数学模型，第 1 页，共 5 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 5 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 5 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 5 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 5 页](assets/mathematical_model_zh/page-05.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

居家护理机构每天决定是否接收新转介、何时首次上门，并安排一名常规护士的当天访问、转交待命护士的服务及加班。转介到达和患者所需总访问次数不确定，是否继续护理要在当前访问时才得知；已经接收的患者须服务至结束，后续访问按规定间隔安排。机构先校准不同排程和转介带来的近似长期费用，再依照首次访问期限、给定行程和工时要求选择每日安排，权衡拒收、转交、行程与加班费用及未来护理负担。
<!-- benchmark:scenario-summary:end -->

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
| [mathematical_model_CN.tex](mathematical_model_CN.tex) | 中文数学模型 |
| [generator.py](generator.py) | 实例生成入口 |
| [data_instances](data_instances) | 各档实例的输入文件 |
| [problem_description/with_symbols](problem_description/with_symbols) | 中英文有符号描述 |
| [problem_description/without_symbols](problem_description/without_symbols) | 中英文无符号描述 |
| [solver_code](solver_code) | 求解器及数学检查器 |

## 各档任务

用实例给定的相关性系数确定延续价值。在给定状态下，联合选择转介、访问排程、转交和路径，使即时成本与折现后的预期延续成本之和最小。

[带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [模型说明](problem_description/model_details_CN.md)

**来源版本说明：** 所附 PDF 为 2024 年 3 月 12 日预印本（arXiv:2403.11410v1，3 月 18 日提交）；本页引用为对应正式发表论文的书目信息。

## 生成、求解与检查

以下命令在本题目录运行。示例先求解小档 I001，再核验该解。求解需要有效的 Gurobi 许可证。

```shell
python -m pip install gurobipy numpy mpmath
python solver_code/solver.py --instance data_instances/small/I001/instance.json --time-limit 3600 --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

需要另外生成输入时，请保留仓库中的 `tools/generators/` 目录，运行 `python generator.py --scale small --seed 42 --out new_inputs`。

<!-- benchmark:standard-submission:start -->
## 提交格式

按所选实例的标识和维度填写[解的格式模板](solution_template.json)。
<!-- benchmark:standard-submission:end -->
