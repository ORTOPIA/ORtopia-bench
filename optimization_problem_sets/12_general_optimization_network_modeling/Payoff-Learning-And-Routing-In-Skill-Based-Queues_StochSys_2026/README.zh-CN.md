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

![数学模型，第 1 页，共 7 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 7 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 7 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 7 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 7 页](assets/mathematical_model_zh/page-05.svg)

![数学模型，第 6 页，共 7 页](assets/mathematical_model_zh/page-06.svg)

![数学模型，第 7 页，共 7 页](assets/mathematical_model_zh/page-07.svg)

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
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 完整所选模型及来源限制说明 |
| [generator.py](generator.py) | 单文件实例构造、求解与校验 |
| [data_instances/README.md](data_instances/README.md#chinese) | 小规模 3 例、中规模 4 例、大规模 3 例及对应结果 |
| [problem_description/with_symbols](problem_description/with_symbols) | 中英文有符号描述 |
| [problem_description/without_symbols](problem_description/without_symbols) | 中英文无符号描述 |
| [solver_code](solver_code) | 求解器、数学检查器及来源清单 |

## 所选模型与输入范围

十个样例采用规模为 2 至 4 的完全兼容、非退化网络。流量线性规划给出收益率上界，核验结合各条服务路径的极限流量，确认探索概率逐渐趋零的自适应先到先服务策略达到该上界。

[完整模型说明与符号](problem_description/model_details_CN.md) · [有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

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

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

<!-- benchmark:standard-submission:start -->
## 标准提交

本题的 10 个实例共用 [solution_template.json](solution_template.json)。复制模板，将所选实例文件原始字节的 SHA-256 填入 `instance_sha256`，在 `decisions` 中填写以下字段，删除顶层 `template` 标记，另存为 `my_solution.json`。

决策字段为 `policy`、`limiting_route_flows`。

将 `policy` 设为 `adaptive_fcfs_vanishing_exploration`。在 `limiting_route_flows` 中按行顺序填写每个相容客户类别与服务台组合的极限流量。

本题核验长期期望收益率、实现该收益率的自适应先到先服务策略及其极限流量。有限期运行轨迹单独记录。

可使用上方本题检查器，或从仓库根目录调用 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
