# 到达对象探测、接受与拒绝决策问题

[English](README.md) · **简体中文**

**P0458** · 通用优化与网络建模

**论文原名：** Online Allocation and Pricing: Constant Regret via Bellman Inequalities

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

每个对象到达时可直接接受、拒绝，或消耗探测额度揭示收益后再决定；接受额度与探测额度分别管理。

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

观察请求类型后，可以直接接受、拒绝，或消耗一个探测额度了解收益再决定。接受和探测分别扣减各自的额度。

<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Vera, Alberto; Banerjee, Siddhartha; Gurvich, Itai. (2021). Online Allocation and Pricing: Constant Regret via Bellman Inequalities. Operations Research, 69(3), 821–840. [DOI: 10.1287/opre.2020.2061](https://doi.org/10.1287/opre.2020.2061)

```bibtex
@article{P0458,
  author = {Vera, Alberto and Banerjee, Siddhartha and Gurvich, Itai},
  title = {{Online Allocation and Pricing: Constant Regret via Bellman Inequalities}},
  journal = {Operations Research},
  year = {2021},
  volume = {69},
  number = {3},
  pages = {821--840},
  doi = {10.1287/opre.2020.2061},
  url = {https://doi.org/10.1287/opre.2020.2061}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2020.2061) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2020.2061) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/opre.2020.2061) · [论文 PDF](paper.pdf)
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

小中档最大化在线策略的期望收益，所附轨迹用于记录该策略的实际行动。大档最小化给定公开序列时的条件期望收益上界，另行评价在线轨迹。

[带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [模型说明](problem_description/model_details_CN.md)

## 生成、求解与检查

在本题目录运行以下命令。小档和中档的解包含所有可达状态的在线策略和对应轨迹动作。检查器按输入分布复算策略期望收益。大档读取同一目录中的 `data.npz`，求条件期望上界并单独核验在线轨迹。

```shell
python -m pip install numpy scipy
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

需要另外生成输入时，请保留仓库中的 `tools/generators/` 目录，运行 `python generator.py --scale small --seed 42 --out new_inputs`。

<!-- benchmark:standard-submission:start -->
## 提交格式

选择与实例对应的格式模板。

[小档 I001](solutions/small/I001/solution_template.json) · [中档 I001](solutions/medium/I001/solution_template.json) · [大档](solution_template.json)
<!-- benchmark:standard-submission:end -->
