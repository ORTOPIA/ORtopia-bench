# 零售商商品组合选择与顾客展示安排问题

[English](README.md) · **简体中文**

**P0469** · 金融与商业

**论文原名：** Robust Dynamic Assortment Optimization in the Presence of Outlier Customers

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

零售商从候选商品中选出容量允许的展示组合，再根据购买和放弃购买的记录调整选品。顾客类型无法预先辨认，累计遗憾按典型顾客的收益衡量。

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

零售商每轮从一组可相互替代的商品中挑选有限数量展示，顾客可以购买其中一件或不买。零售商知道单件收益，并通过以往的展示与购买记录了解普通顾客的偏好，但无法识别行为异常的顾客。零售商选择各轮商品组合，力求缩小相对于普通顾客最优组合的累计期望收益差距，异常顾客到达的轮次也按普通顾客的选择规律计入。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Chen, Xi; Krishnamurthy, Akshay; Wang, Yining. (2024). Robust Dynamic Assortment Optimization in the Presence of Outlier Customers. Operations Research, 72(3), 999–1015. [DOI: 10.1287/opre.2020.0281](https://doi.org/10.1287/opre.2020.0281)

```bibtex
@article{P0469,
  author = {Chen, Xi and Krishnamurthy, Akshay and Wang, Yining},
  title = {{Robust Dynamic Assortment Optimization in the Presence of Outlier Customers}},
  journal = {Operations Research},
  year = {2024},
  volume = {72},
  number = {3},
  pages = {999--1015},
  doi = {10.1287/opre.2020.0281},
  url = {https://doi.org/10.1287/opre.2020.0281}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2020.0281) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2020.0281) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/opre.2020.0281) · [论文 PDF](paper.pdf)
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

小中档在整个销售期使用一个固定商品组合。大档根据各商品的观测次数和置信参数，评价最坏情形累计遗憾的上界。

[带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [纯文字题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [模型说明](problem_description/model_details_CN.md)

## 生成、求解与检查

在本题目录运行以下命令。

```shell
python -m pip install numpy scipy
```

生成器将分级实例写入新目录 `new_inputs`。求解和检查示例使用随附的小规模实例 I003。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I003/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I003/instance.json --solution my_solution.json
```

[大档策略](solver_code/large/H001/worker.py) · [求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](generator.py) · [数学校验器](feasibility_checker/archive/publication_check.py)

小中档的公开检查器核验固定组合。复算遗憾时，评测方只为检查器设置 `ORTOPIA_P0469_ORACLE_DIR`，指向包含 `small/I003/design-oracle.npz` 和 `medium/I004/design-oracle.npz` 的私有根目录。也可用 `--oracle-file` 单独指定对应文件。

大档由评测方使用 `--official-dir` 指定登记实例和配套的私有数据文件，复算该策略的评分。

<!-- benchmark:standard-submission:start -->
## 提交格式

选择与实例对应的格式模板。

[小档 I003](solutions/small/I003/solution_template.json) · [中档 I004](solutions/medium/I004/solution_template.json) · [大档](solution_template.json)
<!-- benchmark:standard-submission:end -->
