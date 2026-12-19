# 幽灵厨房备餐排程与餐品配送规划问题

[English](README.md) · **简体中文**

**P0461** · 货运与配送调度

跨领域研究：工业生产、作业调度。

**论文原名：** The Restaurant Meal Delivery Problem with Ghost Kitchens

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

专属厨师根据已到订单备餐，共享车队在餐品完成后出发；备餐与配送协同安排，同时考虑新鲜度、车辆返回和送达延误。

图中数量仅为场景示意，不代表某个实例的求解结果。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 8 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 8 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 8 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 8 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 8 页](assets/mathematical_model_zh/page-05.svg)

![数学模型，第 6 页，共 8 页](assets/mathematical_model_zh/page-06.svg)

![数学模型，第 7 页，共 8 页](assets/mathematical_model_zh/page-07.svg)

![数学模型，第 8 页，共 8 页](assets/mathematical_model_zh/page-08.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

共享厨房为不同餐品配备专门厨师，做好的餐食由同一支车队配送。新订单陆续揭晓，调度员可调整尚未开始的备餐与送餐计划，同时必须保留已经开工的安排。车辆只能带走已做好的餐食，并须在保鲜时限内送达。调度员协调厨师开工、车次和发车时间，使历次计划调整带来的期望累计延误增量最小。
<!-- benchmark:scenario-summary:end -->


三例均在同一间厨房安排两名厨师和两辆送餐车。前两笔订单在第一期排餐时可见，后续订单的地址和菜品有多种可能。每个有正概率的订单历史均有专属的派车决策和车辆返回时间约束 A6。仅计各历史中每笔实际订单、每辆车和每个可派车时段，三例变量及约束分别至少为 1,122,448, 1,148,160, 1,174,000 个。相同时序、菜品和往返时间的晚到订单可以共用一份条件排餐方案。Gurobi 联合优化所有早期备餐承诺及条件方案，独立检查器恢复全部地址并用时钟动态规划复核最优值。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Neria, Gal; Hildebrandt, Florentin D.; Tzur, Michal; Ulmer, Marlin W. (2025). The Restaurant Meal Delivery Problem with Ghost Kitchens. Transportation Science, 59(2), 433–450. [DOI: 10.1287/trsc.2024.0510](https://doi.org/10.1287/trsc.2024.0510)

```bibtex
@article{P0461,
  author = {Neria, Gal and Hildebrandt, Florentin D. and Tzur, Michal and Ulmer, Marlin W.},
  title = {{The Restaurant Meal Delivery Problem with Ghost Kitchens}},
  journal = {Transportation Science},
  year = {2025},
  volume = {59},
  number = {2},
  pages = {433--450},
  doi = {10.1287/trsc.2024.0510},
  url = {https://doi.org/10.1287/trsc.2024.0510}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/trsc.2024.0510) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/trsc.2024.0510) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/trsc.2024.0510) · [论文 PDF](paper.pdf)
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

样例采用两名专职厨师、两辆车和单位备餐时间。订单按两波揭晓，历史构成深度为 2 至 4 的二叉树，第二期前结束接单。行程与保鲜参数使每份订单必须在备餐完成当期发车。

[完整模型说明与符号](problem_description/model_details_CN.md) · [有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

## 生成、求解与检查

在本题目录运行以下命令。使用 Python 3.10 或更高版本。使用 Gurobi 求解需要有效许可证。

```shell
python -m pip install gurobipy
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

决策字段为 `variables`。

可使用上方本题检查器，或从仓库根目录调用 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
