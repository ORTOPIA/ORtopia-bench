# 救灾仓库开设、物资预置与灾后响应安排问题

[English](README.md) · **简体中文**

**P0464** · 应急响应

跨领域研究：仓储、物流、供应链。

**论文原名：** Stochastic optimization models for location and inventory prepositioning of disaster relief supplies

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

灾前选择仓库并预置物资，灾后依可用库存和道路容量安排采购与配送，未满足需求计入成本。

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

救援机构在灾前选择开放哪些仓库、各处预置多少物资。灾情揭晓后，机构根据实际需求、完好库存、可采购数量和道路通行能力，安排应急采购与调运，核算剩余库存和未满足需求。灾前只能掌握这些不确定量的取值范围与均值，机构据此选择预置方案，使准备成本与最坏分布下的期望救援成本之和最小。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Shehadeh, Karmel S.; Tucker, Emily L. (2022). Stochastic optimization models for location and inventory prepositioning of disaster relief supplies. Transportation Research Part C: Emerging Technologies, 144, 103871. [DOI: 10.1016/j.trc.2022.103871](https://doi.org/10.1016/j.trc.2022.103871)

```bibtex
@article{P0464,
  author = {Shehadeh, Karmel S. and Tucker, Emily L.},
  title = {{Stochastic optimization models for location and inventory prepositioning of disaster relief supplies}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2022},
  volume = {144},
  pages = {103871},
  doi = {10.1016/j.trc.2022.103871},
  url = {https://doi.org/10.1016/j.trc.2022.103871}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2022.103871) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2022.103871) · [Elsevier 期刊官网](https://linkinghub.elsevier.com/retrieve/pii/S0968090X22002856) · [论文 PDF](paper.pdf)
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

样例采用两阶段分布鲁棒模型，计算第二阶段成本时须覆盖完整的最坏情形。十个参考方案均按原仓储容量和成本系数核验，其目标值与经舍入修正的全局下界相差不超过 0.000001。

[完整模型说明与符号](problem_description/model_details_CN.md) · [有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

## 生成、求解与检查

在本题目录运行以下命令。使用 Gurobi 求解需要有效许可证。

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

一座候选救灾仓库内，各类物资的采购量分别可选，共享总库容和同一场灾害。求解器以两个满足边际矩的联合情形求主问题，再分离最坏灾害及库存损毁情形。原模型的可行库存和上下界分别核对。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,000,020、1,000,040、1,000,060 个。

<!-- benchmark:standard-submission:start -->
## 标准提交

本题的 10 个实例共用 [solution_template.json](solution_template.json)。复制模板，将所选实例文件原始字节的 SHA-256 填入 `instance_sha256`，在 `decisions` 中填写以下字段，删除顶层 `template` 标记，另存为 `my_solution.json`。

决策字段为 `instance_id`、`objective_value`、`variables`。

可使用上方本题检查器，或从仓库根目录调用 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
