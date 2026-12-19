# 卡车与无人机启用、配送路径及等待时间规划问题

[English](README.md) · **简体中文**

**P0470** · 无人机

跨领域研究：仓储、物流、供应链。

**论文原名：** The multi-visit drone-assisted routing problem with soft time windows and stochastic truck travel times

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

卡车从配送中心出发并返回原处。无人机从卡车停靠点起飞，一趟访问多个客户后与卡车会合。路径和等待安排须考虑续航、随机道路车速与软时间窗罚金。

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

运营商从同一车场派出卡车与无人机配对送货。无人机可在一次飞行中连续服务多位客户，再到卡车后续停靠点会合。卡车速度随路况变化，双方可能需要相互等候。运营商预先决定出动车组、路线和客户分工，再按各路况情景安排服务时间，并在载重与续航限制内，使运营成本和平均时间窗罚金之和最小。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Meng, Shanshan; Li, Dong; Liu, Jiyin; Chen, Yanru. (2024). The multi-visit drone-assisted routing problem with soft time windows and stochastic truck travel times. Transportation Research Part B: Methodological, 190, 103101. [DOI: 10.1016/j.trb.2024.103101](https://doi.org/10.1016/j.trb.2024.103101)

```bibtex
@article{P0470,
  author = {Meng, Shanshan and Li, Dong and Liu, Jiyin and Chen, Yanru},
  title = {{The multi-visit drone-assisted routing problem with soft time windows and stochastic truck travel times}},
  journal = {Transportation Research Part B: Methodological},
  year = {2024},
  volume = {190},
  pages = {103101},
  doi = {10.1016/j.trb.2024.103101},
  url = {https://doi.org/10.1016/j.trb.2024.103101}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2024.103101) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2024.103101) · [Elsevier 期刊官网](https://linkinghub.elsevier.com/retrieve/pii/S019126152400225X) · [论文 PDF](paper.pdf)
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

模型对各情景分别核算提前或延迟服务及延迟回场的罚金，各约束采用实例给出的有限大常数。十个样例中，三个小规模算例有最优性结果，其余七个已验证可行，其中三个为限时求解所得、四个为重构方案。

[完整模型说明与符号](problem_description/model_details_CN.md) · [有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

## 生成、求解与检查

在本题目录运行以下命令。使用 Gurobi 求解需要有效许可证。

```shell
python -m pip install gurobipy numpy scipy
```

生成器将分级实例写入新目录 `new_inputs`。求解和检查示例使用随附的小规模实例 I001。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

一辆卡车与一架无人机共同执行首阶段路线。三例分别有 250,000、250,020、250,040 种可观测天气。在每种天气下均可分别选择卡车在四个客户站的等待时长。检查器以原模型矩阵逐情景复核时窗、同步和成本。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,000,000、1,000,080、1,000,160 个。

<!-- benchmark:standard-submission:start -->
## 标准提交

本题的 10 个实例共用 [solution_template.json](solution_template.json)。复制模板，将所选实例文件原始字节的 SHA-256 填入 `instance_sha256`，在 `decisions` 中填写以下字段，删除顶层 `template` 标记，另存为 `my_solution.json`。

决策字段为 `instance_id`、`objective_value`、`variables`。

- `variables` — `{"alpha": [], "bar_tau": [], "beta": [], "delta": [], "delta_minus": [], "delta_plus": [], "e": [], "gamma": [], "hat_tau": [], "hat_y": [], "lambda": [], "omega": [], "phi": [], "tau": [], "u": [], "w": [], "x": [], "y": [], "z": []}`

可使用上方本题检查器，或从仓库根目录调用 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
