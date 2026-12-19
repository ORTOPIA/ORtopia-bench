<a name="english"></a>

# Truck and Drone Deployment, Delivery Routing, and Waiting-Time Planning Problem

[English](#english) · [简体中文](#chinese)

**P0470** · Unmanned Aerial Vehicles

Cross-domain research: Warehousing, Logistics and Supply Chains.

**Source paper:** The multi-visit drone-assisted routing problem with soft time windows and stochastic truck travel times

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

A truck leaves and returns to one depot. Its drone launches from a truck stop, serves multiple customers on one sortie, and rejoins the truck. Routing and waiting decisions account for endurance, uncertain truck speeds, and soft time-window penalties.

Counts in the illustration are schematic and do not represent a solved instance.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 6 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 6 pages](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3 of 6 pages](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4 of 6 pages](assets/mathematical_model/page-04.svg)

![Mathematical model, page 5 of 6 pages](assets/mathematical_model/page-05.svg)

![Mathematical model, page 6 of 6 pages](assets/mathematical_model/page-06.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An operator dispatches truck–drone pairs from a single depot. A drone can serve several customers on one flight and rejoin its truck at a later stop. Truck speeds depend on road conditions, so either vehicle may have to wait at a rendezvous. The operator chooses deployments, routes and customer assignments in advance, then schedules service in each traffic scenario. The objective is to minimize operating costs and average time-window penalties subject to payload and endurance limits.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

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

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2024.103101) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2024.103101) · [Elsevier publisher](https://linkinghub.elsevier.com/retrieve/pii/S019126152400225X) · [Paper PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Complete selected model and source qualifications |
| [generator.py](generator.py) | Standalone instance construction, solving and checking |
| [data_instances/README.en.md](data_instances/README.md) | Three small, four medium and three large instances, with results |
| [problem_description/with_symbols](problem_description/with_symbols) | Chinese and English symbolic descriptions |
| [problem_description/without_symbols](problem_description/without_symbols) | Chinese and English plain-language descriptions |
| [solver_code](solver_code) | Solver, mathematical checker and source manifest |

## Selected model and input scope

The model charges for early or late customer service and late depot returns in each scenario, using the finite large constant in the input. Three of the ten cases have optimality results. The other seven have verified feasible assignments, comprising three time-limited incumbents and four reconstructed assignments.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

## Generate, solve and check

Run the commands from this problem directory. Solving with Gurobi requires a valid license.

```shell
python -m pip install gurobipy numpy scipy
```

The generator writes graded inputs to a new directory, `new_inputs`. The solve and check examples use the supplied small instance I001.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

One truck and one drone share a first-stage delivery route. The cases have 250,000, 250,020 and 250,040 observable weather outcomes. Truck dwell at each of four customer stops can be chosen separately after the weather is observed. The checker replays the original time-window, synchronization and cost rows in every outcome. The direct decision counts for I001, I002 and I003 are at least 1,000,000, 1,000,080 and 1,000,160, respectively.

<!-- benchmark:standard-submission:start -->
## Standard submissions

All ten instances share [solution_template.json](solution_template.json). In a copy, set `instance_sha256` to the SHA-256 of the selected instance file’s raw bytes. Fill in the fields below under `decisions`, remove the top-level `template` marker, and save the file as `my_solution.json`.

Decision fields are `instance_id`, `objective_value`, `variables`.

- `variables` — `{"alpha": [], "bar_tau": [], "beta": [], "delta": [], "delta_minus": [], "delta_plus": [], "e": [], "gamma": [], "hat_tau": [], "hat_y": [], "lambda": [], "omega": [], "phi": [], "tau": [], "u": [], "w": [], "x": [], "y": [], "z": []}`

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 卡车与无人机启用、配送路径及等待时间规划问题

[English](#english) · [简体中文](#chinese)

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
