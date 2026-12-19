<a name="english"></a>

# Multiclass Queue Share Allocation and Congestion Control Problem

[English](#english) · [简体中文](#chinese)

**P0467** · General Optimization and Network Modeling

**Source paper:** Optimal Control of Markov-Modulated Multiclass Many-Server Queues

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Shared servers receive multiple customer classes, and some customers abandon the queue while waiting. The controller chooses the class shares of the waiting queue using observed information to reduce long-run average congestion cost.

Counts in the illustration are schematic and do not represent a solved instance.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 3 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 3 pages](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3 of 3 pages](assets/mathematical_model/page-03.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A common random environment changes arrival, service and abandonment rates across customer classes. When the system is congested, the controller uses observed history to allocate the waiting queue among classes, with nonnegative shares that sum to one. A continuous-time diffusion describes the queues in heavy traffic. The controller minimizes the expected long-run average congestion cost, measured by a power of the Euclidean norm of the class queue lengths.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Arapostathis, Ari; Das, Anirban; Pang, Guodong; Zheng, Yi. (2019). Optimal Control of Markov-Modulated Multiclass Many-Server Queues. Stochastic Systems, 9(2), 155–181. [DOI: 10.1287/stsy.2019.0029](https://doi.org/10.1287/stsy.2019.0029)

```bibtex
@article{P0467,
  author = {Arapostathis, Ari and Das, Anirban and Pang, Guodong and Zheng, Yi},
  title = {{Optimal Control of Markov-Modulated Multiclass Many-Server Queues}},
  journal = {Stochastic Systems},
  year = {2019},
  volume = {9},
  number = {2},
  pages = {155--181},
  doi = {10.1287/stsy.2019.0029},
  url = {https://doi.org/10.1287/stsy.2019.0029}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/stsy.2019.0029) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/stsy.2019.0029) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/stsy.2019.0029) · [Paper PDF](paper.pdf)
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

In the instances, all classes have the same stationary-average service rate and the same stationary-average abandonment rate. The workload distribution and minimum Euclidean norm then certify a constant queue-share policy. History-dependent policies require separate checks of admissibility and attainment.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

## Generate, solve and check

Run the commands from this problem directory.

The generator writes graded inputs to a new directory, `new_inputs`. The solve and check examples use the supplied small instance I001.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

Each large instance controls a single system of queue classes sharing one allocation simplex. For a constant allocation, each class's mean queue equals its share times the stationary mean positive workload. The solver uses one queue mean and one centered in-service mean per class. Stationary flow balance links them and all classes share a single total in-service mean. Minimizing the sum of squared mean queues gives the same allocation as the exact workload integral. The pointwise simplex bound in the original diffusion covers state-dependent policies as well.

For large inputs, submit any feasible constant allocation as a list of rational shares or as compressed unsigned integer numerators with a common denominator, as in the reference solution. The checker recomputes the average cost for that allocation and verifies optimality if claimed.

<!-- benchmark:standard-submission:start -->
## Standard submissions

All ten instances share [solution_template.json](solution_template.json). In a copy, set `instance_sha256` to the SHA-256 of the selected instance file’s raw bytes. Fill in the fields below under `decisions`, remove the top-level `template` marker, and save the file as `my_solution.json`.

Decision fields are `U`.

- `U` — `{"kind": "constant", "u_exact": "One rational class share per component."}`

For common stationary-average service and abandonment rates, the checker certifies a constant simplex policy by the workload law and the minimum Euclidean norm. A history-dependent policy can require a separate admissibility and equality proof.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 多类别排队系统的队列份额分配与拥堵控制问题

[English](#english) · [简体中文](#chinese)

**P0467** · 通用优化与网络建模

**论文原名：** Optimal Control of Markov-Modulated Multiclass Many-Server Queues

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

共享服务台接待多类顾客，部分顾客在等待中离开。调度者根据已观察的信息选择各类在等待队列中的份额，以降低长期平均拥堵成本。

图中数量仅为场景示意，不代表某个实例的求解结果。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 3 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 3 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 3 页](assets/mathematical_model_zh/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

同一随机环境会同时改变各类顾客的到达、服务与弃队速率。系统拥挤时，管理者根据已观察到的历史，动态决定各类顾客在等待队列中所占的份额，各份额非负且总和为一。模型用连续时间扩散过程描述重负荷下的队列变化，以各类队长组成的向量衡量拥堵，使无限时域内的期望平均拥堵成本最小。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Arapostathis, Ari; Das, Anirban; Pang, Guodong; Zheng, Yi. (2019). Optimal Control of Markov-Modulated Multiclass Many-Server Queues. Stochastic Systems, 9(2), 155–181. [DOI: 10.1287/stsy.2019.0029](https://doi.org/10.1287/stsy.2019.0029)

```bibtex
@article{P0467,
  author = {Arapostathis, Ari and Das, Anirban and Pang, Guodong and Zheng, Yi},
  title = {{Optimal Control of Markov-Modulated Multiclass Many-Server Queues}},
  journal = {Stochastic Systems},
  year = {2019},
  volume = {9},
  number = {2},
  pages = {155--181},
  doi = {10.1287/stsy.2019.0029},
  url = {https://doi.org/10.1287/stsy.2019.0029}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/stsy.2019.0029) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/stsy.2019.0029) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/stsy.2019.0029) · [论文 PDF](paper.pdf)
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

样例限定各类别经环境平稳分布平均后的服务率相同，弃队率也相同。该条件下可由总工作量的分布和队列向量的最小欧氏范数验证固定份额策略。一般依赖历史的策略需分别验证可容许性及是否达到该值。

[完整模型说明与符号](problem_description/model_details_CN.md) · [有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

在三个大实例中，决策是同一组队列共用的服务份额。每个类别有一个可调份额，所有份额之和为 1。给定常数策略，平均排队量等于总正工作量的均值乘以该份额。求解器以各类平均排队量与中心化在服量建立稳态流量平衡，并在同一条总在服约束下最小化排队量平方和。这个二次模型和原工作量积分有相同的最优份额。原扩散模型的逐时刻单纯形下界也覆盖随状态变化的策略。

大实例可以提交任意可行常数份额，按类别给出有理数列表，或使用参考解的压缩无符号整数分子与公共分母。若填写目标值，检查器按提交的份额重新计算平均成本。若声明最优，还会检查最优条件。

## 生成、求解与检查

在本题目录运行以下命令。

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

决策字段为 `U`。

在 `U` 中填写 `kind` 为 `constant`，并在 `u_exact` 中按类别顺序填写各分量的有理数份额。

对平均服务率和弃队率满足给定条件的实例，校验器以工作量分布和单位单纯形上的最小范数证明常数策略最优。

可使用上方本题检查器，或从仓库根目录调用 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
