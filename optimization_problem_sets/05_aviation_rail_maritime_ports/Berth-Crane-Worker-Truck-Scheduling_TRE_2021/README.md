<a name="english"></a>

# Berthing Ships with Cranes, Workers, and Yard Trucks

[English](#english) · [简体中文](#chinese)

**P0206** · Aviation, Railways and Maritime Ports

**Source paper:** Berth and quay crane allocation and scheduling with worker performance variability and yard truck deployment in container terminals

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0206 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0206 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A container terminal jointly assigns vessel berthing positions and operating periods, crane locations, workers, and yard trucks. Workers differ in productivity and availability, and effective crane output is limited by both worker performance and truck support. The plan must prevent incompatible vessel occupancy, preserve crane order, complete the workloads of physical vessel bays, and respect crane, worker, and truck resources. The objective is to minimize the sum of vessel completion times by coordinating waterside handling with the supporting transport operation.
<!-- benchmark:scenario-summary:end -->


One quay schedules 1,000, 1,001 or 1,002 vessels. Each vessel can occupy any of the shared late shifts, with all other calls permuted into the remaining shifts. This gives 1,000,000, 1,002,001 and 1,004,004 selectable vessel–start indicators. Crane, labor and truck limits remain in force. The physical arrival of each vessel gives a lower bound on the sum of completion times.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Chargui, Kaoutar; Zouadi, Tarik; El Fallahi, Abdellah; Reghioui, Mohamed; Aouam, Tarik. (2021). Berth and quay crane allocation and scheduling with worker performance variability and yard truck deployment in container terminals. Transportation Research Part E: Logistics and Transportation Review, 154, Article 102449. [DOI: 10.1016/j.tre.2021.102449](https://doi.org/10.1016/j.tre.2021.102449)

```bibtex
@article{P0206,
  author = {Chargui, Kaoutar and Zouadi, Tarik and El Fallahi, Abdellah and Reghioui, Mohamed and Aouam, Tarik},
  title = {{Berth and quay crane allocation and scheduling with worker performance variability and yard truck deployment in container terminals}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2021},
  volume = {154},
  pages = {102449},
  doi = {10.1016/j.tre.2021.102449},
  url = {https://doi.org/10.1016/j.tre.2021.102449}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2021.102449) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2021.102449)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Single-file instance generation, solving and feasibility validation |
| [data_instances](data_instances/README.md) | Three small, four medium and three large instances with corresponding results |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

`generator.py` contains the instance construction, solver and feasibility validation code together with the required base data, and runs as a standalone file. Run `python generator.py --help` for scale, seed and output options. Install the third-party libraries used by the problem and configure a license for models using Gurobi.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 泊位岸桥人员与集卡协同

[English](#english) · [简体中文](#chinese)

**P0206** · 民航、铁路与海运港口

**论文原名：** Berth and quay crane allocation and scheduling with worker performance variability and yard truck deployment in container terminals

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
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

集装箱码头要联合安排船舶靠泊位置与作业时段、岸桥位置、工人指派和集卡配置。不同工人的生产率与可用情况不同，岸桥有效效率同时受工人能力和集卡保障限制。计划须避免船舶在岸线和时间上冲突，保持岸桥次序，满足各船物理舱位的装卸工作量，并遵守岸桥、工人及集卡资源限制。目标是缩短全部船舶完成时刻的总和，使岸边作业与水平运输协调推进。
<!-- benchmark:scenario-summary:end -->


同一泊位依次服务 1,000、1,001 或 1,002 艘到港船。每艘船均可使用全部到港之后的任一预留作业时隙，且其余船可按置换排入余下时隙。逐船计有 1,000,000、1,002,001、1,004,004 个真实可选的开工指示变量。求解器保留岸桥、工人和卡车处理能力，并以各船最早到港时刻给出全部完工时刻之和的下界。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Chargui, Kaoutar; Zouadi, Tarik; El Fallahi, Abdellah; Reghioui, Mohamed; Aouam, Tarik. (2021). Berth and quay crane allocation and scheduling with worker performance variability and yard truck deployment in container terminals. Transportation Research Part E: Logistics and Transportation Review, 154, Article 102449. [DOI: 10.1016/j.tre.2021.102449](https://doi.org/10.1016/j.tre.2021.102449)

```bibtex
@article{P0206,
  author = {Chargui, Kaoutar and Zouadi, Tarik and El Fallahi, Abdellah and Reghioui, Mohamed and Aouam, Tarik},
  title = {{Berth and quay crane allocation and scheduling with worker performance variability and yard truck deployment in container terminals}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2021},
  volume = {154},
  pages = {102449},
  doi = {10.1016/j.tre.2021.102449},
  url = {https://doi.org/10.1016/j.tre.2021.102449}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2021.102449) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2021.102449)
<!-- benchmark:paper-citation:end -->

| 文件或目录 | 内容 |
| --- | --- |
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 数学模型 |
| [generator.py](generator.py) | 单文件实例构造、求解与可行性校验 |
| [data_instances](data_instances/README.md#chinese) | 小规模 3 例、中规模 4 例、大规模 3 例及对应结果 |
| [problem_description/with_symbols](problem_description/with_symbols) | 有符号问题描述，中英文 |
| [problem_description/without_symbols](problem_description/without_symbols) | 无符号问题描述，中英文 |
| [solver_code](solver_code) | 求解器及可行性检查 |

`generator.py` 包含实例构造、求解、可行性校验代码及所需基础数据，可单独运行。运行 `python generator.py --help` 查看规模、随机种子及输出参数。请安装该题使用的第三方库，使用 Gurobi 的题目需配置许可证。


<!-- benchmark:standard-submission:start -->
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
