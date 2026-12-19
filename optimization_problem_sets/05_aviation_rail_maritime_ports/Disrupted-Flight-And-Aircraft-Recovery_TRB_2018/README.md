<a name="english"></a>

# Aircraft Route Recovery with Cancellations and Airport Capacity

[English](#english) · [简体中文](#chinese)

**P0046** · Aviation, Railways and Maritime Ports

**Source paper:** A column generation-based heuristic for aircraft recovery problem with airport capacity constraints and maintenance flexibility

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0046 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

After an operational disruption, an airline chooses recovery paths for available aircraft and decides which affected flights to cancel. Each flight must be operated once by a selected path or canceled, and each aircraft can receive at most one path. The chosen paths must jointly respect airport time-slot and resource capacities, aircraft ground-stay requirements, and maintenance-coverage limits. Timings and operational details are already included in the candidate paths. The airline seeks the lowest combined cost of its selected recovery assignments and flight cancellations.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Liang, Zhe; Xiao, Fan; Qian, Xiongwen; Zhou, Lei; Jin, Xianfei; Lu, Xuehua; Karichery, Sureshan. (2018). A column generation-based heuristic for aircraft recovery problem with airport capacity constraints and maintenance flexibility. Transportation Research Part B: Methodological, 113, 70–90. [DOI: 10.1016/j.trb.2018.05.007](https://doi.org/10.1016/j.trb.2018.05.007)

```bibtex
@article{P0046,
  author = {Liang, Zhe and Xiao, Fan and Qian, Xiongwen and Zhou, Lei and Jin, Xianfei and Lu, Xuehua and Karichery, Sureshan},
  title = {{A column generation-based heuristic for aircraft recovery problem with airport capacity constraints and maintenance flexibility}},
  journal = {Transportation Research Part B: Methodological},
  year = {2018},
  volume = {113},
  pages = {70--90},
  doi = {10.1016/j.trb.2018.05.007},
  url = {https://doi.org/10.1016/j.trb.2018.05.007}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2018.05.007) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2018.05.007)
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

# 机场容量限制下的飞机路径恢复与航班取消

[English](#english) · [简体中文](#chinese)

**P0046** · 民航、铁路与海运港口

**论文原名：** A column generation-based heuristic for aircraft recovery problem with airport capacity constraints and maintenance flexibility

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 1 页](assets/mathematical_model_zh/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

航班运行受扰动后，航空公司需要为可用飞机从已有候选路径中选择恢复方案，并决定哪些受影响航班取消。每个航班要么由一架飞机的选定路径执行，要么取消，不能重复执行；每架飞机最多采用一条路径。选定方案还要共同满足机场时隙等资源容量、飞机停场要求及维修覆盖限制。航空公司在给定路径和运行安排之间取舍，使路径调整支出与航班取消损失的合计尽可能低。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Liang, Zhe; Xiao, Fan; Qian, Xiongwen; Zhou, Lei; Jin, Xianfei; Lu, Xuehua; Karichery, Sureshan. (2018). A column generation-based heuristic for aircraft recovery problem with airport capacity constraints and maintenance flexibility. Transportation Research Part B: Methodological, 113, 70–90. [DOI: 10.1016/j.trb.2018.05.007](https://doi.org/10.1016/j.trb.2018.05.007)

```bibtex
@article{P0046,
  author = {Liang, Zhe and Xiao, Fan and Qian, Xiongwen and Zhou, Lei and Jin, Xianfei and Lu, Xuehua and Karichery, Sureshan},
  title = {{A column generation-based heuristic for aircraft recovery problem with airport capacity constraints and maintenance flexibility}},
  journal = {Transportation Research Part B: Methodological},
  year = {2018},
  volume = {113},
  pages = {70--90},
  doi = {10.1016/j.trb.2018.05.007},
  url = {https://doi.org/10.1016/j.trb.2018.05.007}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2018.05.007) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2018.05.007)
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
