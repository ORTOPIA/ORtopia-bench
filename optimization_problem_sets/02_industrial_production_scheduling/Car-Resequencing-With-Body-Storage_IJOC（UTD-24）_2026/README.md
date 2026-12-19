<a name="english"></a>

# Production Sequencing, Storage-Lane Assignment and Assembly Coordination

[English](#english) · [简体中文](#chinese)

**P0020** · Industrial Production and Scheduling

**Source paper:** A Logic-Based Benders Decomposition for the Car Resequencing Problem with a Painted Body Storage

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0020 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0020 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A car manufacturer coordinates upstream production, storage-lane assignments for painted bodies, and the downstream assembly sequence within a shift. The plan must meet demand for every body, color, and configuration combination while limiting consecutive production of one color. Storage lanes have limited capacity and preserve first-in-first-out order, although cars from different lanes can be interleaved. Entries and exits may occur together and must agree with the assembly sequence. The manufacturer seeks fewer body and color changes upstream and smoother consumption of assembly options downstream.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Guo, Xinyi; Côté, Jean-François; Zhang, Canrong; Miao, Lixin. (2026). A Logic-Based Benders Decomposition for the Car Resequencing Problem with a Painted Body Storage. INFORMS Journal on Computing, 38(5), 1406–1421. [DOI: 10.1287/ijoc.2024.0904](https://doi.org/10.1287/ijoc.2024.0904)

```bibtex
@article{P0020,
  author = {Guo, Xinyi and C{\^{o}}t{\'{e}}, Jean-Fran{\c{c}}ois and Zhang, Canrong and Miao, Lixin},
  title = {{A Logic-Based Benders Decomposition for the Car Resequencing Problem with a Painted Body Storage}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  volume = {38},
  number = {5},
  pages = {1406--1421},
  doi = {10.1287/ijoc.2024.0904},
  url = {https://doi.org/10.1287/ijoc.2024.0904}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2024.0904) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2024.0904)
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

## Million-variable large instances

Each car can occupy a production slot. The two FIFO lanes share paint-change and release constraints. The three cases have at least 1,000,000, 1,008,016, 1,016,064 direct decision variables, respectively.

```bash
python generator.py --scale large --car-wave --size 1000 --seed 20260201 --time-limit 3600 --out generated/I001
```

---

<a name="chinese"></a>

# 涂装车身存储中的生产排序、车道分配与总装衔接

[English](#english) · [简体中文](#chinese)

**P0020** · 工业生产、作业调度

**论文原名：** A Logic-Based Benders Decomposition for the Car Resequencing Problem with a Painted Body Storage

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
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

汽车制造商要联合安排一个班次的上游生产顺序、涂装车身进入存储车道的分配，以及下游总装顺序。各车型、颜色和配置的需求必须完成，同色连续生产数量受到限制；存储车道容量有限，并且车道内部保持先入先出，但不同车道可以交错出车。进车与出车能够同时进行，需要与总装位置一致。制造商希望减少上游车身和颜色切换，同时让总装过程中各类选装件的消耗更加均匀。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Guo, Xinyi; Côté, Jean-François; Zhang, Canrong; Miao, Lixin. (2026). A Logic-Based Benders Decomposition for the Car Resequencing Problem with a Painted Body Storage. INFORMS Journal on Computing, 38(5), 1406–1421. [DOI: 10.1287/ijoc.2024.0904](https://doi.org/10.1287/ijoc.2024.0904)

```bibtex
@article{P0020,
  author = {Guo, Xinyi and C{\^{o}}t{\'{e}}, Jean-Fran{\c{c}}ois and Zhang, Canrong and Miao, Lixin},
  title = {{A Logic-Based Benders Decomposition for the Car Resequencing Problem with a Painted Body Storage}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  volume = {38},
  number = {5},
  pages = {1406--1421},
  doi = {10.1287/ijoc.2024.0904},
  url = {https://doi.org/10.1287/ijoc.2024.0904}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2024.0904) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2024.0904)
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

## 百万变量大实例

每辆车可以选择生产序列中的工位。两条 FIFO 缓冲线共同满足换色和释放条件。 三个大实例分别有至少 1,000,000, 1,008,016, 1,016,064 个直接决策变量。

```bash
python generator.py --scale large --car-wave --size 1000 --seed 20260201 --time-limit 3600 --out generated/I001
```
