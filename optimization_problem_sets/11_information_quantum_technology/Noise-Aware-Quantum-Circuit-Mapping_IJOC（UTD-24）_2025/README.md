<a name="english"></a>

# Placing Quantum Bits While Accounting for Noise

[English](#english) · [简体中文](#chinese)

**P0049** · Information and Quantum Technology

**Source paper:** Optimized Noise Suppression for Quantum Circuits

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0049 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0049 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A quantum computing operator assigns the logical qubits of a layered circuit to physical hardware and chooses directed connections for two-qubit gates. Each hardware qubit can host at most one logical qubit, and every layer uses the same set of physical qubits. Gate endpoints must match the assigned positions and the direction of a real hardware connection. Noise varies across qubits and connections, while nearby occupied qubits can suffer crosstalk. Using the supplied measurements, the operator balances movement distance between layers against gate, readout, and crosstalk noise to reduce the combined cost.
<!-- benchmark:scenario-summary:end -->


A single circuit spans 62,500, 62,501 or 62,502 consecutive layers. Each of four logical qubits can use at least four physical sites on each layer, giving 1,000,000, 1,000,016 and 1,000,032 selectable placement variables. A 120-state dynamic program optimizes gate noise, spectator effects and migration across the full circuit. Gurobi checks the original model on blocks with fixed globally optimized endpoints. The checker verifies placements, gates, migration costs and occupied hardware throughout.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Wagner, Friedrich; Egger, Daniel J.; Liers, Frauke. (2025). Optimized Noise Suppression for Quantum Circuits. INFORMS Journal on Computing, 37(1), 22–41. [DOI: 10.1287/ijoc.2024.0551](https://doi.org/10.1287/ijoc.2024.0551)

```bibtex
@article{P0049,
  author = {Wagner, Friedrich and Egger, Daniel J. and Liers, Frauke},
  title = {{Optimized Noise Suppression for Quantum Circuits}},
  journal = {INFORMS Journal on Computing},
  year = {2025},
  volume = {37},
  number = {1},
  pages = {22--41},
  doi = {10.1287/ijoc.2024.0551},
  url = {https://doi.org/10.1287/ijoc.2024.0551}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2024.0551) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2024.0551)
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

# 考虑噪声与串扰的量子位逐层布局

[English](#english) · [简体中文](#chinese)

**P0049** · 信息与量子技术

**论文原名：** Optimized Noise Suppression for Quantum Circuits

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0049 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0049 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

量子计算运营方要把一段分层量子电路安排到实际硬件上，决定各层逻辑量子位的位置以及双量子位门使用的有向连接。每个硬件位同时最多承载一个逻辑位，各层始终使用同一组硬件位，门操作的两个端点必须相邻且方向匹配。不同位置和连接的噪声水平不同，附近被占用的量子位还可能受到串扰。运营方依据给定测量数据，在层间位置移动距离与门噪声、读出噪声及串扰损失之间权衡，降低综合代价。
<!-- benchmark:scenario-summary:end -->


同一条量子电路连续运行 62,500、62,501、62,502 层。每个逻辑比特在每层至少有四个可用物理位置，对应 1,000,000、1,000,016、1,000,032 个可选放置变量。120 状态动态规划在全电路上计入门噪声、旁观比特和跨层迁移，随后 Gurobi 按已确定的区间端点核对原始模型。检查器逐层复核全部放置、门、迁移、硬件占用和目标。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Wagner, Friedrich; Egger, Daniel J.; Liers, Frauke. (2025). Optimized Noise Suppression for Quantum Circuits. INFORMS Journal on Computing, 37(1), 22–41. [DOI: 10.1287/ijoc.2024.0551](https://doi.org/10.1287/ijoc.2024.0551)

```bibtex
@article{P0049,
  author = {Wagner, Friedrich and Egger, Daniel J. and Liers, Frauke},
  title = {{Optimized Noise Suppression for Quantum Circuits}},
  journal = {INFORMS Journal on Computing},
  year = {2025},
  volume = {37},
  number = {1},
  pages = {22--41},
  doi = {10.1287/ijoc.2024.0551},
  url = {https://doi.org/10.1287/ijoc.2024.0551}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2024.0551) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2024.0551)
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
