<a name="english"></a>

# Real-Time Ride-Hailing Recommendations with Unrevealed Passenger Patience

[English](#english) · [简体中文](#chinese)

**P0019** · Public Transit and Shared Mobility

**Source paper:** Dynamic Matching for Real-time Ridesharing

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0019 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0019 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A ride-hailing platform must recommend an available driver type whenever a passenger arrives, or make no recommendation. Drivers and passengers arrive unpredictably, idle drivers may leave, and a passenger's tolerance for pickup delay is not yet known when the recommendation is made. A match succeeds only if that tolerance covers the pickup time. Decisions can use current availability and previously observed arrivals, matches, and patience information, but not future events. The aim is to increase the weighted number of successful matches on each realized operating history.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Özkan, Erhun; Ward, Amy R. (2020). Dynamic Matching for Real-Time Ride Sharing. Stochastic Systems, 10(1), 29–70. [DOI: 10.1287/stsy.2019.0037](https://doi.org/10.1287/stsy.2019.0037)

```bibtex
@article{P0019,
  author = {{\"{O}}zkan, Erhun and Ward, Amy R.},
  title = {{Dynamic Matching for Real-Time Ride Sharing}},
  journal = {Stochastic Systems},
  year = {2020},
  volume = {10},
  number = {1},
  pages = {29--70},
  doi = {10.1287/stsy.2019.0037},
  url = {https://doi.org/10.1287/stsy.2019.0037}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/stsy.2019.0037) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/stsy.2019.0037) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/stsy.2019.0037) · [INFORMS publisher](https://pubsonline.informs.org/toc/stsy/10/1) · [voices.uchicago.edu](https://voices.uchicago.edu/amyward/publications/) · [www.lib.uchicago.edu](https://www.lib.uchicago.edu/research/help/bibliographies/busfac/Ward/)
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

# 乘客耐心尚未揭示时的实时网约车推荐

[English](#english) · [简体中文](#chinese)

**P0019** · 公交与共享出行运营

**论文原名：** Dynamic Matching for Real-time Ridesharing

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0019 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

网约车平台在每名乘客到达时，需要决定推荐哪类现有司机，或者暂不推荐。司机和乘客会随机到达，未接单司机也可能离开；乘客能接受多长接驾等待在推荐时尚未揭示，只有等待耐心足够才会匹配成功。平台只能利用当时已有的司机数量和过去的到达、匹配及耐心信息，不能预知后续情况。目标是在各条实际运营过程中提高按不同乘客与司机组合赋予权重的成功匹配数量。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Özkan, Erhun; Ward, Amy R. (2020). Dynamic Matching for Real-Time Ride Sharing. Stochastic Systems, 10(1), 29–70. [DOI: 10.1287/stsy.2019.0037](https://doi.org/10.1287/stsy.2019.0037)

```bibtex
@article{P0019,
  author = {{\"{O}}zkan, Erhun and Ward, Amy R.},
  title = {{Dynamic Matching for Real-Time Ride Sharing}},
  journal = {Stochastic Systems},
  year = {2020},
  volume = {10},
  number = {1},
  pages = {29--70},
  doi = {10.1287/stsy.2019.0037},
  url = {https://doi.org/10.1287/stsy.2019.0037}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/stsy.2019.0037) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/stsy.2019.0037) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/stsy.2019.0037) · [INFORMS 期刊官网](https://pubsonline.informs.org/toc/stsy/10/1) · [voices.uchicago.edu](https://voices.uchicago.edu/amyward/publications/) · [www.lib.uchicago.edu](https://www.lib.uchicago.edu/research/help/bibliographies/busfac/Ward/)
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
