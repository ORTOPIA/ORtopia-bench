# 预约排序与延迟风险控制

[English](README.md) · **简体中文**

**P0431** · 医疗

**论文原名：** Wasserstein Risk-Sensitive Appointment Scheduling Under Delay Constraints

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

一家只有单个服务资源的诊所，为具有不同服务时长特征的患者类型安排预约顺序和时刻，并保持各类型规定的预约人数。服务时间的不确定性由观测情景描述，连续患者的服务累积可能导致等待和加班。预约计划须满足诊疗时域与顺序要求，并按患者类型的容忍度控制经过稳健调整的延迟风险。诊所希望在这些服务要求下，降低对较差情景更敏感的加班风险评价。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。 本文已由期刊正式在线发表（Articles in Advance），尚未分配卷期页码。

Pang, Zhan; Wang, Shuming; Zhao, Jia. (2026). Wasserstein Risk-Sensitive Appointment Scheduling Under Delay Constraints. INFORMS Journal on Computing. Advance online publication (Articles in Advance). [DOI: 10.1287/ijoc.2024.0782](https://doi.org/10.1287/ijoc.2024.0782)

```bibtex
@article{P0431,
  author = {Pang, Zhan and Wang, Shuming and Zhao, Jia},
  title = {{Wasserstein Risk-Sensitive Appointment Scheduling Under Delay Constraints}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  note = {Advance online publication (Articles in Advance)},
  doi = {10.1287/ijoc.2024.0782},
  url = {https://doi.org/10.1287/ijoc.2024.0782}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2024.0782) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2024.0782) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/ijoc.2024.0782)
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

大实例固定一张预约表，使用 333,330 至 333,332 组独立抽取的服务时长情景。`--scenarios` 控制情景数。每一类患者的数量和同一张预约表对全部情景有效。三个预约位置时可以枚举所有不同类型顺序，并用样本尾部均值逐个确定最早可行的整数预约时刻。这给出一个独立最优值，供完整 Gurobi 情景模型的原始解核对。
