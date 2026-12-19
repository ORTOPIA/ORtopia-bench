<a name="english"></a>

# Signal timings and arrival lanes at a mixed-traffic intersection

[English](#english) · [简体中文](#chinese)

**P0190** · Road Planning and Vehicle Control

**Source paper:** Infrastructure-Assisted cooperative driving and intersection management in mixed traffic conditions

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0190 mathematical model, page 1 of 4](assets/mathematical_model_en/page-01.svg)

![P0190 mathematical model, page 2 of 4](assets/mathematical_model_en/page-02.svg)

![P0190 mathematical model, page 3 of 4](assets/mathematical_model_en/page-03.svg)

![P0190 mathematical model, page 4 of 4](assets/mathematical_model_en/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An intersection manager coordinates signal durations, stop-line arrival times, and adjacent-lane movements for connected automated and ordinary vehicles. Automated vehicles may receive lane-change instructions, while ordinary vehicles follow their observed behavior. Plans must respect the signal sequence, green-time limits, safe gaps, prohibited lane-change areas, vehicle acceleration capabilities, and queue discharge order. Competing vehicles cannot enter the same gap. The objective combines total vehicle delay with the number of lane changes; detailed speed trajectories are determined separately.
<!-- benchmark:scenario-summary:end -->


Two lanes share a signalized intersection, with 500,000, 500,001 or 500,002 vehicles per lane. The respective instances choose 1,000,000, 1,000,002 and 1,000,004 actual stop-line crossing times. Paired vehicles leave no merging gap. The shared signals, discharge headways, queues and dual-ring barriers constrain all traffic. One feasible signal plan leaves an independent quarter-second adjustment interval for each crossing.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Ying, Jun; Feng, Yiheng. (2024). Infrastructure-Assisted cooperative driving and intersection management in mixed traffic conditions. Transportation Research Part C: Emerging Technologies, 158, Article 104443. [DOI: 10.1016/j.trc.2023.104443](https://doi.org/10.1016/j.trc.2023.104443)

```bibtex
@article{P0190,
  author = {Ying, Jun and Feng, Yiheng},
  title = {{Infrastructure-Assisted cooperative driving and intersection management in mixed traffic conditions}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {158},
  pages = {104443},
  doi = {10.1016/j.trc.2023.104443},
  url = {https://doi.org/10.1016/j.trc.2023.104443}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2023.104443) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2023.104443)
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

# 混合交通交叉口的信号与到达车道安排

[English](#english) · [简体中文](#chinese)

**P0190** · 道路规划与车辆控制

**论文原名：** Infrastructure-Assisted cooperative driving and intersection management in mixed traffic conditions

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0190 数学模型，第 1 页，共 4 页](assets/mathematical_model/page-01.svg)

![P0190 数学模型，第 2 页，共 4 页](assets/mathematical_model/page-02.svg)

![P0190 数学模型，第 3 页，共 4 页](assets/mathematical_model/page-03.svg)

![P0190 数学模型，第 4 页，共 4 页](assets/mathematical_model/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

交叉口管理者同时面对网联自动车与普通车辆，需要协调信号相位时长、车辆到达停止线的时刻及相邻车道动作。自动车可按条件安排换道，普通车则遵循已观察到的行为。方案必须满足信号运行顺序、绿灯时长、换道安全间距、禁止换道区域、车辆加减速能力及排队放行先后要求，避免车辆争用同一间隙。目标是在减少整体延误的同时减少左右换道次数。
<!-- benchmark:scenario-summary:end -->


同一信号路口的两条车道各有 500,000、500,001 或 500,002 辆车，逐车决定到达停止线的时刻。三例分别有 1,000,000、1,000,002、1,000,004 个实际可调的过线时刻。对侧并行车辆的间隙不允许变道；信号、放行车头时距、队列和两环屏障仍共同限制整个车流。在一个可行信号方案下，每辆车的过线时间均有独立的四分之一秒调整区间。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Ying, Jun; Feng, Yiheng. (2024). Infrastructure-Assisted cooperative driving and intersection management in mixed traffic conditions. Transportation Research Part C: Emerging Technologies, 158, Article 104443. [DOI: 10.1016/j.trc.2023.104443](https://doi.org/10.1016/j.trc.2023.104443)

```bibtex
@article{P0190,
  author = {Ying, Jun and Feng, Yiheng},
  title = {{Infrastructure-Assisted cooperative driving and intersection management in mixed traffic conditions}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {158},
  pages = {104443},
  doi = {10.1016/j.trc.2023.104443},
  url = {https://doi.org/10.1016/j.trc.2023.104443}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2023.104443) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2023.104443)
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
