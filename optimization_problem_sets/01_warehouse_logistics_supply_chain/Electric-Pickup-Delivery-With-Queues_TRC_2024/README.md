<a name="english"></a>

# Electric Vehicle Pickup and Delivery with Shared-Station Queues

[English](#english) · [简体中文](#chinese)

**P0011** · Warehousing, Logistics and Supply Chains

**Source paper:** Pickup and delivery problem with electric vehicles and time windows considering queues

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0011 mathematical model, page 1 of 4](assets/mathematical_model_en/page-01.svg)

![P0011 mathematical model, page 2 of 4](assets/mathematical_model_en/page-02.svg)

![P0011 mathematical model, page 3 of 4](assets/mathematical_model_en/page-03.svg)

![P0011 mathematical model, page 4 of 4](assets/mathematical_model_en/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An electric vehicle operator assigns vehicles, visit sequences, and charging times to a collection of pickup and delivery requests. Each request must be collected and delivered by the same vehicle. Load capacity, battery capacity, service windows, travel time, and charging time constrain the plan. Operations sharing a customer site or charging station must also be sequenced according to arrival order so that service does not overlap. The operator coordinates routes with these queues and seeks the best balance between total driving distance and waiting time while completing every request.
<!-- benchmark:scenario-summary:end -->


One electric vehicle picks up and delivers along a common corridor. The order of service can change between customers. The solver checks the entire route against battery, charging and time-window requirements. The direct decision counts for I001, I002 and I003 are at least 1,034,797, 1,038,870 and 1,042,951, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Zhou, Saiqi; Zhang, Dezhi; Yuan, Wen; Wang, Zhenjie; Zhou, Likun; Bell, Michael G.H. (2024). Pickup and delivery problem with electric vehicles and time windows considering queues. Transportation Research Part C: Emerging Technologies, 167, Article 104829. [DOI: 10.1016/j.trc.2024.104829](https://doi.org/10.1016/j.trc.2024.104829)

```bibtex
@article{P0011,
  author = {Zhou, Saiqi and Zhang, Dezhi and Yuan, Wen and Wang, Zhenjie and Zhou, Likun and Bell, Michael G.H.},
  title = {{Pickup and delivery problem with electric vehicles and time windows considering queues}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {167},
  pages = {104829},
  doi = {10.1016/j.trc.2024.104829},
  url = {https://doi.org/10.1016/j.trc.2024.104829}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2024.104829) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2024.104829)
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

# 考虑共用站点排队的电动车取送安排

[English](#english) · [简体中文](#chinese)

**P0011** · 仓储、物流、供应链

**论文原名：** Pickup and delivery problem with electric vehicles and time windows considering queues

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 4 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 4 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 4 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 4 页](assets/mathematical_model_zh/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

电动车运营者需要为所有取送请求分配车辆、安排访问顺序和充电时间，每项取货与对应送货必须由同一辆车完成。车辆受到载重、电池容量和客户服务时间限制，行驶与补电都会占用时间。同处一个客户站点或充电站的作业还要按到达顺序错开服务，避免争用设施。运营者据此协调路线与排队安排，在完成全部请求的同时权衡总行驶距离和等待时间，降低二者合成的运营负担。
<!-- benchmark:scenario-summary:end -->


一辆电动车在同一条道路走廊内完成取送并补电。可行路径可以改变不同客户之间的行驶次序，求解器按共同的电池、时窗和充电条件核验整条行程。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,034,797、1,038,870、1,042,951 个。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Zhou, Saiqi; Zhang, Dezhi; Yuan, Wen; Wang, Zhenjie; Zhou, Likun; Bell, Michael G.H. (2024). Pickup and delivery problem with electric vehicles and time windows considering queues. Transportation Research Part C: Emerging Technologies, 167, Article 104829. [DOI: 10.1016/j.trc.2024.104829](https://doi.org/10.1016/j.trc.2024.104829)

```bibtex
@article{P0011,
  author = {Zhou, Saiqi and Zhang, Dezhi and Yuan, Wen and Wang, Zhenjie and Zhou, Likun and Bell, Michael G.H.},
  title = {{Pickup and delivery problem with electric vehicles and time windows considering queues}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {167},
  pages = {104829},
  doi = {10.1016/j.trc.2024.104829},
  url = {https://doi.org/10.1016/j.trc.2024.104829}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2024.104829) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2024.104829)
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
