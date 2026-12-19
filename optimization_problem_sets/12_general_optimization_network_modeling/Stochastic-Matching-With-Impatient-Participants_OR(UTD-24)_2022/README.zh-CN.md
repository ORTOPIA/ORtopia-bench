# 持续到达与耐心流失下的长期配对

[English](README.md) · **简体中文**

**P0059** · 通用优化与网络建模

**论文原名：** Dynamic Stochastic Matching Under Limited Time

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0059 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0059 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

一家配对服务机构持续接收不同类型的参与者，他们会随机到达，也可能因耐心耗尽而离开。每次观察到人员到达或离开后，机构需要决定立即配对哪些人，以及让哪些人继续等待未来机会。同类型或不同类型之间的配对收益各不相同，决策只能使用已经发生的信息和当前可用人员。机构希望在等待更合适对象与失去现有参与者的风险之间权衡，提高长期单位时间的配对收益。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Aouad, Ali; Sarıtaç, Ömer. (2022). Dynamic Stochastic Matching Under Limited Time. Operations Research, 70(4), 2349–2383. [DOI: 10.1287/opre.2022.2293](https://doi.org/10.1287/opre.2022.2293)

```bibtex
@article{P0059,
  author = {Aouad, Ali and Sar{\i}ta{\c{c}}, {\"{O}}mer},
  title = {{Dynamic Stochastic Matching Under Limited Time}},
  journal = {Operations Research},
  year = {2022},
  volume = {70},
  number = {4},
  pages = {2349--2383},
  doi = {10.1287/opre.2022.2293},
  url = {https://doi.org/10.1287/opre.2022.2293}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2022.2293) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2022.2293) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/opre.2022.2293) · [www.omersaritac.com](https://www.omersaritac.com/) · [ink.library.smu.edu.sg](https://ink.library.smu.edu.sg/lkcsb_research/7606/) · [smusg.elsevierpure.com](https://smusg.elsevierpure.com/en/publications/dynamic-stochastic-matching-under-limited-time/)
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

三个大实例分别有 1,000,000、1,000,002、1,000,004 种参与者。每一类型都有同型配对收益，也与环上左右两类共享正收益的配对机会。其余类型对可按原模型补成零收益。在每类恰有一人的正概率到达历史上，每条环边都能被选择；同时选择左右两边会重复使用中间的一名参与者。因此 HiGHS 预求解前实际载入的整数变量数和必要容量行数都等于类型数。每列有两个非零系数。这个计数排除了当前不可用的同型配对和零收益补全边。

完整无限时域的最优平均收益由原偏置函数证明。验解提交包含 `ring_policy` 与 `objective_value`。策略可选择完全等待，或先完成所有同型配对，再对指定的不相交类型对匹配剩余单人。交叉边可按编号列表、等差序列、位集或类型对列表提交。验解器重新检查人数容量，并用每一对类型的稳态概率重新计算提交策略的平均收益。例如 `{"same_type":"pair_all","cross_edges":{"encoding":"residue","period":2,"offset":1}}` 允许每条奇数号环边匹配。生成目录中的 `stage_model_check.json` 记录实际 HiGHS 矩阵规模。

```bash
python ../../../tools/run_timed_instance.py -- python generator.py --scale large --type-ring --types 1000000 --seed 20265901 --time-limit 3600 --out generated/I001
```
