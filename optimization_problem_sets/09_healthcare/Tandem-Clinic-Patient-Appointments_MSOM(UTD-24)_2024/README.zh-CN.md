# 多站点门诊预约安排

[English](README.md) · **简体中文**

**P0001** · 医疗

**论文原名：** Design of Patient Visit Itineraries in Tandem Systems

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:scenario-summary:start -->
医院在服务时长揭晓前，为每位患者在每个诊疗站点安排一次预约。所有患者均按时到诊，依照同一既定顺序经过全部站点。每站一名医护人员，一次只服务一人，服务开始后不中断。给定若干等权情景，每个情景列出每位患者在每站的非负服务时长。各情景共用一张预约表。

以开诊日的起点为零，首位患者首站预约为零。预约可取连续时间，须在零与该站给定的正常下班时刻之间，含两端。同站后续患者的预约不得提前，同一患者后续站点的预约也不得提前。

患者在首站于预约时刻就绪，在其余站点于预约时刻和前站完工时刻中较晚者就绪。每站医护人员为首位患者可接诊的时刻等于该患者在本站的预约时刻。对后续患者，医护可接诊时刻为本次预约和前一患者在本站完工时刻中较晚者。双方一旦均已就绪，立即开始服务。完工时刻等于开诊时刻加服务时长。每站的实际下班时刻为正常下班时刻与末位患者在本站完工时刻中较晚者。

从患者就绪到开诊计普通等待，从前站完工到本站就绪计休闲等待。从医护可接诊到开诊计普通空闲，从本站上一位患者完工到可接诊下一位计可利用空闲。首站没有前站等待，首位患者之前不计可利用空闲。实际下班超过正常下班的时长计加班。

两类等待按患者计价，两类空闲和加班按站点计价。给定的单位费用均非负，休闲等待单价不高于普通等待，可利用空闲单价不高于普通空闲。请选择预约表，使五项费用之和在给定情景中的算术平均值最低。
<!-- benchmark:scenario-summary:end -->

[题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [带符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [提交模板](solution_template.json) · [检查器](solver_code/check_feasibility.py)

## 实例与提交

四档均可提交 `decisions.appointments`，按患者、站点排列。小档 I001 有 6 人、2 站，中档 I001 有 250 人、2 站，大档 H001 有 84 人、4 站，实证档 P0001-RFID-three-station-consecutive-clinic-days 有 3 人、3 站。中档按 `shared_clinic` 的种子和[时长生成规则](solver_code/clinic_inputs.py)还原情景，时间可包含小数。

[检查器](solver_code/clinic_replay.py)从预约表递推全部时刻。可选的 `starts` 和 `finish` 只作一致性核对。兼容原小档变量表、中档压缩预约表、大档三组数组或 NPZ 和实证档 `a`、`scenarios` 格式。辅助时刻若与递推值不符，提交会被拒绝。

<!-- benchmark:compiled-math:start -->
## 数学模型

[LaTeX](mathematical_model.tex)

![P0001 数学模型](assets/mathematical_model/page-01.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Liu, Nan; Wan, Guohua; Wang, Shan. (2024). Design of Patient Visit Itineraries in Tandem Systems. Manufacturing & Service Operations Management, 26(3), 972–991. [DOI: 10.1287/msom.2023.0134](https://doi.org/10.1287/msom.2023.0134)

```bibtex
@article{P0001,
  author = {Liu, Nan and Wan, Guohua and Wang, Shan},
  title = {{Design of Patient Visit Itineraries in Tandem Systems}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2024},
  volume = {26},
  number = {3},
  pages = {972--991},
  doi = {10.1287/msom.2023.0134},
  url = {https://doi.org/10.1287/msom.2023.0134}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/msom.2023.0134) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/msom.2023.0134)
<!-- benchmark:paper-citation:end -->
