# Appointment Scheduling in a Tandem Clinic

**English** · [简体中文](README.zh-CN.md)

**P0001** · Healthcare

**Source paper:** Design of Patient Visit Itineraries in Tandem Systems

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:scenario-summary:start -->
Before service durations are known, the hospital sets an appointment for every patient at every station. All patients arrive punctually, visit all stations in order and follow the same predetermined patient sequence at each station. Each station has one provider. Service is uninterrupted. Each of the finitely many equally likely scenarios specifies nonnegative service durations for all visits. One appointment schedule applies to every scenario.

The first appointment at the first station is at time zero. Appointment times are continuous and lie between zero and the station's given regular closing time, inclusive. They cannot decrease along the patient sequence or along a patient's route.

At the first station a patient is ready at the appointment time. At a later station the patient is ready at the later of the appointment and completion at the previous station. For the first patient the provider is available at that patient's appointment. For later patients the provider is available at the later of the appointment and the preceding patient's completion at this station. Service starts immediately when both are ready. Completion is the start plus the service duration. A provider leaves at the later of regular closing and the last patient's completion at that station.

Regular waiting runs from patient readiness to service start. Leisure waiting runs from completion at the previous station to readiness here. Regular idle time runs from provider availability to service start. Recoverable idle time runs from the preceding patient's completion at this station to availability for the next patient. There is no leisure waiting at the first station and no recoverable idle time before the first patient. Overtime is the excess of actual over regular closing time.

Waiting rates are patient-specific. Idle and overtime rates are station-specific. All rates are nonnegative. Leisure waiting and recoverable idle time cost at most their regular counterparts. Choose appointments to minimize the arithmetic mean of these five costs over scenarios.
<!-- benchmark:scenario-summary:end -->

[Statement](problem_description/without_symbols/problem_statement_plain.md) · [Symbolic statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Submission template](solution_template.json) · [Checker](solver_code/check_feasibility.py)

## Instances and submissions

All four tiers accept `decisions.appointments` in patient-by-station order. Dimensions are 6 by 2 for small I001, 250 by 2 for medium I001, 84 by 4 for large H001 and 3 by 3 for P0001-RFID-three-station-consecutive-clinic-days. The medium case uses the `shared_clinic` seed and [duration rules](solver_code/clinic_inputs.py). Time can be fractional.

The [checker](solver_code/clinic_replay.py) derives all times from the schedule. Optional `starts` and `finish` arrays must match replay. The legacy variable map, compressed roster, large array or NPZ submission and empirical `a` plus `scenarios` formats remain supported. Inconsistent times are rejected.

<!-- benchmark:compiled-math:start -->
## Mathematical model

[LaTeX](mathematical_model_EN.tex)

![P0001 Mathematical model](assets/mathematical_model_en/page-01.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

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

Sources: [DOI / publication](https://doi.org/10.1287/msom.2023.0134) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2023.0134)
<!-- benchmark:paper-citation:end -->
