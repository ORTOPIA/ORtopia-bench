# Appointment Scheduling in a Tandem Clinic

Before service durations are known, the hospital sets an appointment for every patient at every station. All patients arrive punctually, visit all stations in order and follow the same predetermined patient sequence at each station. Each station has one provider. Service is uninterrupted. Each of the finitely many equally likely scenarios specifies nonnegative service durations for all visits. One appointment schedule applies to every scenario.

The first appointment at the first station is at time zero. Appointment times are continuous and lie between zero and the station's given regular closing time, inclusive. They cannot decrease along the patient sequence or along a patient's route.

At the first station a patient is ready at the appointment time. At a later station the patient is ready at the later of the appointment and completion at the previous station. For the first patient the provider is available at that patient's appointment. For later patients the provider is available at the later of the appointment and the preceding patient's completion at this station. Service starts immediately when both are ready. Completion is the start plus the service duration. A provider leaves at the later of regular closing and the last patient's completion at that station.

Regular waiting runs from patient readiness to service start. Leisure waiting runs from completion at the previous station to readiness here. Regular idle time runs from provider availability to service start. Recoverable idle time runs from the preceding patient's completion at this station to availability for the next patient. There is no leisure waiting at the first station and no recoverable idle time before the first patient. Overtime is the excess of actual over regular closing time.

Waiting rates are patient-specific. Idle and overtime rates are station-specific. All rates are nonnegative. Leisure waiting and recoverable idle time cost at most their regular counterparts. Choose appointments to minimize the arithmetic mean of these five costs over scenarios.
