# Sampling-based appointment scheduling

One processor handles a positive whole number of real jobs in a fixed order, followed by a dummy job. Each job becomes available at its appointment time. In an operating room, for example, an early finish can leave the room idle until the next patient's appointment, while a late finish can make the next patient wait or cause staff overtime.

At time zero, the scheduler knows the processing order, the cost rates, the maximum possible duration of each real job, and the joint sample of job durations. Before processing begins and before any scheduled job's actual duration is realized, the scheduler chooses a single set of appointments to use for every observation. The dummy job's appointment is the planned makespan and is chosen together with the real jobs' appointments. All times are measured in a common base unit. The first job's appointment is fixed at zero, and each remaining appointment may be any integer, including a negative integer. The appointment times may occur in any numerical order. The processor still follows the fixed job order.

## Duration data and empirical distribution

Each real job's duration is a nonnegative integer in the common time unit. The supplied maximum for each real job is the largest duration in that job's true marginal support and may exceed its largest observed duration. The largest of these supplied maxima is the maximum possible duration across all real jobs. The dummy job's duration is always zero.

The sample contains a positive whole number of observations drawn independently from the same unknown discrete joint distribution. Each observation records one duration for every real job. Durations within an observation may be dependent. Each recorded duration is a nonnegative integer at most equal to the supplied maximum for its job. When evaluating an observation, append the dummy job's zero duration.

Under the empirical joint distribution of real-job durations, an event's probability is the number of observations that satisfy the event divided by the total number of observations. Each occurrence counts separately. A particular combination of real-job durations therefore has probability equal to its number of occurrences divided by the total number of observations. An unobserved combination has probability zero.

## Realized timing and cost

For each observation, the first job starts at time zero and completes at the time given by its recorded duration. Each subsequent job starts at the later of its own appointment and the preceding job's completion in that observation. Its completion time is its start time plus its duration. The dummy job therefore completes as soon as it starts. This rule applies to the dummy job even when there is only one real job.

Each real job has an idle-time rate and an overage rate, both finite nonnegative costs per base time unit. Compare each real job's completion time with the next job's appointment. If the job completes early, multiply the gap by its idle-time rate. If it completes late, multiply the excess by its overage rate to charge for waiting, overtime, or both. Both charges are zero when the times coincide, and a zero rate always yields a zero charge on its side. The last real job's completion is compared with the planned makespan. The total realized cost is the sum of the charges for all real jobs. The dummy job contributes no separate charge.

## Objective

Choose the appointments from the stated domain to minimize the average realized cost across the observations. Compute timing and cost separately for each occurrence before taking the average. This average is the expected realized cost under the empirical joint distribution. Any appointment schedule that attains the minimum is an empirical minimizer. The population objective that this average estimates is the expected realized cost under the unknown true joint distribution.

The empirical problem allows all finite nonnegative rates. The convexity and sampling analysis uses a rate condition under which one can choose a real-valued adjustment for each real job, between zero and that job's overage rate inclusive, so that the sums of the idle-time rates and their respective adjustments form a nonincreasing sequence in processing order.
