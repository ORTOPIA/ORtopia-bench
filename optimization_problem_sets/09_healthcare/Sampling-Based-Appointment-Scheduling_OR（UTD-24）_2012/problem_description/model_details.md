# Sampling-based appointment scheduling

## Scenario and decision timing

A scheduler assigns appointment times to a fixed sequence of jobs served by one processor. In an operating room, for example, an early finish can leave the room idle until the next patient is available, while a late finish can make the next patient wait or lead to staff overtime. Each job becomes available at its appointment, and the processor handles the real jobs in their prescribed order.

The scheduler knows the job order, cost rates, duration support maxima, and sample of joint durations when choosing the entire schedule at time zero. All appointments are chosen together, before processing begins and before any of the scheduled jobs' actual durations are realized. The same schedule applies to every observation. The terminal appointment is the planned makespan and is chosen along with the real-job appointments.

## Sets and indices

- `i` indexes the jobs. The first `n` positions are real jobs in processing order. The position immediately after the last real job is a terminal dummy job. The timing rules cover the real jobs and the dummy, and the cost is assessed at the real-job positions.
- `k` indexes the `N` observation occurrences from first to last. Identical duration vectors at different indices are separate occurrences.

## Parameters and empirical law

- `n` is the positive integer number of real jobs. `N` is the positive integer number of supplied observation rows, counting repeated rows.
- `\mathbf u` contains the `n` underage rates `u_i`, and `\mathbf o` contains the `n` overage rates `o_i`, both in real-job order. Each rate is a finite nonnegative real cost per common base time unit. The underage rate charges idle time, and the overage rate charges waiting, overtime, or both.
- `\mathbf p` is a realized duration vector in job order, including the dummy. Each real-job duration `p_i` is a nonnegative integer in the common base time unit. The dummy duration `p_{n+1}` is always zero.
- `\bar p_i` is the actual maximum of the marginal duration support for real job `i`. There are `n` such maxima, each a nonnegative integer in the common base time unit. Every observed duration is at most its job's support maximum, which may exceed the largest observed duration. `\bar p_{\max}` is the largest of the `n` support maxima and is a nonnegative integer determined by them.
- Each `\mathbf p^k` contains exactly `n` observed durations in real-job order. Its entry `p_i^k` is a nonnegative integer bounded above by `\bar p_i`. The `N` rows come from independent draws of full vectors from one unknown discrete joint law. Durations within a row may be dependent. Independence across rows is an assumption about the sampling process. Append the dummy duration of zero to each row when evaluating the schedule.
- `\hat{\mathbf p}` denotes the empirical joint law on real-job duration vectors. Each distinct observed vector receives probability equal to its occurrence count divided by `N`. These counts are positive and add to `N`. Unobserved vectors have zero empirical probability. For any event involving the duration vector, its empirical probability is the number of observation occurrences satisfying the event divided by `N`.

## Decision variables and realized quantities

`\mathbf A` is the row vector with one appointment `A_i` for each real job and one additional appointment for the dummy, all measured in the common base time unit. `A_{n+1}` is the chosen planned makespan. `S_i` and `C_i` are the realized start and completion times for job `i`. For each observation `k`, the timing rules uniquely determine these quantities from the chosen schedule and that observation's durations.

## Objective

Minimize `F_{\hat{\mathbf p}}`, the empirical mean of the realized total cost `F` for the chosen `\mathbf A`. For each observation `k`, first evaluate the timing rules under its duration vector `\mathbf p^k`. Then, for each real job `i`, compare its completion `C_i` with the next appointment `A_{i+1}`. When completion is later, charge the amount of lateness at rate `o_i`, with zero underage charge. When completion is earlier, charge the time until the next appointment at rate `u_i`, with zero overage charge. Both charges are zero when the times coincide. A zero rate gives a zero charge on its side.

Add the charges over all real jobs to obtain that observation's cost. The last real-job charge compares `C_n` with the planned makespan `A_{n+1}`. The dummy contributes no separate cost. Average the realized totals over the `N` occurrences, giving each occurrence equal weight, including every repeated row. The notation `\hat{\mathbf A}(N)` denotes a minimizer of this empirical objective. The population objective `F_{\mathbf p}` averages the same realized cost under the unknown true joint law and is the estimation target.

## Constraints

### Integer appointment domain

Every coordinate `A_i` of `\mathbf A`, from the first real job through the dummy, is an integer in the common base time unit. Apart from the first appointment fixing below, each coordinate may take any integer value. The numerical order of the appointments is unrestricted. The processing order is fixed by the job indices.

### First appointment

Fix `A_1` at time zero. This sets the schedule's time origin at the first real job's appointment.

### Initial realized start

For every observation `k`, set `S_1` equal to `A_1`. The first real job therefore starts at zero for every observation.

### Initial realized completion

For every observation `k`, set `C_1` equal to the first real job's observed duration `p_1^k`, which supplies `p_1` for that realization. Because the first job starts at zero, its duration gives its completion time directly.

### Realized start recursion

For every observation `k` and every job `i` from the second real-job position through the terminal dummy, set `S_i` to the later of its appointment `A_i` and the preceding job's completion `C_{i-1}` in that observation. If the two times coincide, the start is at that common time. This makes the job start as soon as both the job and the processor are available. The same rule covers the dummy when there is only one real job.

### Realized completion recursion

For every observation `k` and every job `i` after the first, including the dummy, set `C_i` to its realized start `S_i` plus its duration `p_i` for that observation. For a real job, use `p_i^k`. For the dummy, use the fixed zero duration `p_{n+1}`, so `C_{n+1}` equals `S_{n+1}`.

## Cost condition for the analysis

The convexity and sampling analysis uses alpha-monotone rates. This condition holds if one can choose a real `\alpha_i` for each real job `i`, from zero through `o_i` inclusive, so that the sequence obtained by adding each `\alpha_i` to the corresponding `u_i` is nonincreasing in job order. The empirical optimization accepts all finite nonnegative cost rates.
