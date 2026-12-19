# Decomposable Cooperative DeeP-LCC

## Scenario and selected formulation

A mixed traffic stream contains connected and automated vehicles, called CAVs, and human-driven vehicles, called HDVs, behind a head vehicle. Each CAV controls its acceleration while interacting with the vehicles ahead and influencing the HDVs behind it. The purpose is to reduce velocity fluctuations, maintain acceptable CAV spacings, and limit control effort using measured traffic trajectories rather than an explicitly identified human-driving model.

The traffic stream is partitioned into local subsystems. Each subsystem contains one CAV and its following HDVs, stopping before the next CAV. Local historical data provide trajectory predictions, and neighboring subsystems coordinate through the predicted velocity of the vehicle at their shared boundary. All vehicle velocities are available through vehicle communications, and CAV spacings are available through onboard sensors.

The selected model is the complete decomposable formulation (50), including all coefficient copies, inherited affine domains, and indicator domains. Its objective uses the implementation-supported output-stage weights and horizon assembly explicitly selected in the detailed specification. The retained discrepancies in the printed cost definitions are disclosed below. This model is the regularized formulation intended for noisy data and nonlinear, non-deterministic traffic behavior.

## Sets, indices, and signal meanings

- `\mathbb N` denotes the natural numbers. `\mathbb N_a^b` denotes the integers from endpoint `a` through endpoint `b`, inclusive, when the lower endpoint does not exceed the upper endpoint.
- `\mathbb N_1^n` indexes the `n` subsystems and their CAVs, ordered from front to rear. The index `i` identifies a subsystem.
- `\mathbb N_1^{n-1}` indexes subsystems with an outgoing coupling to the next subsystem. `\mathbb N_2^n` indexes all subsystems other than the first. Both sets are empty when `n` is one.
- `\mathcal F_i` contains the `m_i` HDVs following CAV `i`, in physical order, using the local labels beginning with `1^{(i)}` and ending with `m_i^{(i)}`. It is empty when `m_i` is zero. `\mathcal F` is the disjoint union of these local HDV sets. `\Omega` contains all CAV and HDV labels. The head vehicle has label zero and is outside `\Omega`. The index `j` identifies a vehicle in `\Omega`.
- `\mathbf{Dom}(f_i)` is the inherited affine domain of the local trajectory coefficients. `\mathcal C_s` is the box of admissible future CAV spacing errors, and `\mathcal C_u` is the box of admissible future accelerations.

The fixed equilibrium velocity is `v^*`, and the fixed equilibrium spacing is `s^*`. The velocity error `\tilde v_j(t)` is the physical velocity `v_j(t)` minus `v^*`. The spacing error `\tilde s_j(t)` is the physical spacing `s_j(t)` minus `s^*`.

The local output `y_i(t)` lists the CAV velocity error first, then the velocity errors of its `m_i` HDVs in order, and finally the CAV spacing error. Thus each local output sample has two more components than `m_i`. HDV spacing errors are not output components. The scalar input `u_i(t)` is the CAV acceleration command or actual acceleration under the acceleration-input interpretation.

The scalar reference `\epsilon_i(t)` is the velocity error of the vehicle immediately ahead of CAV `i`. For the first subsystem, this is the head-vehicle error, also denoted by `\epsilon(t)` and `\tilde v_0(t)`. For a later subsystem, it is the final vehicle's velocity error in the preceding subsystem. If that preceding subsystem has no HDVs, the relevant vehicle is its CAV.

The aggregate output `y(t)` stacks local outputs in subsystem order, while `u(t)` collects the CAV inputs in the same order. The symbols `y` and `u` denote the corresponding aggregate horizon trajectories.

## Fixed parameters and trajectory data

### Counts, horizons, and measurements

The number `n` is a positive integer. Each `m_i` is a nonnegative integer, and the total HDV count `m` is obtained by adding the local counts. Empty HDV groups are allowed.

The common past horizon `T_{\mathrm{ini}}` and prediction horizon `N` are positive integers. The current time is `t`. Each subsystem has a positive integer offline trajectory length `T_i`, at least as large as the combined past and future horizons. Different subsystems may have different offline lengths and collection windows.

For each `i` in `\mathbb N_1^n`, the fixed offline sequences are:

- `u_i^{\mathrm d}`: `T_i` scalar CAV input samples in chronological order.
- `\epsilon_i^{\mathrm d}`: `T_i` scalar preceding-vehicle velocity-error samples in chronological order.
- `y_i^{\mathrm d}`: `T_i` output samples stacked in chronological order, retaining the component order defined above. Its scalar length is `T_i` multiplied by the number of components per local output sample.

These three records use the same local collection window and represent observed local trajectories. Their Hankel entries are derived from those records, rather than selected independently.

The fixed measured histories `u_{i,\mathrm{ini}}`, `\epsilon_{i,\mathrm{ini}}`, and `y_{i,\mathrm{ini}}` contain the most recent `T_{\mathrm{ini}}` samples immediately before `t`. The first two histories have `T_{\mathrm{ini}}` scalar entries each. The output history has one complete local output sample for every historical time. All sequences use chronological, time-major stacking. The future trajectories cover the `N` consecutive samples beginning at `t`.

All numerical trajectory entries and scalar parameters are finite. The supplied error records must use consistent equilibrium references, and CAV spacing-error measurements must use the same `s^*` as the spacing bounds. Consistency of contemporaneous measured boundary signals is a property of the records, not an additional decision constraint.

### Hankel matrices

For a sequence `\omega` of length `T`, the operator `\mathcal H_l` constructs a Hankel matrix of depth `l`. Its first column stacks the first `l` samples. Each subsequent column advances the starting sample by one, and the last column ends at the final sample. For vector-valued samples, each sample is a block of rows. There is one column for each complete consecutive window of length `l`.

For each subsystem, construct the input, reference, and output Hankel matrices using depth equal to the combined lengths of `T_{\mathrm{ini}}` and `N`. Partition each matrix after its first `T_{\mathrm{ini}}` sample blocks:

- `U_{i,\mathrm p}` and `U_{i,\mathrm f}` are the past and future input blocks. They have `T_{\mathrm{ini}}` and `N` rows, respectively.
- `E_{i,\mathrm p}` and `E_{i,\mathrm f}` are the past and future reference blocks, with the same respective row counts.
- `Y_{i,\mathrm p}` and `Y_{i,\mathrm f}` are the past and future output blocks. Their row counts are the number of local output components multiplied by `T_{\mathrm{ini}}` and `N`, respectively.

Every block for subsystem `i` has the same number of columns: start with `T_i`, subtract `T_{\mathrm{ini}}` and `N`, and add one. This is also the length of its trajectory coefficient vector.

### Forecast, selectors, and affine-domain data

The selected head-reference forecast `\hat\epsilon` is `0_N`, the vector containing `N` zeros. Only the first subsystem receives this fixed future reference.

For every `i` in `\mathbb N_1^{n-1}`, `K_i` selects the final velocity-error component from each of the `N` future local output samples. This is the next-to-last component of each sample. For every `i` in `\mathbb N_1^n`, `P_i` selects the final component of each sample, namely the CAV spacing error. Each selector has `N` rows and one column for every scalar entry of the future output stack. Each row has a single one at the selected component of its corresponding sample, and all other entries are zero. If `m_i` is zero, `K_i` selects the CAV velocity error.

The matrix `A_{g_1}` is formed by vertically stacking `U_{1,\mathrm p}`, `E_{1,\mathrm p}`, and `E_{1,\mathrm f}`, in that order. The vector `b_{g_1}` stacks `u_{1,\mathrm{ini}}`, `\epsilon_{1,\mathrm{ini}}`, and `0_N` in the corresponding order.

For every `i` in `\mathbb N_2^n`, `A_{g_i}` vertically stacks `U_{i,\mathrm p}` followed by `E_{i,\mathrm p}`, while `b_{g_i}` stacks `u_{i,\mathrm{ini}}` followed by `\epsilon_{i,\mathrm{ini}}`. No past-output rows enter these affine-domain matrices.

### Physical bounds and weights

The common acceleration limits are `a_{\min}` and `a_{\max}`. The common physical spacing limits are `s_{\min}` and `s_{\max}`. Each lower limit must not exceed its corresponding upper limit for its box to be nonempty. No additional sign restrictions or mandatory numerical values are specified.

The spacing-error lower limit `\tilde{s}_{\min}` is obtained by subtracting `s^*` from `s_{\min}`. The upper limit `\tilde{s}_{\max}` is obtained by subtracting `s^*` from `s_{\max}`. These are derived limits, not independently selected parameters.

The positive weights `\omega_v`, `\omega_s`, and `\omega_u` penalize velocity errors, CAV spacing errors, and CAV control inputs, respectively. The alternative printed names `w_v`, `w_s`, and `w_u` refer to the same three weight roles under the selected specification; they do not introduce additional independent parameters. For each subsystem, `\lambda_{g_i}` and `\lambda_{y_i}` are strictly positive weights for coefficient regularization and historical output mismatch.

The selected stage matrix `Q_i` is diagonal. Its first one-more-than-`m_i` diagonal entries are `\omega_v`, covering the CAV and all local HDV velocities. Its final diagonal entry is `\omega_s`, and all off-diagonal entries are zero. For future output costs, repeat this stage matrix `N` times along a block diagonal in chronological sample order.

The horizon input matrix `R_i` has `N` rows and columns, with `\omega_u` on every diagonal entry and zero elsewhere. This construction follows the scalar input-stage cost and chronological stacking. The symbol `I_N` denotes the identity matrix of order `N`, and `I` denotes the identity of the size required by the coefficient regularizer.

For completeness, the contextual aggregate stage matrix `Q` places the local `Q_i` matrices along its block diagonal in subsystem order. The contextual matrix `R` is diagonal with `n` copies of `\omega_u`. Neither contributes an additional objective term or an independent solver parameter.

## Decision variables and reconstructed quantities

For every `i` in `\mathbb N_1^n`:

- `g_i` is a continuous local trajectory coefficient vector. Its length is obtained by subtracting `T_{\mathrm{ini}}` and `N` from `T_i`, then adding one. Its entries are unrestricted in sign, subject to the inherited affine domain.
- `z_i` is a continuous coefficient copy with the same length as `g_i`. Its entries are unrestricted in sign. The terminal copy `z_n` is retained even though it has no outgoing neighboring coupling.
- `\tilde{s}_i` is the continuous sequence of `N` future CAV spacing errors.
- `u_i` is the continuous sequence of `N` future CAV accelerations.

The first decision block contains all `g_i`. The second contains all `z_i`, followed by all `\tilde{s}_i`, and then all `u_i`. There is no coefficient nonnegativity or normalization condition.

The future output `y_i` is reconstructed by applying `Y_{i,\mathrm f}` to `g_i`. The future reference `\epsilon_i` is reconstructed by applying `E_{i,\mathrm f}` to `g_i`. The historical output mismatch `\sigma_{y_i}` is obtained by applying `Y_{i,\mathrm p}` to `g_i` and subtracting `y_{i,\mathrm{ini}}`. These three quantities are eliminated quantities rather than additional independent decision groups.

## Objective and exact cost construction

Minimize the sum of the local contributions `f_i` and `h_i` over every `i` in `\mathbb N_1^n`.

The local function `f_i` consists of the quadratic form of `g_i` with `Q_{g_i}`, twice the inner product of `c_{g_i}` with `g_i`, and the constant obtained by multiplying `\lambda_{y_i}` by the squared Euclidean norm of `y_{i,\mathrm{ini}}`. There is no factor of one half, and the constant is retained.

Construct `Q_{g_i}` by adding exactly four matrix contributions:

1. Place the horizon output-weight matrix described above between the transpose of `Y_{i,\mathrm f}` and `Y_{i,\mathrm f}`.
2. Place `R_i` between the transpose of `U_{i,\mathrm f}` and `U_{i,\mathrm f}`.
3. Scale a coefficient-sized identity matrix by `\lambda_{g_i}`.
4. Multiply the transpose of `Y_{i,\mathrm p}` by `Y_{i,\mathrm p}`, and scale the result by `\lambda_{y_i}`.

Construct `c_{g_i}` by applying the transpose of `Y_{i,\mathrm p}` to `y_{i,\mathrm{ini}}`, scaling by `\lambda_{y_i}`, and changing the sign.

Equivalently, this selected `f_i` adds the following penalties: the squared velocity errors of every local vehicle at each future sample weighted by `\omega_v`; the squared CAV spacing error at each future sample weighted by `\omega_s`; the squared CAV input at each future sample weighted by `\omega_u`; the squared Euclidean norm of `g_i` weighted by `\lambda_{g_i}`; and the squared Euclidean norm of the complete historical output mismatch weighted by `\lambda_{y_i}`. This describes the same expanded cost, not additional terms. The contextual local trajectory cost `V_i` supplies the future output and input penalties, while the contextual regularized cost `J_i` adds the two regularization penalties. The explicit construction of `f_i` is operative.

The local function `h_i` adds `\mathcal I_s` evaluated on `\tilde{s}_i` and `\mathcal I_u` evaluated on `u_i`. The first indicator uses `\mathcal C_s`, and the second uses `\mathcal C_u`. Each indicator contributes zero when its entire argument belongs to its box and positive infinity otherwise. Although `z_i` is listed as an argument of `h_i`, the function's value does not depend on it. The indicators impose exact admissibility, not finite violation penalties.

## Constraint families

### Coefficient-copy equality

For every `i` in `\mathbb N_1^n`, require every entry of `g_i` to equal the corresponding entry of `z_i`. There is one scalar equality for each local coefficient. This ensures that neighboring predictions use the same coefficient values as the local subsystem. The rule includes the terminal pair containing `z_n`.

### Neighboring reference coupling

For every `i` in `\mathbb N_1^{n-1}`, reconstruct the next subsystem's future reference by applying `E_{i+1,\mathrm f}` to `g_{i+1}`. Independently reconstruct the current subsystem's future output from `z_i` using `Y_{i,\mathrm f}`, then apply `K_i` to select its final vehicle's velocity errors. Require these two length-`N` sequences to agree entry by entry. This makes the vehicle immediately ahead of the next CAV supply that CAV's predicted reference. There is no such family when `n` is one. The earlier coupling written directly with the current subsystem's `g_i` is not separately imposed.

### Spacing-error reconstruction

For every `i` in `\mathbb N_1^n`, apply `Y_{i,\mathrm f}` to `g_i`, then apply `P_i` to the resulting future output. Require the selected spacing-error sequence to agree entry by entry with `\tilde{s}_i`. There are `N` scalar equalities per subsystem. This links the explicitly bounded spacing sequence to the data-based trajectory.

### Input reconstruction

For every `i` in `\mathbb N_1^n`, apply `U_{i,\mathrm f}` to `g_i` and require the resulting sequence to agree entry by entry with `u_i`. There are `N` scalar equalities per subsystem. This links the chosen future accelerations to the same trajectory coefficients used for prediction.

### Inherited affine coefficient domain

For every `i` in `\mathbb N_1^n`, require `g_i` to belong to `\mathbf{Dom}(f_i)`. Membership means that applying `A_{g_i}` to `g_i` must reproduce every entry of `b_{g_i}`.

For all subsystems, this exactly reproduces the past input measurements through `U_{i,\mathrm p}` and `u_{i,\mathrm{ini}}`, and the past reference measurements through `E_{i,\mathrm p}` and `\epsilon_{i,\mathrm{ini}}`. For the first subsystem only, it additionally requires `E_{1,\mathrm f}` applied to `g_1` to reproduce `0_N`, enforcing the selected head-reference forecast. Subsystems in `\mathbb N_2^n` receive no independently fixed future reference. The historical output mismatch is penalized in the objective; no exact past-output matching equality is imposed.

### Spacing indicator finite-cost domain

For every `i` in `\mathbb N_1^n` and every horizon position `k` from one through `N`, require the corresponding entry of `\tilde{s}_i` to be at least `\tilde{s}_{\min}` and at most `\tilde{s}_{\max}`, with both endpoints allowed. This is exactly membership in `\mathcal C_s`, the finite-cost domain of `\mathcal I_s`. Together with spacing-error reconstruction, it keeps predicted physical CAV spacing within `s_{\min}` and `s_{\max}`. This box is imposed once through the indicator domain, rather than duplicated as a separate output-bound formulation.

### Input indicator finite-cost domain

For every `i` in `\mathbb N_1^n` and every horizon position `k` from one through `N`, require the corresponding entry of `u_i` to be at least `a_{\min}` and at most `a_{\max}`, with both endpoints allowed. This is exactly membership in `\mathcal C_u`, the finite-cost domain of `\mathcal I_u`. It enforces acceleration limits throughout the horizon. The domain is imposed once and is not replaced by a large finite objective penalty.

## Data premises and formulation scope

For every subsystem, `u_i^{\mathrm d}` must be persistently exciting at the order obtained by adding `T_{\mathrm{ini}}`, `N`, two, and twice `m_i`. Persistent excitation means that the input Hankel matrix at that depth has full row rank. The required lower bound on `T_i` is obtained by doubling that order and subtracting one. The length requirement does not replace the rank requirement. These are fixed-data premises rather than additional constraints on the decisions.

The separate exact linear trajectory representation assumes controllability and observability. Its uniqueness conclusion additionally requires `T_{\mathrm{ini}}` to be at least two plus twice `m_i` for the subsystem concerned. These conditional premises are not added as decision constraints of the selected regularized model. Equal offline data lengths and centralized-versus-local data-consistency hypotheses are not required here.

The local feasible input set `\mathcal U_i` is the acceleration box. The local feasible output set `\mathcal Y_i` requires the CAV spacing entries selected by `P_i` to satisfy the spacing-error box. The aggregate sets `\mathcal U` and `\mathcal Y` are assumed consistent with these local sets: the aggregate trajectories `u` and `y` are admissible exactly when all corresponding local trajectories are admissible. This consistency introduces no additional aggregate restriction.

No independent decisions for eliminated outputs, references, or mismatch slack are added. ADMM penalties, dual variables, algorithmic stopping rules, vehicle-dynamics equations, and simulation procedures are outside this optimization formulation.

## Retained definition qualifications

The literal retained stage-weight definition lists `m_i` velocity weights, although each local output includes the CAV velocity and `m_i` HDV velocities. It is therefore incompatible with the stated output dimension. The literal coefficient-cost notation also uses `Q_i` without an explicit horizon lift and includes `R_i` without separately defining it. Some retained summary wording describes the output-weight conflict as unresolved, whereas the detailed parameter definitions and selected objective explicitly adopt the implementation-supported stage weights and horizon construction described above. That explicit complete variant is used here. It is not claimed to be algebraically equivalent to a dimensionally incompatible literal matrix expression.

The antecedent definition of `J_i` reverses the argument order of `V_i`; the explicit `f_i` determines the selected objective. The antecedent slack declaration allows only one-more-than-`m_i` historical components per sample, while the output data and reconstructed mismatch contain two-more-than-`m_i`. The inconsistent declaration is not imposed on the eliminated `\sigma_{y_i}`. The spacing indicator uses the spacing-error variable `\tilde{s}_i` despite an antecedent prose occurrence without the tilde. These qualifications do not add decision variables or constraints.
