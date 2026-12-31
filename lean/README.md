# Lean model checker

For versioned input domains, observation rules and reference repairs, see
[source comparisons](whole/source_profiles/README.md). This opt-in check produces
an independent, non-scoring receipt and leaves the public strict graph intact.

Run from a Git clone with history. Use Linux, Git, Python 3.12, Lean 4.8.0
and mathlib4 v4.8.0 with compiled dependencies. With `elan` installed,
the following prepares an isolated directory and checks a public example.

```sh
git clone --filter=blob:none --sparse https://github.com/ORTOPIA/ORtopia-bench.git
cd ORtopia-bench
git sparse-checkout set lean
python3 lean/prepare.py ../checker
cd ../checker
git clone --depth 1 --branch v4.8.0 https://github.com/leanprover-community/mathlib4.git mathlib
(cd mathlib && lake exe cache get)
export RCO_MATHLIB_ROOT="$PWD/mathlib"
export LEAN_BIN="$(cd lean && elan which lean)"
python3 lean/evaluate.py P0450 lean/whole/examples/P0450.json --out receipt.json
```

`prepare.py` exports the committed checker and the [reviewed references](https://github.com/ORTOPIA/ORtopia-bench/tree/cbaa294fda349fb3542107937ab6395228ea0a23)
to a new directory. These include the revised P0001 and P0210. The proof
scope for 34 later edits to the benchmark remains the cited revision.
Use the exported statements and schemas for these checks.

### Range and branch expressions in whole-model-1

| Expression | Type and argument order |
| --- | --- |
| `["range", f]` | The image of a function as a set, using Lean's `Set.range`. |
| `["finsetRange", n]` | The finite set of natural numbers smaller than `n`. For use with `sumIn` and `prodIn`. |
| `["listRange", n]` | The ordered list of natural numbers smaller than `n`. For use with `mapList`. |
| `["sumCases", left, right, value]` | Apply `Sum.elim` to the left handler, the right handler and then the sum value. |

On a type error, `whole.typed_recovery.recover` can propose a separate
candidate and an ordered change log. Keep the original and check the new
submission with the public evaluator. A review flag identifies an assumption
to compare with the source formulation before using any result.

For R20, `r20_solver_search` records the bounded graph search against the
R20 reference modules. A strict separation still requires a business review.
For pinned proof retries, `additional_proof_retries` records the first error
and the outcome of each attempted adaptation. The original theorem statement
and the Lean axiom audit apply to every successful retry.

```sh
python3 lean/evaluate.py --list
python3 lean/evaluate.py P0450 --input --out problem.json
python3 lean/evaluate.py P0450 --schema --out schema.json
python3 lean/evaluate.py P0036 --interface r20 --example --out example.json
python3 lean/evaluate.py P0036 example.json --interface r20 --replay-proofs --out receipt.json
python3 lean/evaluate.py --batch submissions --jobs 2 --replay-proofs --receipts receipts --out summary.json
```

Submit UTF-8 JSON, one `Pxxxx.json` per problem in batch mode. Use the same
interface for export and evaluation. For transcription checks add `--original`
with the original JSON file or directory. Reviewed proofs require matching
inputs. Inspect `unified_check.graph` for the public model, `statement` for
the problem statement, and `graph_under_interpretation` together with
`review_scope` for a particular interpretation. Unknown or ungraded results
do not establish a discrepancy.

## Solver-assisted proof search

On an unresolved, typechecked fixed `WholeReference` with mathlib, the
default checker also tries the following rules. No change to the submission
format or extra solver installation is needed.

- Prove both transfers after normalizing guards, linear bounds, finite sums
  and the objective. Turn a saturated sum of binary indicators into component
  inequalities. Instantiate conditional reference facts at the current
  decision only after proving the premise from the source constraints.
- Prove recursive state agreement by induction when two argument orders
  differ. For linear dynamics with simplex weights, reduce all convex
  combinations to matrix words of **arbitrary** length. This reduction
  requires proof that the matrix family is nonempty.
- Propose small inputs by propagating domains and branching on constrained
  fields. Prove the original input predicate, produce one feasible decision
  with its exact value, then exclude every matching lift on the other side.
  If the submitted plan is a projection, decompose a hypothetical lift
  and eliminate its public component while leaving its auxiliary data free.
- Explore alternative interpretations on small abstract domains. For example,
  two states with identical observations can distinguish a decision depending
  on hidden state from one determined by observations. A refutation under
  these formal inputs still needs a separate check of its business meaning.
- Use the exact indices of admitted proposals to vary a predicate or a
  cost field. Also try empty inner sums with inhabited outer indices.
  If none were admitted, try repairing a zero-valued table.
  Every changed input must satisfy the original domain in a new Lean proof.
- For higher-order policies, try applying a supplied function to a zero
  vector and evaluating abstract operators at a point. Constant functions
  can hide discrepancies in the arguments to an operator. Such a witness
  only addresses the stated formal assumptions about the operator.
- Relate conditional binary assignments to finite cardinality constraints.
  Normalize integer bounds, zero diagonal terms and nonnegative square
  roots. For a projected prefix maximum, prove the recurrence by induction
  and check that every feasible lift yields the advertised value.
- For rows with exactly one eligible selection, compare aggregate product
  bounds with individual implications. The proof uses the input condition
  on eligible coefficients and checks both directions. Derive zero
  assignments from nonnegative demand caps and normalize grouped sums,
  absolute values and Boolean implications.
- Check whether an observed Boolean plan exposes a coordinate outside a
  reference mask. The witness must prove feasibility and exclude every
  reference lift using that coordinate. This uses one feedback slot.
- Repack an extended record as a tuple of the same public and private
  fields, and back again. Prove the row conjunctions after distributing
  universal quantifiers. For eligible Boolean pairs, first prove eligibility
  from the selected rows, then rewrite filtered sums and ordering constraints.
- For projected submissions, try changing just one public coordinate at a
  time. A zero auxiliary assignment can exhibit feasibility on the submitted
  side. Refuting the other side requires excluding all matching decisions.
  For enumerated inputs, also probe a different case of the input type.
- For compatible public plan types, attempt the forward implication,
  reverse implication and value identity as separate Lean declarations.
  The `sections.components` fields record successful proofs only. A false
  flag means the tactic did not finish a proof. Even three true flags
  still require a checked joint graph theorem and matching objective sense.
- If one model compares every pair against a threshold and the other uses
  strict index ordering, test whether the reference input predicate allows
  a diagonal entry above that threshold. The candidate transport graph
  must still be separated at a feasible decision in Lean.

When attempted, the rules and Lean source hashes appear under
`additional_counterexamples.rules.fixed.solver_search`. The zero-based
`separation.witness_index` refers to a constraint-directed proposal.
`profiles.witness_index` and `feedback.witness_index` index the corresponding
`profiles` arrays. The `admitted_indices` of each block are zero-based.
The legacy `witness_seed` still identifies an ordinary scalar seed.
Each of these three optional blocks uses at most one eighth of the seed
budget (up to 12 of 32 in total). Each extra Lean process has up to 45
seconds within the original per-submission deadline. Timeouts and failed
attempts supply no evidence. Every result goes through the regular Lean
axiom audit and downstream interpretation checks. A legal input alone
proves nothing about equivalence.

The transfer search also handles Boolean guards, linked finite sums,
and nested auxiliary records. For renewal costs it can prove equality
on feasible plans by splitting the drift and using strict exponential
secant bounds before clearing denominators. Empty auxiliary codomains
are checked by producing an accepted input, a feasible reference plan,
and a proof that a required total function cannot exist. This last
certificate concerns the public interface, including its boundary cases.

Additional checks remove an eligibility mask only after deriving zero
values off the eligible set, translate unilateral deviations into row
replacements, and match conic certificates using finite sums and the
unique nonnegative square root. For exclusion cuts with natural-number
subtraction the search probes a zero-dimensional assignment, including
the original requirements on normalized weights and forbidden sets.

For scheduling constraints, the checker can eliminate a precedence
variable after proving that all starts and finishes lie within the
horizon. It verifies the big M bound for each gap, both orders of
movements, and the inactive cases. Capacity rules also use the output
balance to replace increments. Additional probes target fractional
count thresholds and public switches whose contributions are masked.

Time-dependent models have two additional separating probes. The first
uses a singleton world and evaluates each event there to test constraints
at the time origin. The second varies an entry above a triangular time
window in a public matrix. Both must establish input admission before
the proof of a missing plan can contribute a strict result.

The fixed pilot interface also supports record-to-plan transfers using
the original `Contract.asModel`. This route assumes no additional laws
for the supplied operations. Its receipts carry separate digests of the
compiled submission, contract, reference and Pilot module. An empty
column guard is redundant only when input admission supplies a witness
in every column. Lagged sums on finite horizons use a checked index
bound and preserve the supplied fallback value.

The strict pilot check may also instantiate `Pilot.Numbers` with matrices
or a capped integer product, proving any required subtraction laws.
These interpretations test whether a change of factor order or replacing
a product by repeated addition is valid for **all** allowed operations.
A counterexample here has no implication for models restricted to real
arithmetic. In particular, keep the business verdict unresolved.

Two other probes check resource ceilings indexed by an empty product
and variable costs of private completions of a single observed plan.
The latter needs two feasible lifts with unequal values and a unique
reference value at the same plan. It does not compare optimal values.

For the conditional allocation interface a unit-demand distribution
places its entire mass at index zero. A one-customer route can meet
service level one under either allocation convention. The shared
probe must disprove the existence of **any** matching convention, and
binds the same proof digest to both rows. On failure the independent
per-convention checks remain available.

On edge tables a singleton group can expose a public reverse edge that
is masked in the reference. This separates the exact plan graphs even
when symmetrizing the table would give the same undirected route.
The minimum-cut probe uses two vertices and one edge. It verifies
the cut condition for every subset and checks whether a retained
loop outside the edge list is visible in the public plan.

The complex recurrence transfer proves entrywise multiplication and
finite sums for real pairs, conjugate transpose, generator updates and
the modulus of the terminal trace. A bounded control is extended by zero,
with the terminal state kept at the final index. The two directions also
check the reconstructed risk, control penalty and observed schedule.

The eligibility probe changes a single Boolean input table. Both inputs
must satisfy reference admission. The proof transfers a reference plan
to a submitted lift, keeps that lift feasible with the same observation
after the switch and excludes the returned plan from the reference.
Submitted costs may depend on the flag. The syntactic check only selects
the tactic and never justifies reusing a lift.

Route transfers reconcile a recursive path cost with a left fold by
induction on the list, retaining both the starting node and the running
total. They compare distinct visits, filtered counts and connectivity
cuts before proving equality of the complete plan and value graphs.
For right folds the proof recovers the edge sequence and its cost in
reverse order. Counting each customer once in the joined list supplies
the per-trip distinctness condition. A projected multiset must match
the witness list before the reverse transfer can use it.
For a chain of timed visits, the accumulator carries the service time
at the previous customer. The transfer also checks the depot return,
loading slots, demand and occupancy of the half-open trip interval.
Dispatch transfers carry both elapsed time and service time, compare
the maximum arrival and sum of arrivals, and reconstruct future costs
from a single selected table entry. Nonnegative transit to the first
customer justifies starting the maximum at zero on nonempty routes.

For a finite horizon with rational observations, zero padding maps
paths into streams. Reindexing nonnegative sums transfers the laws
and the entire set of expected costs. Conditional equations at histories
of zero mass are proved from the support conditions.

Network probes check counts on inactive categories and balances
written with natural subtraction. A truncated difference can hide an
excess unit even with positive demand.
A closed timetable with a one-minute wait checks that incoming
trains and waiting arcs refer to the same platform. The proof reduces
each time sum to the unique slot of an active arc and verifies the
reference balance at every station throughout the horizon.
An ordinary rail service with a positive request also tests whether
the count of vehicles for an alternative mode must be zero.

An idle plan with one vehicle, one request and unit speed tests a
zero-length arc. If the submitted model requires strict progress
in time for every arc, Lean must exclude every auxiliary travel function.
For piecewise costs an offline unit tests whether a bounded segment
excludes a point on the first segment's extension. Admissibility of
the data and zero output on the reference graph are both checked.

For group assignments, an indicator sum equal to zero is equivalent
to an empty set of eligible choices. The proof retains the zero
constraints outside the mask and compares prices in either index order.
For transit parcels, legal boarding and alighting imply the route
order. Both directions remove the eligibility mask from quantities
only after establishing support. Each parcel still counts once at
each endpoint.

Storage schedules use a prefix-sum induction and bounds on each state
index to compare a total function with a finite table. Policy transfers
compare all feasible maximizers at a tied score before comparing the
secondary coordinates. Neither method needs an optimizer to exist.

Recursive real totals are related to finite sums by induction. The
group comparisons convert reciprocals to averages without cancelling
a denominator. For service costs the archived sum permutation is
instantiated with real addition and the resulting expression checked
against the submitted objective, including the diagonal.

An auxiliary Boolean product can be eliminated when three integer
inequalities force its value. The reverse proof checks every assignment
of the auxiliary table. Integer flow balances are cast to real balances
before the original and submitted constraints are compared.

For a positive-part constraint on a Boolean affine score, the checker
derives both interval bounds by summing termwise inequalities. It lifts
each plan with a sign indicator and proves the reverse direction for
either value of every auxiliary bit, including ties at zero. Arc counts
split into initial, internal and final arcs for both degrees and cuts.
For masked flow tables, probes check self-loops and disabled edges.
For conditional budgets a finite probability law can satisfy the overall
budget while one observable event exceeds its own share. These probes
must prove all input laws and exhibit a plan with no matching lift.

For sampled dynamics, a masked lookup can implement a zero-padded
Hankel row. The proof compares both in-range and out-of-range entries.
A separate transfer relates scalar recurrences to geometric convolutions,
including the position integral, interval guards and zero-input baseline.
Boundary probes compare the first transition to its initial value. A
two-path probe tests whether equal states after different histories
require equal decisions, with costs set to zero on both paths.
For double integrators, a triangular sum reconstructs position from
controls. Uniqueness of the trajectory is proved before comparing
disturbance constraints and the cost at all nonterminal dates.
For predecessor and successor guards the checker tracks existence
at the boundaries. Startup fees are transferred without minimizing
them so even a feasible nonminimal report contributes its full value.
For shared resources, local ordering flags can be reconstructed from
the assigned resources and the global order. Conversely the coverage
and linking rows force a global direction for each shared pair.
Additional probes check a fast unit's parent bid and actions after
termination. A difference on an unused coordinate separates the plan
graphs but alone says nothing about the optimum.
For minimum on/off durations, the checker counts both full and clipped
windows. Saturation of a sum of bounded terms recovers all individual
requirements. With unit total flow, natural counts are binary and can
be lifted to service indicators. For a nonempty finite set of deadlines
the proof also identifies the selected maximum with the supremum.
For batch assignments a positive block size identifies the unique
half-open interval containing each index. For inventory policies,
equality on observed prefixes and history measurability transfer
the decision rule, while the stock and debt recurrences determine
the projected trajectory through the last sale. A separate berth
probe checks the diagonal of each public ordering matrix with a
unit workload and one active crane. For shuttles, the first remaining
stop and the vehicle state distinguish passengers already on board
from those boarding now. The transfer also checks the active trips,
station transitions and the waiting cost.

In projected vehicle models, a last-stop timestamp can differ from
the departure time of the actual flight. A probe checks the public
time against the truck departure at launch. Other probes vary
deviations when all attached generators are offline, exchange paired
complementarity switches, and test an optimal pricing policy for a
type with zero prior mass. For a wrapper importing `SelectedModel`,
the switch proposal can inspect that implementation's field layout.
Lean still checks the original wrapper and its full input domain.
An endpoint probe realizes the required moments with two atoms and
proves uniqueness of the wholesale optimum on an entire interval
before comparing the reported sharing convention.
For discrete offers, a last-seat example checks whether the selected
action is compared with every nondominated alternative, in addition
to satisfying the revenue recursion.
Under simultaneous disruptions, the road-capacity probe checks a
dual bound against a primal flow on a link with two distinct endpoints.
It derives a contradiction only when the scenario actually requires
a nonnegative flow to fit into a negative capacity.

On a topologically indexed scenario tree, the probability recursion
stabilizes after at most the number of non-root nodes. The transfer
proves uniqueness of the auxiliary probability table, preservation
of path-indexed decisions and equality of the expected cost.
A separate probe checks whether a lifted schedule fixes the first
waiting time even when the public constraints permit a positive value.
For trade credit under uniform demand, a pair of bounds on the sales
integral proves that the retailer's response is optimal at the offered
prices. This tests whether a purchase on credit can leave cash unused.

For recognized structures, the fixed whole-model evaluator schedules
the bounded transfer and witness blocks before general simplification.
An inconclusive attempt falls through to the ordinary graph proof.
Both orders use the same single submission deadline, sample allowance
and kernel audit. The blocks run at most once per check.

In two-stage room schedules, positive durations force all extra
terminal starts to zero. With at most one active start per room,
the same finite window lemmas used for unit commitment turn a total
occupation bound into a per-slot bound in both directions.

For on-call staffing, the nested maximum, minimum and maximum are
attained. The proof bounds integer demands, constructs an admissible
call assignment and chooses a worst bill at each site's lower or
upper endpoint. This validates the supremum and infimum expressions
even at zero hours or zero costs.

On commitment trees, induction relates descendant paths to closed
sets of nodes. Period increments turn the two minimum-duration rules
into equivalent time windows. Strict power breakpoints justify the
inverse interpolation formula and its final-segment guard.

Two boundary probes use a stationary vehicle on a one-lane road and
a dispatch history before its first period. Each tests whether the
submitted constraints impose a requirement outside its intended domain.

For partitioned queues, consider zero extra partitions and identity
transitions. A geometric series bounds the partial sums defining the
service loss. A decision with one base bucket then separates a unit
weight constraint indexed only by the extra buckets.

On a road and air network the public truck order may also be visible
at a customer node. A two-arc truck route with a single drone sortie
tests the bound at this node. For inventory routes, the transfer
reconciles natural and real pass counts, subset cuts and lagged stock.

For freight pricing, a simple path visits each arc at most once.
This allows its list sum to become an incidence sum. A nonempty finite
frequency menu attains maximum waiting time. The transfer also checks
the capacity, outside option, competitor, prices and idle penalties.

For inventory pricing, a demand of the form `(1 + q)⁻²` gives an explicit
optimal intensity for every opportunity cost. The proof checks the
demand law and its optimizer. With no stock, the test distinguishes a
calendar-time guard from one that checks only a diagonal in seed and time.

A second probe uses one vehicle and two departure depots. A public load
on the unused depot tests the difference between quantifying over all
depots and quantifying over the image of the vehicle assignment.

The flight probe varies charge in a trailing empty slot while keeping
the physical round trip and requested times fixed. The fleet transfer
uses the node roles to exclude self-loops, then proves that the energy
and timing bounds on those loops follow from the other constraints.
For release queues, a unique lane and at most one release per item
relate first-in-first-out inequalities to their sums across lanes.

The two-leg delivery probe sets the flag for a forbidden self-loop.
Even when the cost and flow sums ignore this arc, the flag may still
be visible in the public decision.

For advertising reach, the checker proves that the clipped binomial
weights give the same tail bound as the floor-based sum. It relates
the custom exponential series and inverse to real powers and checks
the expanded interpolation at the mean and the lower endpoint.

For the grid relaxation, the transfer matches constraint families
separately, including the trigonometric envelopes and vertex weights.
It moves fixed costs from bus sums to the corresponding generators.
Another probe checks whether public generation is zero on an offline unit.

Boundary cases include a direct service with identical endpoints
and a return depot with negative waiting time. For pickup and delivery
the checker keeps the state transition functions shared, proves each
update on a short route and rewrites the two folds with these equalities.
It can thus compare a completed leg's cost against the remaining cost
at the forecast time without repeatedly expanding the whole schedule.

For contracts with Gaussian observations the checker can distinguish
a second moment required at the chosen precision from one required at
every precision. The witness proves incentive compatibility, bounds
the expected payoff by changing the Gaussian variance and proves that
the squared commission has divergent integral at another precision.

For a cumulative uncertainty bound, a kernel trajectory can have a
negative second increment while both running totals are nonnegative.
The witness requires a noise parameter of −1/3. It only applies to an
input contract allowing that value. It establishes no discrepancy for
nonnegative noise alone.

Additional probes test which endpoint defines a connection, whether
the current step shifts a control window, whether a service row uses
the left limit, and whether the contract permits a zero closure price.
Only the declared input laws apply. A witness with a finish time before
the start, or a discrete interpretation of free operators, gives no
conclusion for applications that impose stronger assumptions.
The same precaution applies to terminal waiting times and to policy
normalization at inventory states outside the submitted guard.
For stochastic actions a one-point law and a singleton feasible set
test the initial decision even when there are no future stages.
Support, compactness, recourse and integrability are proof obligations.

Optional P0485/P0486 replays use `ORTOPIA_BROWNIAN_HOME` containing
`lean-4.36.0-rc2-linux/bin/lean` and a built `mathlib/` at
[6135ffb](https://github.com/leanprover-community/mathlib4/tree/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b).
P0485 also needs [brownian-motion](https://github.com/RemyDegenne/brownian-motion/tree/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f)
in `bm/` with `BrownianMotion.Gaussian.BrownianMotion` built. The checker
verifies the dependency hashes.

### Strict comparison with a structured original

`evaluate.py` accepts the same single-problem and batch commands for source
comparisons. Supply a `structured-math-1` original alongside its translation.
For a batch, both directories use `Pxxxx.json` names. Use new output paths.

```sh
python -B lean/evaluate.py P0034 models/P0034.json --strict-source --original originals/P0034.json --proof-dir proof-one --out one.json
python -B lean/evaluate.py --strict-source --batch models --original originals --jobs 16 --proof-dir proofs --receipts receipts --out batch.json
```

The Python API is `evaluate.evaluate_bytes(pid, raw, lean, original=original_bytes,
strict_source=True, proof_dir=out)`. The original and submission must match the
reviewed bytes. Changing a bound input requires reviewing the new translation.
For IDs without a registered source contract the usual native route still runs.
The default command keeps its original scoring rules.

For registered pairs the checker regenerates the model and reference in a fresh
directory. It checks the pinned inputs and compiled definitions, elaborates the
reviewed proofs, then audits `checkedStrictSource` and `checkedDecision`. The
label comes from Lean. A missing binding, compilation error or ambiguous output
produces an unverified receipt and a nonzero CLI exit. The command accepts no
candidate Lean code. The registry in `whole/strict_bridges/index.json` records
bindings and compilation order. It contains no verdicts.

The common proposition `SourceContract.Matches` asks whether an implementation
can satisfy the formal source requirements and match the entire public feasible
plan/value graph. `SourceContract.closed` proves the reduction for a fixed model.
`SourceContract.family_iff` proves the analogous reduction for every admitted
assignment of extra inputs. Read `strict_source.scope` in each receipt.

* `strict-family` requires coverage and the same graph for every legal extension.
* `projection-necessity` rules out any equivalent implementation that preserves
  the specified inputs, feasibility, observable outputs or objective values.
* `manuscript-projection` checks a reviewed requirement derived from specific
  original formulas. Check the cited formula IDs and `Manuscript.Preserves`.

A necessary condition can disprove equivalence. It cannot prove full equivalence.
The contract connecting mathematical prose to a Lean predicate remains a
reviewed modeling choice. A digest verifies identity only. These source
comparisons leave the original whole-model grade intact. In a mixed batch
`native_checked`, `source_verified` and `source_scope_counts` distinguish the
routes. For a reproducible audit retain the input files, proof directory,
receipts, Lean toolchain and corresponding mathlib checkout.

### Parameterized model checks

Use `python -B lean/check_parameterized.py P0034 model.json --compare-public --out audit-0034`
with an unused output directory. A `parameterized-math-1` file carries the usual
formula rows, annotations, sense and public bindings. Its ordered `extras` list
declares named inputs with a type and an English meaning. Each type may depend
on the public parameter, the public input and earlier external inputs. None can
read the decision. A value with a different public representation may specify
`value_type`, `observe` and `observe_type`. Omit `--compare-public` for private
observations or objectives. The compiler elaborates all rows and the observed
decision and value graph using the original public types.

A successful check produces `parameter-audit.json` with `scoring=false`.
The optional `samePairs` declaration states a comparison for the given external
inputs. Elaborating this declaration does not establish it. Use the normal
`evaluate.py` entry point to assess a closed public submission.

For open models with both `externalInputs` and `samePairs`, the checker can
replay a pinned proof against the freshly compiled `Parameterized.olean`.
The optional `family_evidence` record identifies the compiled module, public
reference, proof source, generated `FamilyGate.lean` and axiom audit by SHA256.
Check the gate's quantifiers. One example uses the same admitted public input
for every positive time bound. Another rules out every choice of the extra
parameters. Both concern the graph of feasible plans and values and leave
optimality open. An `input-domain-only` gate compares input conditions alone,
including empty intersections and proper restrictions. It cannot certify
pair equality or inequality.
An unsuccessful attempt produces no evidence. For closed submissions, the
separate `whole.pair_proofs` gate checks either direction against the complete
public graph and records the theorem and module bindings in the receipt.

For checked open models, `strict_extension` records a verified witness.
On the `typed-extension` scope the checker also attempts a second theorem,
`FullCheck.rejected`, in `FullCheck.lean`. The optional `strict_obstruction`
receipt identifies the library, source, witness and axiom log by SHA256.
The `strict-family` theorem refutes agreement over all admitted extra inputs.
A fixed convention on those inputs needs a separate check. The
`projection-necessity` theorem excludes any equivalent model that preserves
the stated input, feasibility, observable or value requirement. Review the
exact `Preserves` clause when using that evidence. Component and type-only
witnesses skip this stage. A missing receipt gives no verdict. These checks
leave closed submission scores unchanged.

For an ill-typed `whole-model-1` document, `whole.typed_recovery.recover` returns
a separate candidate and a change log. Pass `native=True` to produce
`finsetRange`, `listRange` and `finZeroElim` where their index types are known.
When a Pilot submission explicitly declares a binary indicator but spells it
as a real quadratic test, this mode can restore the explicit zero-or-one
constraint. Keep its change log. The two tests differ under truncated
subtraction. The separate `whole.pilot_numeric` route audits both an abstract
operator counterexample and a proof of the real graph for every dimension.
An abstract counterexample alone cannot settle the source-level question.
Review the changed terms and resubmit the saved candidate. A type correction
does not change the original receipt.
