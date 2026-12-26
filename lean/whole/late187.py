"""Supplemental Lean proof search for stochastic and dynamic models.

Each branch constructs transfers or an admitted separating instance, with
the actual submission in the goal. Failed branches backtrack. No status is
returned by Python. In particular an abstract probability predicate has
only the properties stated by the public input contract.
"""
from textwrap import indent, dedent

_IMPORTS = ("Mathlib.Tactic.NormNum", "Mathlib.Tactic.Linarith",
            "Mathlib.Tactic.Ring", "Mathlib.Algebra.BigOperators.Fin")
_CASES = {}


def _put(pid, body, helpers="", imports=(), fuel=1850000):
    code = dedent(body).strip()
    tactic = f"  | ortopia_try {fuel} =>\n" + indent(code, "    ") + "\n"
    _CASES[f"P{pid:04d}"] = (_IMPORTS + tuple(imports), "\nopen WholeReference\nopen scoped BigOperators\n" +
                            dedent(helpers).strip() + "\n", tactic)


def _equal(pid, equivalent, value="rfl", helpers="", **options):
    # Explicit graph witnesses prevent an objective check being skipped.
    _put(pid, """
apply Pilot.Finding.equivalent
intro p
have ok : ∀ (d : GInput p) (x : GPlan p), (gold p).accepts d →
    ((gold p).feasible d x ↔ (submitted p).feasible d x) := by
  intro d x hd
""" + indent(dedent(equivalent).strip(), "  ") + """
have price : ∀ (d : GInput p) (x : GPlan p), (gold p).accepts d → (gold p).feasible d x →
    (gold p).value d x = (submitted p).value d x := by
  intro d x hd hx
""" + indent(dedent(value).strip(), "  ") + """
apply PlanGraph.equivalentOfTransfers
· rfl
· exact fun d hd x hx => ⟨x,(ok d x hd).mp hx,rfl,(price d x hd hx).symm⟩
· intro d hd x hx
  have h := (ok d x hd).mpr hx
  exact ⟨x,h,rfl,price d x hd h⟩
""", helpers, **options)


def _witness(pid, dim, data, plan, admission, side, exclude, *, reverse=False, helpers="", **kwargs):
    # Input validity and feasibility are separate subgoals. For an identity
    # public plan the candidate's opposing witness is forced by observation.
    method = "refOnly" if reverse else "candOnly"
    _put(pid, f"""
apply Pilot.Finding.different
intro allModels
let param : GParam := {dim}
let incident : GInput param := {data}
let policy : GPlan param := {plan}
refine PlanGraph.{method} (a := gold param) (b := submitted param)
  incident policy ?_ ?_ ?_ (allModels param)
·
""" + indent(dedent(admission).strip(), "  ") + """
·
""" + indent(dedent(side).strip(), "  ") + """
· rintro ⟨other,valid,hplan,hvalue⟩
  change other = policy at hplan
  subst other
""" + indent(dedent(exclude).strip(), "  "), helpers, **kwargs)


# P0532. The unit-square normalization is a separate premise from the
# abstract probability predicate. No BorelUnit members are required.
_witness(532, "()", "⟨fun _ => False, fun _ => 0, fun _ => True, fun _ _ _ => 0⟩",
         "⟨fun _ => 0⟩", "trivial", "exact ⟨trivial,fun _ h => False.elim h⟩",
         "exact zero_ne_one valid.2.1")

# P0533. Finite first moments for a marginal do not imply the independent
# finiteJointFirst predicate on an abstract coupling under this contract.
_witness(533, "⟨1, Unit⟩",
         """⟨fun _ => 1, fun _ => 0, fun _ _ => 1, 1/2, 1, fun _ => 0,
    fun _ => True, fun _ => 0, fun _ _ _ => True, fun _ => True,
    fun _ => True, fun _ => True, fun _ => True, fun _ => False,
    fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩""", "⟨fun _ => 0⟩",
         """
refine ⟨⟨by decide,by norm_num [incident],by norm_num [incident],zero_lt_one,trivial⟩,
  ⟨fun _ => zero_le_one, ?_⟩, fun _ _ => rfl, ?_,trivial⟩
· simp [incident, param, Fin.sum_univ_one]
· rintro v ⟨i,hi⟩
  have nz : v 0 ≠ 0 := by simpa only [Fin.eq_zero i] using hi
  simpa [incident,param,Fin.sum_univ_one] using mul_self_pos.mpr nz
""",
         "exact ⟨trivial,trivial,(),trivial,fun _ _ => ⟨rfl,rfl⟩,zero_le_one⟩",
         "obtain ⟨_,_,bad,_⟩ := valid.2\nexact bad")

# P0534. The filtration predicates in the contract do not imply closure
# under every predicate of the stopped exercise indicator. The constant
# false exercise event passes when the constant true event does not.
_witness(534, "⟨2, Unit, Unit⟩",
         """⟨1,1, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ f => ¬f (),
    fun _ => (), fun _ _ _ _ => True, fun _ _ _ _ => True⟩""", "⟨fun _ _ => False⟩",
         "exact ⟨⟨by decide,zero_lt_one⟩,fun _ _ => le_rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl⟩,trivial,trivial⟩",
         "exact ⟨fun _ _ _ h => False.elim h.1,fun _ h => h,fun _ _ _ _ => Iff.rfl⟩",
         "exact valid.2.1 0 (fun _ => True) trivial", reverse=True)

# P0531. Outside the nonnegative time axis the reference fixes both
# control processes at zero. Compare the full observed paths.
_witness(531, "⟨Unit⟩",
         """⟨1,1,0,0,0,0, fun _ => 0, fun _ => 0, fun _ _ => 0,
    fun _ => True, fun _ => True, fun _ => True, fun _ => True,
    fun _ _ _ => True, fun _ _ => True, fun _ => 0, fun _ _ => 0, fun _ => 0, fun _ _ _ => True⟩""",
         "⟨fun _ _ => 1,fun _ _ => 0⟩",
         "exact ⟨⟨zero_lt_one,zero_lt_one,le_rfl,trivial⟩,⟨trivial,fun _ _ _ _ => le_rfl,fun _ _ => rfl⟩,trivial,trivial,trivial,rfl,fun _ => le_rfl⟩",
         "exact ⟨fun _ _ => ⟨trivial,trivial⟩,fun _ => ⟨fun _ _ _ => le_rfl,fun _ _ _ => le_rfl,fun _ _ => zero_le_one,fun _ _ => le_rfl⟩,trivial⟩",
         "exact one_ne_zero (((valid.2.1 () (-1)).1 (by norm_num)).1)")

_equal(543, """
constructor
· rintro ⟨symm,measure,psd,rank⟩
  refine ⟨measure,symm,psd,?_⟩
  intro i j k l
  exact_mod_cast rank i j k l
· rintro ⟨measure,symm,psd,rank⟩
  refine ⟨symm,measure,psd,?_⟩
  intro i j k l
  exact_mod_cast rank i j k l
""")

_equal(541, "exact Iff.rfl", """
have step (w : ℝ) : d.discount * w = w * d.discount := mul_comm _ _
simp only [gold, submitted, WholeReference.model, step]
""")

# The stock balance for P0515 is almost sure, but the proposed lift into a
# stock-indexed pricing rule requires the initial equality on every history.
_put(515, """
apply Pilot.Finding.different
intro eqv
let p : GParam := ⟨1,1,Unit,Bool⟩
let d : GInput p := ⟨fun _ => 0,fun u => ∀ i, 0 ≤ u i,fun _ _ => 0,fun _ _ _ _ => 0,
  fun _ _ _ => (),fun _ w _ _ => if w then 0 else 1,
  fun _ event => event true,fun _ f => f true⟩
let x : GPlan p := ⟨fun _ _ => 0⟩
refine PlanGraph.refOnly (a := gold p) (b := submitted p) d x ?_ ?_ ?_ (eqv p)
· exact ⟨by decide,by decide,fun _ => le_rfl,fun _ h i => ⟨h i,le_rfl⟩⟩
· unfold gold WholeReference.model
  simp [d,x,p]
· rintro ⟨y,hy,_,_⟩
  have h := hy.2.2.2.1 false 0
  exact one_ne_zero h
""")

# Off-path prices and realized prices are different sets of coordinates.
_witness(516, "⟨1,Bool,Unit⟩", """⟨0,1,0,0,0,fun _ => 0,fun _ _ => 0,true,
    fun _ _ _ _ => true,fun _ _ _ _ => 0,fun _ _ _ _ => true,fun _ _ f => f (),
    fun _ _ event => event ()⟩""", "⟨fun h => if h then 0 else 2, fun _ => 0⟩",
         "exact ⟨by decide,le_rfl,zero_lt_one⟩",
         "unfold gold WholeReference.model\nsimp [incident,param,policy]",
         "have h := (valid.1 false).2\nchange (2:ℝ) ≤ 1 at h\nnorm_num at h", reverse=True)

# The draw exactly equal to link distinguishes < from ≤ without extrapolation.
_witness(517, "⟨1,1,Unit,Unit⟩", """⟨1,1,2,0,-2,-1,1,-3,-1,fun _ => 1/2,
    fun _ _ => 1/2,fun _ _ _ => (), fun f => f (), fun event => event ()⟩""",
         "⟨fun _ => 1,fun _ _ => 1,fun _ _ => False,fun _ _ => 1⟩",
         "norm_num [gold,WholeReference.model,incident,param]",
         "exact ⟨fun _ => ⟨le_rfl,by norm_num [policy,incident]⟩, fun _ _ _ => rfl, fun _ => ⟨rfl, fun i => ⟨iff_of_false id (fun h => lt_irrefl _ h.2),fun h => False.elim (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.zero_le _)) h)⟩⟩⟩",
         "exact (valid.2.2.2.1 () 0 0).mpr ⟨by decide,le_rfl⟩", reverse=True)

# Conditional demand, initial stock and the order process agree at world
# true. At the zero-mass world the pointwise initial equation is stronger.
_witness(519, "⟨Bool⟩", """⟨1,1,1,0, fun _ _ => 0, fun _ w _ => if w then 0 else 1,
    fun _ _ _ => 0,fun _ _ f _ => f true,fun n f => ∑ i ∈ Finset.range n, f i,
    fun f => f 0,fun event => event true,fun f => f true⟩""", "⟨0⟩",
         "simp [gold,WholeReference.model,incident,param,Finset.sum_range_succ]",
         "unfold gold WholeReference.model\nsimp [incident,param,policy]",
         "exact one_ne_zero (valid.2.1 false).1", reverse=True)

# The public power oracle is not constrained at a zero base. A single
# event already distinguishes the extra discount override in the candidate.
_witness(526, "⟨Unit,Unit,1,1⟩",
         """⟨(),1,0,0,fun _ _ => False,fun _ => 1,fun _ _ => True,fun _ _ => True,
    fun _ _ => 0,fun _ _ _ _ => (),fun _ _ _ => (),fun _ _ => 1,
    fun f => f 0,fun f => f ()⟩""",
         "⟨fun _ _ _ => 0⟩",
         """refine ⟨⟨zero_le_one,le_rfl,zero_lt_one⟩,fun _ => zero_le_one,?_,fun _ _ _ h => False.elim h.1⟩
intro f
exact ⟨rfl,fun _ => Subsingleton.elim _ _⟩""",
         "simp [gold,WholeReference.model,incident,policy,param]",
         "unfold gold WholeReference.model submitted at hvalue\nnorm_num [incident,policy,param] at hvalue",
         reverse=True)

# Marking the joint order and start event visible need not imply a visible
# unmarked start when no closure axiom for visibleEvent is in the contract.
_witness(527, "⟨Bool⟩", """⟨1,1,1,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,
    fun _ _ => True,fun f => f true,fun _ => True,fun _ _ => True,fun _ _ => True,
    fun _ _ => True,fun _ _ _ => True,fun _ _ => True,fun _ _ => True,
    fun _ e => ¬ (e true ∧ e false), fun f => f 0,fun _ => True⟩""",
         "⟨fun w i => if w then i else i+1,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩",
         "exact ⟨⟨zero_lt_one,zero_lt_one,zero_lt_one⟩,⟨trivial,trivial,trivial,trivial⟩,trivial⟩",
         """
refine ⟨?_,trivial,trivial,trivial,trivial,trivial⟩
intro t _
refine ⟨trivial,trivial,?_⟩
intro i j h
have hi : i = j := h.1.1
have hj : i+1 = j := h.2.1
omega""",
         "exact (valid.2.2.1 0 le_rfl).2.2.1 0 ⟨le_rfl,le_rfl⟩")


# One-zone, zero-radius path is legal in the reference.
_witness(500, "⟨Unit,1⟩",
         """⟨(),(),1,fun _ => 1,fun _ => 1,fun _ => 1,fun _ _ => 1,fun _ _ => 1,
    fun _ _ => 0,fun _ => True,fun f => f (),fun _ _ _ _ => 1,fun _ _ _ _ => 0⟩""",
         "⟨fun _ => 1,fun _ _ => 0,fun _ _ => 1,fun _ _ => 1⟩",
         "norm_num [gold, WholeReference.model, incident, param]",
         "unfold gold WholeReference.model\nnorm_num [incident,param,policy]",
         "exact (lt_irrefl (0:ℝ)) (valid.2.2.2.2.2.1 () 0)", reverse=True)

# The input's integral functional is abstract, without a support axiom.
# Evaluating at -1 distinguishes an unmasked discount from the half-line
# indicator. These are *public-domain* obstructions, not no-arbitrage claims.
_witness(506, "⟨1,Unit,Unit,ℝ⟩",
         """⟨1,fun _ => 1,fun _ _ => 1,fun _ _ _ _ => 0,fun _ e => e (),
    fun _ _ => True,fun _ => True,fun _ f => f (),fun f => f (-1)⟩""",
         "⟨(),fun _ _ _ => 1⟩",
         "norm_num [gold,WholeReference.model,incident,param,Fin.sum_univ_one,Fin.eq_zero]",
         "unfold gold WholeReference.model\nnorm_num [incident,param,policy,Fin.sum_univ_one]",
         """
unfold submitted gold WholeReference.model at hvalue
norm_num [incident,param,policy,Fin.sum_univ_one] at hvalue
exact (Real.exp_pos 1).ne hvalue
""",reverse=True,imports=("Mathlib.Analysis.SpecialFunctions.Exp",))

_witness(507, "⟨1,Unit,ℝ⟩",
         """⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 1, fun _ => 1,
    0,1,fun _ => True,fun _ _ _ _ _ _ => 1,fun f => f (-1),fun f => f ()⟩""",
         "⟨fun v i => min (v i) 0⟩",
         "norm_num [gold,WholeReference.model,incident,param,Fin.sum_univ_one]",
         """refine ⟨trivial,fun v => ⟨fun i => min_le_left _ _,?_⟩⟩
simp [policy,param, Fin.sum_univ_one]""",
         """
unfold submitted gold WholeReference.model at hvalue
norm_num [incident,param,policy,Fin.sum_univ_one] at hvalue
exact (Real.exp_pos 1).ne hvalue
""",reverse=True,imports=("Mathlib.Analysis.SpecialFunctions.Exp",))

# A one-agent graph is admitted by the reference. The terms following
# pay monotonicity existentially quantify the continuation values. The
# impossibility proof excludes *all* candidate continuations.
_put(508, """
apply Pilot.Finding.different
intro eqv
let p : GParam := ⟨1,Unit⟩
let d : GInput p := ⟨1,0,0,0,1,0,0,0,(),fun _ _ => False,fun _ => True,
  fun _ => True,fun _ => True,fun _ => True,fun f => f,fun _ _ => 0,
  fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0⟩
let x : GPlan p := ⟨fun _ _ => 1,fun _ _ => 0⟩
refine PlanGraph.refOnly (a := gold p) (b := submitted p) d x ?_ ?_ ?_ (eqv p)
· norm_num [gold,WholeReference.model,d,p]
· refine ⟨fun _ => ⟨trivial,trivial,trivial⟩,?_,fun _ _ => 0,fun _ _ _ => 0,?_⟩
  · norm_num [d,p,x,Fin.sum_univ_one]
  · norm_num [d,p,x,Fin.sum_univ_one]
· rintro ⟨y,hy,_,_⟩
  unfold submitted at hy
  norm_num [d,p] at hy
""")

# A workload jump at start keeps pre-work zero without setting work itself
# to zero. Marginal v ↦ 1-v is self-inverse on the full price interval.
_witness(509, "⟨Unit, Unit⟩", """⟨1,1,fun z => z,fun z => 1-z,fun z => 1-z,fun z => z,
    (),fun _ _ => (),fun _ _ => 0,fun _ => True,fun _ => True,fun _ f => f (),
    fun _ _ => 0,fun _ f => f (),fun f => f 1⟩""",
         "⟨fun _ => 0,fun _ => 1⟩",
         """
simp only [gold,WholeReference.model,incident]
refine ⟨by norm_num,?_,?_⟩
· rintro t ⟨h1,h2⟩
  exact ⟨h1,by linarith,by linarith,by ring⟩
· rintro t ⟨h1,h2⟩
  exact ⟨by linarith,by linarith,by ring⟩""",
         "unfold gold WholeReference.model\nnorm_num [incident,param,policy]",
         "exact one_ne_zero valid.2.1.1",reverse=True)

# Pull the effort incentive constraints apart and recombine across the
# two hiring regimes. No claim about either unused wage process.
_equal(510, """
constructor
· rintro ⟨⟨good,gr⟩,bad,absent,ic⟩
  refine ⟨⟨good,?_⟩,?_,gr,fun h => (bad h).2,?_⟩
  · split
    · next h => exact (bad h).1
    · next h => exact absent h
  · intro e he
    exact ⟨(ic e he).1,fun h => ((ic e he).2.1 h).2.1⟩
  · intro e he
    split
    · next h => exact ⟨((ic e he).2.1 h).2.2,((ic e he).2.1 h).1⟩
    · next h => exact (ic e he).2.2 h
· rintro ⟨⟨good,regime⟩,ic,gr,br,cross⟩
  refine ⟨⟨good,gr⟩,?_,?_,?_⟩
  · intro h
    exact ⟨by simpa only [if_pos h] using regime,br h⟩
  · intro h
    simpa only [if_neg h] using regime
  · intro e he
    have hc := cross e he
    refine ⟨(ic e he).1,?_,?_⟩
    · intro h
      rw [if_pos h] at hc
      exact ⟨hc.2,(ic e he).2 h,hc.1⟩
    · intro h
      rw [if_neg h] at hc
      exact hc
""")

# Additional revenue upper bound. The stopped-law input only constrains
# the rates, so a terminal operator need not satisfy a pricing formula.
_witness(511, "⟨Unit,Unit,Unit⟩",
         """⟨True,fun _ => True,1,1,0,0,1,2,1,2,fun _ _ => False,
    fun _ => True,fun _ => True,fun _ => True,fun _ => True,fun _ => True,
    fun _ _ _ _ => (),fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ _ => 2,
    fun _ _ _ _ => 0,fun _ e => e ()⟩""",
         "⟨fun _ => 0,fun _ => 0,()⟩",
         "norm_num [gold,WholeReference.model,incident,param]",
         "unfold gold WholeReference.model\nnorm_num [incident,param,policy]",
         "unfold submitted at valid\nnorm_num [incident,param,policy] at valid",reverse=True)

# Planned changes have no link to the switch-count oracle in the gold
# graph. Zero intensity, zero wages and no effective change expose the gap.
_witness(512, "⟨Unit,Unit⟩", """⟨1,0,1,0,0,1,1,1,0, fun _ => True,fun _ => True,fun _ => True,
    fun _ => True,fun _ _ => 0,fun _ _ => 0,fun _ => (),fun _ _ _ => False,
    fun _ _ _ => False,fun _ _ _ => 0,fun _ _ _ _ => 0,fun _ _ _ _ => 0,fun _ _ _ _ => 0,
    fun _ _ _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0,
    fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ f => f ()⟩""", "⟨fun _ => 0, fun _ => 1,fun _ => 0⟩",
         "norm_num [gold,WholeReference.model,incident,param]",
         "unfold gold WholeReference.model\nnorm_num [incident,param,policy]",
         "exact (by decide : ¬(1:ℕ) ≤ 0) (valid.2.1 ()).1", reverse=True)

# Nonnegative flow and impulse are distinct from a nonnegative payment
# coordinate unless decomposes relates all three.
_witness(513, "⟨Unit,Unit,Unit⟩", """⟨0,1,1,1,1,0,fun _ => 1,fun _ => True,fun _ => True,
    fun _ => True,fun _ => True,fun _ _ => 0,fun _ _ => 0,fun _ _ => 1,
    fun _ _ _ => 0,fun _ _ _ _ => 0,fun _ _ _ _ => 0,fun _ f => f ()⟩""",
         "⟨fun _ => -1,fun _ => ()⟩",
         "norm_num [gold,WholeReference.model,incident,param]",
         "exact ⟨trivial,trivial,trivial,fun _ => ⟨le_rfl,le_rfl⟩,fun _ _ => le_rfl⟩",
         "have h := (valid.2.1.2.2 ()).2\nchange (0:ℝ) ≤ -1 at h\nnorm_num at h", reverse=True)



# P0520 and P0521. Missing generations cannot simply be assumed to be
# ancestors. Prove the iteration bound including the root by induction.
_TREE = """
private theorem toGenerations {p : GParam} (d : GInput p) (hd : (gold p).accepts d)
    (i j : Fin p.nNode) :
    (∃ k : ℕ, k < d.stage i ∧
        Nat.rec (motive := fun _ => Fin p.nNode) i (fun _ z => d.parent z) k = j)
      ↔ d.ancestor j i := by
  obtain ⟨_,_,_,hr,_,bound,step,link,_⟩ := hd
  let it (z : Fin p.nNode) := Nat.rec (motive := fun _ => Fin p.nNode) z (fun _ w => d.parent w)
  have shift : ∀ z k, it z (k+1) = it (d.parent z) k := by
    intro z k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg d.parent ih
  suffices key : ∀ n i, d.stage i = n → ((∃ k, k < n ∧ it i k = j) ↔ d.ancestor j i) from key _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hn
    have start : 0 < d.stage i := (bound i).1
    rw [link i j]
    constructor
    · rintro ⟨_ | k,hk,e⟩
      · exact Or.inl e.symm
      · have h : i ≠ d.root := by
          intro bad
          rw [bad,hr] at hn
          omega
        have s := step i h
        exact Or.inr ⟨h,(ih (d.stage (d.parent i)) (by omega) (d.parent i)
          rfl).mp ⟨k,by omega,(shift i k).symm.trans e⟩⟩
    · rintro (rfl | ⟨h,a⟩)
      · exact ⟨0,by omega,rfl⟩
      · have s := step i h
        obtain ⟨k,hk,e⟩ := (ih (d.stage (d.parent i)) (by omega) (d.parent i)
          rfl).mpr a
        exact ⟨k+1,by omega,(shift i k).trans e⟩
"""

_equal(520, """
have mask : ∀ (i : Fin p.nNode) (c : Fin p.nColumn),
    (x.selectPlan i c = 0 ∨ d.available i c ∧ x.selectPlan i c = 1) ↔
     (if d.available i c then (x.selectPlan i c = 0 ∨ x.selectPlan i c = 1)
       else x.selectPlan i c = 0) := by
  intro i c
  by_cases h : d.available i c <;> simp [h]
unfold submitted gold WholeReference.model
dsimp only
simp only [toGenerations d hd, ← mask]
constructor
· rintro ⟨gr,s,one,r⟩
  refine ⟨fun i => ⟨gr i,s i,?_⟩,fun i j h a => ?_⟩
  · rw [← one i]
    apply Finset.sum_congr rfl
    intro c _
    rcases s i c with e|⟨h,_⟩
    · simp [e]
    · rw [if_pos h]
  · refine le_trans (le_of_eq ?_) (r i j h a)
    apply Finset.sum_congr rfl
    intro c _
    rcases s i c with e|⟨yes,_⟩
    · simp [e]
    · rw [if_pos yes]
· rintro ⟨s,r⟩
  refine ⟨fun i => (s i).1,fun i => (s i).2.1,fun i => ?_,fun i j h a => ?_⟩
  · rw [← (s i).2.2]
    apply Finset.sum_congr rfl
    intro c _
    rcases (s i).2.1 c with e|⟨yes,_⟩
    · simp [e]
    · rw [if_pos yes]
  · refine le_trans (le_of_eq ?_) (r i j h a)
    apply Finset.sum_congr rfl
    intro c _
    rcases (s i).2.1 c with e|⟨yes,_⟩
    · simp [e]
    · rw [if_pos yes]
""", """
apply congrArg (fun y : ℝ => (∑ i, d.probability i *
  ∑ a, d.expansionCost i a * x.grant i a) + y)
apply Finset.sum_congr rfl
intro i _
apply Finset.sum_congr rfl
intro c _
rcases hx.2.1 i c with e|⟨yes,_⟩
· simp [e]
· rw [if_pos yes]
""", _TREE)

_equal(521, """
have pos := hd.2.2.2.2.2.2.2.2.2.2.2.2.1
unfold submitted gold WholeReference.model
dsimp only
simp only [toGenerations d hd, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
constructor
· rintro ⟨a,r,b,t,e,c⟩
  refine ⟨fun i => ⟨a i,?_,t i⟩,r,fun i f => ?_,fun i h => (c i h).2⟩
  · split
    · exact (c i (by assumption)).1
    · next h => rwa [not_ne_iff.mp h]
  · exact (div_le_iff (pos i f)).mpr (by rw [mul_comm]; exact b i f)
· rintro ⟨s,r,b,c⟩
  refine ⟨fun i => (s i).1,r,fun i f => ?_,fun i => (s i).2.2,?_,fun i h => ⟨?_,c i h⟩⟩
  · rw [mul_comm]
    exact (div_le_iff (pos i f)).mp (b i f)
  · simpa using (s d.root).2.1
  · simpa [h] using (s i).2.1
""", """
unfold submitted gold WholeReference.model
dsimp only
simp only [toGenerations d hd, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
have single : ∀ g : Fin p.nNode → ℝ,
    g d.root = (∑ i, if i = d.root then g i else 0) := by intro g; simp
rw [single (fun i => d.probability i * ((∑ f, d.maintain (d.stage i) f *
    (∑ j, if d.ancestor j i then (x.acquire j f : ℝ) else 0)) +
    (∑ f, ∑ s, d.service (d.stage i) f s * x.allocate i f s)))]
simp only [← Finset.sum_add_distrib]
apply Finset.sum_congr rfl
intro i _
by_cases h : i = d.root <;> by_cases t : d.stage i = d.stages <;> simp [h,t] <;> ring
""", _TREE)



# P0525. The first voyage leg is admissible at index zero in one graph,
# yet every observation in the other forces zero at that same index.
# This is a public indexing distinction. A reindexing requires its own map.
_put(525, """
apply Pilot.Finding.different
intro allModels
let param : GParam := ⟨Unit,2⟩
let incident : GInput param := ⟨1,0,1,fun _ => 1,fun _ => 1,fun _ => 1,
    fun _ => 0,fun _ => 0,fun _ _ => 1,fun _ _ => 0,fun f => f (),
    fun _ _ f => f (),fun _ _ e => e (),
    fun a f => Nat.rec (motive := fun _ => ℝ) a f,fun _ => True⟩
let policy : GPlan param := ⟨fun i v y => if i = 0 ∧ v = 1 ∧ y = 0 then 1 else 0⟩
refine PlanGraph.refOnly (a := gold param) (b := submitted param)
  incident policy ?_ ?_ ?_ (allModels param)
· exact ⟨⟨by decide,zero_le_one,le_rfl,zero_le_one,le_rfl,le_rfl⟩,
    fun _ => ⟨⟨le_rfl,le_rfl⟩,rfl⟩, fun _ => ⟨rfl,fun _ => rfl⟩,
    fun _ _ => ⟨le_rfl,le_rfl⟩,rfl,fun _ => ⟨⟨le_rfl,le_rfl⟩,fun _ => ⟨le_rfl,le_rfl⟩⟩⟩
· refine ⟨?_,?_,?_⟩
  · intro i hi
    refine ⟨trivial,?_⟩
    rintro v y ⟨_,nonneg,cap⟩
    change 0 ≤ y at nonneg
    change y ≤ 1 at cap
    change max 0 (0-y) ≤ (if i.val = 0 ∧ v = 1 ∧ y = 0 then (1:ℝ) else 0) ∧
      (if i.val = 0 ∧ v = 1 ∧ y = 0 then (1:ℝ) else 0) ≤ 1-y
    rw [max_eq_left (by linarith : 0-y ≤ 0)]
    split
    · next yes => rw [yes.2.2]; norm_num
    · exact ⟨le_rfl,by linarith⟩
  · intro i v y h
    change (if i = 0 ∧ v = 1 ∧ y = 0 then (1:ℝ) else 0) = 0
    split
    · next bad =>
      rcases bad with ⟨rfl,rfl,rfl⟩
      norm_num [incident,param] at h
    · rfl
  · intro i
    have lt : i.val < 2 := i.isLt
    have cases : i.val = 0 ∨ i.val = 1 := by omega
    rcases cases with h | h <;> rw [h] <;> norm_num [incident,policy,param,Nat.rec]
· rintro ⟨other,valid,hplan,hvalue⟩
  have e := congrArg (fun y : GPlan param => y.purchase 0 1 0) hplan
  change (if ((1:ℕ) ≤ 0 ∧ 0 < param.nPort) ∧
    (incident.lowerPrice 0 ≤ 1 ∧ 1 ≤ incident.upperPrice 0) ∧ 0 ≤ (0:ℝ) ∧ 0 ≤ incident.capacity
    then other.purchase 0 1 0 else 0) = policy.purchase 0 1 0 at e
  norm_num [policy] at e
""")

# P0530. A continuous-push predicate is not required to hold of noise.
# Even the pointwise dynamics with state(t) = t satisfy both state bounds.
_witness(530, "⟨Unit,1⟩",
         """⟨0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
    fun _ => 0,1,1,1,fun _ _ => 1,fun _ => True,fun _ _ => True,fun _ t _ => t,
    fun _ _ t _ => t,fun _ _ _ _ => 0,fun _ => True,fun f => f 1 = 0,fun _ => True,
    fun _ _ => 0,fun e => e (),fun f => f (),fun _ _ => 0,fun _ => 0⟩""",
         "⟨fun _ _ => 0⟩",
         """
refine ⟨⟨by decide,zero_lt_one,zero_lt_one,zero_le_one⟩,
  fun _ => ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩,
  ⟨rfl,fun i h => False.elim (h (Fin.eq_zero i)),fun h => False.elim (lt_irrefl 1 h)⟩,
  ?_,fun i h => False.elim (h (Fin.eq_zero i)),fun i _ h => False.elim (h.1 (Fin.eq_zero i)),
  trivial,trivial⟩
norm_num [incident]
""", """
refine ⟨trivial,fun _ _ _ => ?_,⟨trivial,trivial⟩,fun _ => ⟨rfl,rfl,rfl,fun _ _ _ _ => le_rfl,rfl⟩,
  fun t h _ => ⟨h,?_⟩⟩ <;> norm_num [incident,policy]
""", "exact one_ne_zero (valid.2.1.2 0).1", reverse=True)



# P0487: the filtration is the pullback along a future-erasing map.
# Invariance plus product measurability = measurability on that pullback.
_equal(487, """
let mask (t : Fin p.periods) (w : Fin p.periods → ℝ) : Fin p.periods → ℝ :=
  fun i => if i < t then w i else 0
have meas : ∀ t, Measurable (mask t) := by
  intro t
  apply measurable_pi_lambda
  intro i
  by_cases hi : i < t
  · simp only [mask,if_pos hi]
    exact measurable_pi_apply i
  · simp only [mask,if_neg hi]
    exact measurable_const
constructor
· intro h t
  have hm : @Measurable _ _ (MeasurableSpace.comap (mask t) inferInstance) _
      (x.price t) := (h t).1
  refine ⟨?_,(h t).2,?_⟩
  · intro s hs
    obtain ⟨u,hu,e⟩ := hm hs
    rw [← e]
    exact meas t hu
  · intro w v hwv
    have m : mask t w = mask t v := by
      funext i
      by_cases hi : i < t
      · exact (if_pos hi).trans ((hwv i hi).trans (if_pos hi).symm)
      · simp [mask,hi]
    obtain ⟨u,hu,e⟩ := hm (measurableSet_singleton (x.price t v))
    have z : mask t v ∈ u := by
      change v ∈ mask t ⁻¹' u
      rw [e]
      exact rfl
    have z' : w ∈ mask t ⁻¹' u := show mask t w ∈ u from m.symm ▸ z
    rw [e] at z'
    exact z'
· intro h t
  refine ⟨?_,(h t).2.1⟩
  intro s hs
  refine ⟨(x.price t) ⁻¹' s,(h t).1 hs,?_⟩
  ext w
  change x.price t (mask t w) ∈ s ↔ x.price t w ∈ s
  rw [(h t).2.2 (mask t w) w (fun i hi => if_pos hi)]
""", """
let before (w : Fin p.periods → ℝ) (t : Fin p.periods) : ℕ :=
  ∑ i : Fin p.periods, if i < t ∧ x.price i w ≤ w i then 1 else 0
change (∫⁻ w, ENNReal.ofReal (max 0 ((∑ t : Fin p.periods, x.price t w *
    (↑(d.units - before w t) - ↑(if t.val+1 < p.periods then
      (d.units - before w t) - (if x.price t w ≤ w t then 1 else 0) else
      (d.units - before w t) - (if x.price t w ≤ w t then 1 else 0)))) - d.debt)) ∂d.joint) = _
unfold submitted
dsimp only
apply congrArg (MeasureTheory.lintegral d.joint)
funext w
apply congrArg ENNReal.ofReal
rw [max_comm]
congr 2
apply Finset.sum_congr rfl
intro t _
simp only [ite_self]
have count : (∑ i : Fin p.periods, if i.val < t.val ∧ w i ≥ x.price i w then (1:ℝ) else 0)
    = (before w t : ℝ) := by
  simp only [before,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Fin.lt_def,ge_iff_le]
rw [count]
simp only [Nat.cast_lt,ge_iff_le]
by_cases sold : x.price t w ≤ w t
· by_cases stock : before w t < d.units
  · have step : d.units - before w t = d.units - before w t - 1 + 1 := by omega
    have h := congrArg (fun a : ℕ => (a : ℝ)) step
    simp only [Nat.cast_add,Nat.cast_one] at h
    simp only [sold,stock,ite_true,and_self]
    rw [show (↑(d.units - before w t):ℝ) - ↑(d.units-before w t-1) = 1 by linarith,mul_one]
  · have z : d.units - before w t = 0 := by omega
    simp [stock,z]
· simp [sold]
""", helpers="open MeasureTheory\nopen scoped ENNReal", fuel=3900000)

# P0495: complete permits the empty list on a world without arrivals.
# No scalar utility can rescue a missing replay in the Unit-valued graph.
_witness(495, "⟨fun _ => 0⟩", """⟨[],fun _ => ⟨0,false⟩,[],[],[],[],1,1,1,1,1,0,0,1,1,0,
    fun _ => 0,1,1,fun _ _ => 0,0,0,1/2,fun _ _ => 0,
    by norm_num, by simp, by norm_num, fun _ i => Fin.elim0 i⟩""",
         "fun _ _ => []", "trivial", "exact fun _ _ => Or.inr rfl",
         "exact (lt_irrefl 0) (valid.2.1 true false).1", reverse=True)

# P0523: cancellation must be justified only for the two jump lengths.
# The common renewal denominator is kept under inverse even when zero.
_equal(523, """
constructor
· rintro ⟨a,b,c,d,e,f⟩
  exact ⟨a,b,c,d,e,sub_pos.mpr c,f⟩
· rintro ⟨a,b,c,d,e,_,f⟩
  exact ⟨a,b,c,d,e,f⟩
""","""
have pos : x.refill ≠ 0 := hx.1.ne'
have jump : x.trigger - x.retain ≠ 0 := (sub_pos.mpr hx.2.2.1).ne'
have fixed : ∀ a b t : ℝ, t ≠ 0 → a/t+b = (a+b*t)/t := by
  intro a b t ht
  rw [add_div,mul_div_cancel_right₀ b ht]
unfold submitted gold WholeReference.model
dsimp only
simp only [pow_two,neg_mul]
split
· rw [fixed _ _ _ pos,fixed _ _ _ jump]
  ring
· ring
""", fuel=3200000)



# Private-coordinate reconstruction. Each direction may choose a different
# lift. The three obligations are feasibility, public image and value.
def _transfer(pid, lift, project, defs, *, before="", after="", helpers="", finish="", imports=()):
    reductions = ", ".join(("gold", "submitted", "WholeReference.model", *defs.split()))
    def direction(witness, prep):
        return """intro d hd x hx
""" + (dedent(prep).strip()+"\n" if prep else "") + """refine ⟨""" + witness + """,?_,?_,?_⟩
all_goals try rfl
all_goals try simp only [""" + reductions + """] at hx hd ⊢
""" + (dedent(finish).strip()+"\n" if finish else "") + """
all_goals first | assumption | rfl | exact hx | (simp_all only [and_assoc,forall_and] <;> trivial)
"""
    _put(pid, """apply Pilot.Finding.equivalent
intro p
apply PlanGraph.equivalentOfTransfers
· rfl
·
""" + indent(direction(lift, before), "  ") + "·\n" + indent(direction(project, after), "  "),
         helpers, imports=imports, fuel=2600000)


# Reconstruct issued, en-route and forecast stop lists from the observable
# insertion ranks, never from the opposing private coordinates.
_transfer(483, """(x, issue d.initial d.observed x.current, fun v => (post v).pending,
  future, fun v => (post v).position, fun v j => j ∈ (post v).aboard,
  fun h v => price d.alpha (d.speed v) (post v).position (post v).aboard (future h v) 0)""",
          "x.1", "domain admissible nextFleet fresh fits issue",
          before="""
let post := nextFleet d x.current
let future := fun h => issue post (d.forecast h) (x.next h)
have rank := hx.1
have branch := hx.2
""",finish="""
all_goals try simp only [if_neg,ne_eq,not_not] at *
all_goals try first | exact ⟨rank,branch⟩ | exact ⟨hx.1,hx.2⟩
""")

# History-dependent pickup/dropoff plans hide the vehicle provenance.
# Reconstruct anchors down the parent chain, and only then issue the stops.
_transfer(484, "x.toPlan", "⟨x,anchor,issued⟩",
          "states inserted cost baseline tree",
          after="""
let anchor := fun h v => recoverAnchor d x (d.depth h) h v
let issued := fun h v => if v = x.vehicle h then
  inserted (anchor h v).pending (x.pickRank h) (x.dropRank h) (d.request h)
  else (anchor h v).pending
""",helpers="""
private def recoverAnchor {p : GParam} (d : GInput p) (x : GPlan p) :
    Nat → H p → V p → Anchor p
  | 0,_,v => d.initial v
  | n+1,h,v => match d.parent h with
    | none => d.initial v
    | some a =>
      let prev := recoverAnchor d x n a v
      let issued := if v = x.vehicle a then
        inserted prev.pending (x.pickRank a) (x.dropRank a) (d.request a)
        else prev.pending
      advance d a v prev.position prev.aboard issued (d.issue h-d.issue a)
""", finish="""
all_goals try simp only [recoverAnchor,List.length_append,List.length_cons,List.length_nil] at *
all_goals try first | exact hx.2 | exact hx.1
""")

# P0485. A workload drift is only observed inside the reachable interval.
# Copy the three stochastic processes, and project the policy before lift.
_transfer(485, "((gold p).observe d x,x.work,x.lower,x.upper)",
          "⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩",
          "WorkloadDiffusionScopes.model Set.mem_Icc",
          finish="""
all_goals try simp only [Set.mem_Icc,ge_iff_le,ite_and] at *
all_goals try
  apply WorkloadDiffusionScopes.Plan.ext
  funext v
  split <;> first | rfl | simp_all
""")

# P0486. Store the filtered chronological prefix, induced quote and total
# profit, so that the integrals refer to the same marked arrival path.
_transfer(486, """(x,fun w t => (sales d x w).filter (fun a => decide (a.1 ≤ t)),
  pathPrice d x,profit d x)""", "x.1",
          "admissible pathPrice legal profit salesThrough revenueThrough",
          finish="""
all_goals try simp only [List.filter_filter,List.map_map,Function.comp_apply] at *
all_goals try
  apply MeasureTheory.integral_congr_ae
  filter_upwards with w
  simp_all [pathPrice,profit]
""")

# P0488. The cost recursion takes history before stock in the reference;
# the target orders arguments by remaining periods, stock and pipeline.
_transfer(488, """((gold p).observe d x,fun n s pipe h => physical d x n h s pipe,
  fun n s pipe h => ∃ os : List (O p), os.length+n = horizon p ∧
     h = trace d x os [] 0 (fun _ => 0),
  fun q n s pipe => physical d (fun _ => q) n [] s pipe,
  sInf {q : ℝ | q ≤ d.upper ∧ average d q = benchmark d},benchmark d)""",
          "x.1","cost horizon benchmark",
          finish="""
all_goals try simp only [physical,trace,implements,Finset.sum_ite_irrel] at *
all_goals try
  ext h
  split <;> first | rfl | simp_all
""")

# P0489. Read precipitation from the third entry of each past observation;
# use zero water for the unchosen reset branch.
_transfer(489, """(x,fun n h => (x.action n (fun i => (h.1 i).2.2)).1,
  fun n h reset => let act' := x.action n (fun i => (h.1 i).2.2)
                   if reset = act'.1 then max act'.2 0 else 0)""",
          "x.1","valid act stage",
          finish="""
all_goals try simp only [stock,act,List.get_ofFn] at *
all_goals try
  apply MeasureTheory.lintegral_congr_ae
  filter_upwards with w
  apply tsum_congr
  intro n
  induction n with
  | zero => simp [stock,act,stage]
  | succ n ih => simp [stock,act,stage,ih]
""",helpers="open MeasureTheory Filter")

# P0491. Extend price off the nonnegative half-line by its boundary value.
# An auxiliary signed-receipt recursion must also satisfy its terminal row.
_transfer(491, """((gold p).observe d x,x.exposure,fun i b sign =>
  if i.val < p.units then ArrivalLearning.expectedPart d x (if sign then 1 else -1) else 0)""",
          """⟨fun i b => x.1 i ⟨max b 0,le_max_right _ _⟩,x.2.1⟩""",
          "ArrivalLearning.model ArrivalLearning.admissible",
          before="""
have start : ∀ i b, 0 ≤ b → x.exposure i b 0 = b := by
  intro i b hb
  simpa using (hx i).2.2.1 b 0 hb le_rfl
""",finish="""
all_goals try
  funext i b
  exact congrArg (x.1 i) (Subtype.ext (max_eq_left b.property))
all_goals try simp only [Fin.val_last,lt_self_iff_false,ite_false,Set.mem_Ici] at *
""")

# P0492. Extract attaining local decisions and resource allocations by
# choice from the value-function witnesses. No optimizer is assumed.
_transfer(492, "(x,old,localChoice,allocation,fun u s => gain d (x u).continuation s ((x u).improved s))",
          "x.1", "step improvedOK allocationValue gain",
          before="""
let old : U p → Policy p := fun u => if u.val = 0 then d.policy else
  (x ⟨u.val-1,by omega⟩).improved
have opt : ∀ u, step d (old u) u (x u) := hx
let localChoice : U p → C p → Bool → Nat → Nat × ℝ := fun u c b k =>
  if h : k < p.bound c + 1 then
    let cert := ((opt u).1 c b ⟨k,h⟩).2
    (Classical.choose cert,Classical.choose (Classical.choose_spec cert))
  else (0,0)
let allocation := fun u s c => (Classical.choose ((opt u).2 s).2.1 c).val
""",
          finish="""
all_goals try simp only [customerValues,allocationOK,localOK,Fin.ext_iff] at *
all_goals try
  funext u s
  simp [gain,allocationValue]
""")

# P0497: read the disposal and depot arcs from the full route. Start
# times are public, so a lift cannot silently move a visit.
_transfer(497, """(x,WasteTwoDay.pickup d x,x.start,
  fun t a b => (a,b) ∈ WasteTwoDay.arcs x t)""",
          "x.1","WasteTwoDay.model WasteTwoDay.feasible WasteTwoDay.load WasteTwoDay.duration WasteTwoDay.routing WasteTwoDay.overflow WasteTwoDay.routeFailure",
          finish="""
all_goals try simp only [WasteTwoDay.arcs,WasteTwoDay.route,WasteTwoDay.pickup,
  WasteTwoDay.target,List.mem_append,List.mem_cons,List.mem_singleton] at *
all_goals try
  intro day
  have inj := (x.1.order day).injective
  simp_all
""")

# P0498. Lift each of the 128 public traces to its quote process and
# release process. The transfer also checks utility against the oracle.
_transfer(498, """(x,fun a t => if t.val < p.explore then (if a.2.1 t then 1 else 0)
  else (1 : ℝ),fun j t => PrivateScalarPricing.release d (d.marks j) t.val)""",
          "x.1","PrivateScalarPricing.model PrivateScalarPricing.realizes PrivateScalarPricing.oracle PrivateScalarPricing.loss",
          finish="""
all_goals try simp only [PrivateScalarPricing.logistic,PrivateScalarPricing.feature,
  PrivateScalarPricing.previous,PrivateScalarPricing.release,Finset.sum_sub_distrib] at *
all_goals try
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all <;> ring
""")



# P0501. Nonanticipation lets a policy be recovered by selecting any
# scenario with this exact state at the same time, and zero off its image.
_transfer(501, "(rule,(gold p).value d x)", "(submitted p).observe d x",
          "Finset.sum_add_distrib", before="""
let reached := fun t (s : ℝ × (Fin p.nCustomer → ℝ)) w =>
  x.depot w t = s.1 ∧ x.stock w t = s.2
let rule := fun t (s : ℝ × (Fin p.nCustomer → ℝ)) =>
  if h : ∃ w, reached t s w then
    let w := Classical.choose h
    (x.sell w t,x.ship w t,x.trucks w t)
  else (0,fun _ => 0,fun _ => 0)
have matchState : ∀ w t, rule t (x.depot w t,x.stock w t) =
    (x.sell w t,x.ship w t,x.trucks w t) := by
  intro w t
  have h : ∃ v, reached t (x.depot w t,x.stock w t) v := ⟨w,rfl,rfl⟩
  dsimp only [rule]
  rw [dif_pos h]
  have e := hx.2.2.1 _ w t (Classical.choose_spec h)
  exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
""", finish="""
all_goals try simp only [Prod.mk.injEq,Prod.fst,Prod.snd] at *
all_goals try
  ext w t
  induction t with
  | zero => simp_all
  | succ t ih => simp_all [Nat.rec]
""")

# P0503. Four support points have offsets (2,3,9,10) and (4,5,6,7).
# For late calls the Bellman equality collapses to zero by descending depth.
_equal(503, """
constructor
· rintro ⟨terminal,step⟩
  have late : ∀ k, k ≤ d.layers → ∀ i t, t > d.deadline → x.table k i t = 0 := by
    intro k hk
    induction k, hk using Nat.decreasingInduction with
    | self =>
      intro i t ht
      rw [terminal,if_neg (not_le_of_gt ht)]
    | of_succ k hk ih =>
      intro i t ht
      rw [(step k hk i t).1]
      simp [ih _ _ (show t+2 > d.deadline by omega),ih _ _ (show t+3 > d.deadline by omega),
        ih _ _ (show t+4 > d.deadline by omega),ih _ _ (show t+5 > d.deadline by omega),
        ih _ _ (show t+6 > d.deadline by omega),ih _ _ (show t+7 > d.deadline by omega),
        ih _ _ (show t+9 > d.deadline by omega),ih _ _ (show t+10 > d.deadline by omega)]
  refine ⟨⟨fun _ _ _ => True,trivial,fun _ _ _ _ _ _ => trivial⟩,?_,?_⟩
  · intro k i t hk
    exact ⟨fun h => h.symm ▸ terminal i t, late k hk i t⟩
  · rintro k i t ⟨hk,_⟩
    simpa [Fin.sum_univ_succ,add_assoc] using step k hk i t
· rintro ⟨_,terminal,step⟩
  refine ⟨fun i t => (terminal _ i t le_rfl).1 rfl,?_⟩
  intro k hk i t
  by_cases h : t ≤ d.deadline
  · simpa [Fin.sum_univ_succ,add_assoc] using step k i t ⟨hk,h⟩
  · have z := fun i t h => (terminal (k+1) i t hk).2 h
    rw [(terminal k i t hk.le).2 (lt_of_not_ge h)]
    simp [z _ _ (show t+2 > d.deadline by omega),z _ _ (show t+3 > d.deadline by omega),
      z _ _ (show t+4 > d.deadline by omega),z _ _ (show t+5 > d.deadline by omega),
      z _ _ (show t+6 > d.deadline by omega),z _ _ (show t+7 > d.deadline by omega),
      z _ _ (show t+9 > d.deadline by omega),z _ _ (show t+10 > d.deadline by omega)]
""",fuel=3150000)

# P0504. This abstract integration functional evaluates at -1. A
# half-line support law would preclude the witness, but is not in accepts.
_witness(504,"⟨1,1,Unit⟩",
         """⟨1,1,fun _ => 1,fun _ _ => True,fun _ => True,fun _ _ => 1,fun _ _ _ => 0,
    fun _ _ _ => 0,fun _ _ z => z,fun _ => True,fun _ => True,fun _ _ => False,
    fun f => f (),fun f => f (-1)⟩""","⟨fun _ _ _ => 0⟩",
         """
exact ⟨⟨by decide,zero_lt_one,by decide,0,trivial⟩,
  fun _ => ⟨zero_lt_one,⟨0,trivial⟩,fun _ => ⟨zero_le_one,rfl,rfl⟩⟩,
  fun _ => ⟨0,trivial⟩,fun i j h => False.elim (h (Subsingleton.elim i j)),
  fun _ _ _ => Or.inl (fun _ _ => trivial)⟩
""","""
refine ⟨fun _ _ _ => trivial,fun _ _ => ⟨rfl,trivial,fun _ _ _ => le_rfl⟩,
  fun _ _ => ⟨?_,trivial,?_⟩,fun _ _ _ _ => ?_,fun _ _ _ _ _ => ?_⟩
· simp [policy]
· rintro a b ⟨_,h⟩
  simpa [policy] using h
· norm_num [policy,incident]
· norm_num [policy,incident,param,Fin.sum_univ_one]
""","""
unfold gold WholeReference.model submitted at hvalue
norm_num [incident,policy,param,Fin.sum_univ_one] at hvalue
all_goals linarith [Real.exp_pos 1]
""", reverse=True)

# P0522. An epigraph formulation can preserve the optimum and still
# expose a nonminimal ordinate as a different public objective value.
_put(522,"""
apply Pilot.Finding.different
intro all
let p : GParam := ⟨Unit,Unit⟩
let d : GInput p := ⟨1,1,1,2,1,1,1,1,fun _ v => 2-v,fun _ t => t,
  fun _ _ => True,fun _ _ => True,fun _ f => f 0,fun _ a q => a 0*q 1,
  fun h => h (),fun f => f (),fun _ => 1⟩
let x : GPlan p := ⟨fun _ _ _ => 1⟩
have bound : ∀ z : ℝ, z*(if z = 0 then 0 else 2-z) ≤ 1 := by
  intro z
  split <;> nlinarith [sq_nonneg (z-1)]
have peak : ∀ test : (ℝ → ℝ) → Prop, test (fun _ => 1) →
    (1:ℝ) = sSup (Set.range (fun f => if test f then
      f 0 * (if f 0 = 0 then 0 else 2-f 0) else 0)) := by
  intro test ready
  have cap : ∀ f : ℝ → ℝ, (if test f then f 0 * (if f 0 = 0 then 0 else 2-f 0) else 0) ≤ 1 := by
    intro f
    split
    · exact bound _
    · exact zero_le_one
  apply le_antisymm
  · refine le_csSup ⟨1,?_⟩ ⟨fun _ => 1,?_⟩
    · rintro _ ⟨f,rfl⟩
      exact cap f
    · norm_num [ready]
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨f,rfl⟩; exact cap f)
refine PlanGraph.candOnly (a := gold p) (b := submitted p)
  d (x,1) ?_ ?_ ?_ (all p)
· refine ⟨zero_lt_one,zero_lt_one,zero_lt_one,by norm_num [d],zero_lt_one,
    zero_lt_one,le_rfl,zero_lt_one,⟨(),trivial⟩,⟨(),trivial⟩,?_,?_,?_,?_,fun _ => rfl,?_⟩
  · rintro _ v ⟨a,b⟩
    dsimp [d] at *
    constructor <;> linarith
  · intro _ v w _
    dsimp [d]
    constructor <;> linarith
  · intro _
    exact ⟨1,by norm_num [d]⟩
  · rintro _ v w t ⟨⟨a,b⟩,⟨c,e⟩,f,g⟩
    refine ⟨t*v+(1-t)*w,?_⟩
    dsimp [d] at *
    have h := mul_nonneg (mul_nonneg f (sub_nonneg.mpr g)) (sq_nonneg (v-w))
    refine ⟨⟨?_,?_⟩,by ring,?_⟩ <;> nlinarith
  · intro _
    refine ⟨zero_lt_one,?_⟩
    dsimp [d]
    apply peak
    norm_num
· refine ⟨?_,?_,?_,fun _ => zero_lt_one,?_⟩
  · intro _ _
    exact ⟨⟨trivial,fun _ _ => Or.inr ⟨le_rfl,by norm_num [x,d]⟩⟩,trivial,
      fun _ _ _ _ => rfl⟩
  · intro _
    norm_num [x,d]
  · intro _
    dsimp [d]
    simp only [ne_eq,ite_not]
    apply peak
    norm_num
  · intro _
    norm_num [x,d]
· rintro ⟨y,_,hy,eq⟩
  change y = x at hy
  subst y
  unfold gold WholeReference.model submitted at eq
  norm_num [x,d,Set.range_const] at eq
""",fuel=2850000)

# P0524. Extra zero-time normalization is a condition on the supplied
# integral operator. The public contract does not impose it.
_witness(524,"⟨Unit,1,1,1⟩",
         """⟨1,fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1,
  fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ => 1,
  fun f => f (),fun e => e (),fun _ _ => True,fun _ _ => True,fun _ _ => True,
  fun _ => True,fun _ _ _ _ => True,fun _ _ _ _ => 0,fun _ _ _ _ _ _ => True⟩""",
         "⟨fun _ => 0,fun _ _ _ => 0⟩",
         """exact ⟨⟨zero_le_one,by decide,by decide⟩,fun _ => zero_lt_one,fun _ => zero_lt_one,
  trivial,fun _ => trivial,fun _ => ⟨trivial,fun _ _ => le_rfl⟩⟩""",
         "unfold gold WholeReference.model\nnorm_num [incident,param,policy,Fin.sum_univ_one]",
         "unfold submitted at valid\nnorm_num [incident,param,policy,Fin.sum_univ_one] at valid",
         reverse=True)

# P0528. The separate alighting/boarding density is a required finite
# area in the reference. Test its exact argument at the origin.
_witness(528,"()",
         """⟨1,1,1,1,1,1,1,1,0,2,0,0,0,1,0,0,0,fun _ _ => 1,fun _ _ => 1,
  fun _ _ _ => True,fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ => True,fun _ _ f => f 0 0 ≠ 4⟩""",
         "⟨fun _ => 1,fun _ => 1,fun _ => 1,fun _ _ => 1⟩",
         "unfold gold WholeReference.model\nnorm_num [incident,param]",
         "unfold submitted\nnorm_num [incident,param,policy]",
         "unfold gold WholeReference.model at valid\nnorm_num [incident,param,policy] at valid")

# P0529. The proposed one-wrap coordinate convention is not total on the
# public spacing domain. At location zero this stop cell reaches -2.
_put(529,"""
apply Pilot.Finding.different
intro eqv
let p : GParam := ()
let d : GInput p := ⟨1,3,1,0,1,1,0,1,0,0,0,0,fun _ _ => 1,fun _ _ => True,
  fun _ _ => True,fun _ _ => True,fun _ _ _ => 1⟩
let x : GPlan p := ⟨1,1,1,1,fun _ => 4,fun _ => 1⟩
refine PlanGraph.refOnly (a := gold p) (b := submitted p) d x ?_ ?_ ?_ (eqv p)
· unfold gold WholeReference.model
  norm_num [p,d]
· unfold gold WholeReference.model
  norm_num [p,d,x]
  all_goals first | exact ⟨0,le_rfl,zero_lt_one⟩ | (refine ⟨0,?_⟩; norm_num) |
    (constructor <;> refine ⟨0,?_⟩ <;> norm_num)
· rintro ⟨other,h,obs,_⟩
  change other.1 = x at obs
  unfold submitted at h
  dsimp only at h
  rw [obs] at h
  have range := (h.2.2.1 0 ⟨le_rfl,zero_lt_one⟩).1
  norm_num [x,d] at range
""",fuel=3400000)

# P0539. A syntactically admissible history with a foreign signal need
# not be generated by an agent's local alphabet.
_witness(539,"⟨2,2,2,2,1,List (Fin 2)⟩",
         """⟨0,1,[],fun l i => i::l,fun _ a => a = 0,fun _ s => s = 0,
  fun _ _ => 0,fun _ _ _ => 1/2,fun _ _ _ => 0,fun _ _ _ _ => 1⟩""",
         "⟨fun _ l => if (1:Fin 2) ∈ l then 1 else 0⟩",
         """
refine ⟨⟨by decide,by decide,by decide⟩,fun _ _ => List.cons_ne_nil _ _,
  fun _ _ _ _ e => (List.cons.inj e).symm,?_,fun _ _ => rfl,
  fun _ _ _ => Subsingleton.elim _ _,?_,?_⟩
· rintro P ⟨nil,step⟩ l
  change List (Fin 2) at l
  induction l with
  | nil => exact nil
  | cons i l ih => exact step l i ih
· intro a ha
  exact ⟨0,funext (fun i => (ha i).symm)⟩
· intro i a h
  refine ⟨?_,fun j => ⟨⟨?_,?_,1,2,by decide,?_⟩,⟨0,1,by decide,?_⟩,?_,
    fun _ => ⟨zero_le_one,le_rfl,1,1,by decide,?_⟩⟩⟩ <;>
    norm_num [incident,param,Fin.sum_univ_one,Fin.sum_univ_two]
""","""
intro i l h
have aux : ∀ (a b : List (Fin 2)), (∀ z ∈ a,z = 0) → (1:Fin 2) ∉ b →
    (1:Fin 2) ∉ a.foldl (fun s z => z::s) b := by
  intro a
  induction a with
  | nil => exact fun _ _ h => h
  | cons i a ih =>
    intro b good hb
    apply ih
    · exact fun z hz => good z (List.mem_cons_of_mem _ hz)
    · simp [good i (by simp),hb]
exact if_neg (aux l [] h (by simp))
""","""
have e := valid 0 [1]
change (if (1:Fin 2) ∈ [(1:Fin 2)] then (1:Fin 2) else 0) = 0 at e
simp at e
""")



# P0542. Pure words embed as vertex weights. Conversely, safety after
# every pure suffix is convex because products act linearly on the state.
_equal(542,"""
let M := Fin p.nMatrix
let V := Fin p.nCoord → ℝ
let A := fun (v : V) (k : M) (i : Fin p.nCoord) => ∑ j, d.matrix k i j * v j
let Lin := fun (a : M → ℝ) (v : M → V) (i : Fin p.nCoord) => ∑ k, a k * v k i
let step := fun (a : M → ℝ) (v : V) (i : Fin p.nCoord) =>
  ∑ j, (∑ k, a k * d.matrix k i j) * v j
let walk := fun (f : ℕ → M → ℝ) (v : V) =>
  Nat.rec (motive := fun _ => V) v (fun n w => step (f n) w)
let vertex := fun (m k : M) => if m = k then (1:ℝ) else 0
have atom : ∀ m v, step (vertex m) v = A v m := by
  intro m v
  funext i
  simp [step,vertex,A,ite_mul]
have shift : ∀ f v n, walk f v (n+1) = walk (fun n => f (n+1)) (step (f 0) v) n := by
  intro f v n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step (f (n+1))) ih
let safe := fun v : V => ∀ (l : List M) (r : Fin p.nRule),
  (∑ i, d.coefficient r i * l.foldl A v i) ≤ d.limit r
let ok := fun a : M → ℝ => (∑ k, a k) = 1 ∧ ∀ k, a k ≥ 0
change (∀ f, (∀ n, ok (f n)) → ∀ n r,
  (∑ i, d.coefficient r i * walk f x.initial n i) ≤ d.limit r) ↔ safe x.initial
constructor
· intro hyp l r
  have pure : ∀ l : List M, ∃ f, (∀ n, ok (f n)) ∧
      ∀ v, walk f v l.length = l.foldl A v := by
    intro w
    induction w with
    | nil =>
      refine ⟨fun _ => vertex ⟨0,hd.2⟩,fun _ => ⟨?_,?_⟩,fun _ => rfl⟩
      · simp [vertex]
      · intro k
        simp [vertex] <;> split <;> simp
    | cons k rest ih =>
      obtain ⟨f,hf,eq⟩ := ih
      let g : ℕ → M → ℝ := fun n => Nat.casesOn n (vertex k) f
      refine ⟨g,?_,?_⟩
      · rintro (_|n)
        · exact ⟨by simp [g,vertex],fun i => by simp [g,vertex] <;> split <;> simp⟩
        · exact hf n
      · intro v
        rw [List.length_cons,shift]
        change walk f (step (vertex k) v) rest.length = _
        rw [atom,eq]
        rfl
  obtain ⟨f,hf,eq⟩ := pure l
  rw [← eq]
  exact hyp f hf _ r
· intro hyp f hf n r
  have linear : ∀ (a : M → ℝ) (l : List M) (v : M → V),
      l.foldl A (Lin a v) = Lin a (fun k => l.foldl A (v k)) := by
    intro a l
    induction l with
    | nil => intro v; rfl
    | cons k l ih =>
      intro v
      have h : A (Lin a v) k = Lin a (fun j => A (v j) k) := by
        funext i
        simp only [A,Lin,Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
      rw [List.foldl_cons,h,ih]
      rfl
  have invariant : safe (walk f x.initial n) := by
    induction n with
    | zero => exact hyp
    | succ n ih =>
      let v := walk f x.initial n
      have stepEq : step (f n) v = Lin (f n) (A v) := by
        funext i
        simp only [step,Lin,A,Finset.sum_mul,Finset.mul_sum,mul_assoc]
        rw [Finset.sum_comm]
      change safe (step (f n) v)
      rw [stepEq]
      intro l s
      rw [linear]
      simp only [Lin,Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ k, f n k * d.limit s := by
          apply Finset.sum_le_sum
          intro k _
          have h := mul_le_mul_of_nonneg_left (ih (k::l) s) ((hf n).2 k)
          rw [List.foldl_cons,Finset.mul_sum] at h
          simpa only [v,mul_left_comm] using h
        _ = d.limit s := by rw [← Finset.sum_mul,(hf n).1,one_mul]
  exact invariant [] r
""",fuel=4100000)



# P0493. The stipulated two-segment risk gap forces an open charger
# at every successor. Collapse incoming-flow sums using the inverse cycle.
_equal(493,"""
constructor
· intro h
  have live := ChargerRing.every_station_opens d x h
  have qty := fun i => (h i).2.2.1.mp (live i)
  refine ⟨fun j => ⟨?_,?_⟩,fun j => ?_,fun j _ => ?_,fun j => ?_⟩
  · rw [if_pos (live j),mul_one]
    exact_mod_cast (h j).2.2.2.1
  · simp only [live,qty,true_and,ite_true]
    exact (d.riskGap j).1.le
  · obtain ⟨a,b,c,e,_⟩ := d.demand j
    rw [(h j).1,(h j).2.1]
    exact ⟨rfl,rfl,⟨a.le,b⟩,c.le,e⟩
  · have bound := (d.riskGap j).1
    exact ⟨⟨live _,qty _⟩,lt_of_le_of_lt (min_le_min_left _
        (div_le_div_of_nonneg_right (le_max_left _ _) d.positive.1.le)) bound,
      lt_of_le_of_lt (min_le_min_left _
        (div_le_div_of_nonneg_right (le_max_right _ _) d.positive.1.le)) bound,
      (d.riskGap j).2⟩
  · have a := d.demand (d.next.symm j)
    simp only [Equiv.apply_symm_apply] at a
    simp only [Equiv.apply_eq_iff_eq_symm_apply,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      (h (d.next.symm j)).1]
    refine Or.inr ⟨a.1,qty _,sub_pos.mpr ?_⟩
    have one : (1:ℝ) ≤ x.chargers j := by exact_mod_cast (show 1 ≤ x.chargers j from qty j)
    exact lt_of_lt_of_le a.2.2.2.2 (le_mul_of_one_le_left (a.1.trans a.2.2.2.2).le one)
· rintro ⟨b,f,r,_⟩ j
  have active := fun i => (r i (by rw [(f i).1]; exact (d.demand i).1)).1
  have a := active (d.next.symm j)
  rw [Equiv.apply_symm_apply] at a
  refine ⟨(f j).1,(f j).2.1,iff_of_true a.1 a.2,?_,?_⟩
  · have cap := (b j).1
    rw [if_pos a.1,mul_one] at cap
    exact_mod_cast cap
  · simp only [ChargerRing.depletion,if_pos (active j).1]
    exact (d.riskGap j).1.le
""","""
have live := ChargerRing.every_station_opens d x hx
have pair : ∀ (f : Fin p.n → ℝ) j,
    (∑ i, if i = j ∨ d.next i = j then f i else 0) =
      f j + f (d.next.symm j) := by
  intro f j
  have distinct : d.next j ≠ j := by
    intro e
    have w := d.next_eq j
    rw [e] at w
    have hj := j.isLt
    have hn := p.ringSize
    by_cases h : j.val + 1 < p.n
    · rw [Nat.mod_eq_of_lt h] at w
      omega
    · rw [show j.val + 1 = p.n by omega,Nat.mod_self] at w
      omega
  rw [← Finset.sum_ite_eq' Finset.univ j f,← Finset.sum_ite_eq' Finset.univ (d.next.symm j) f]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = j
  · subst i
    simp [← Equiv.apply_eq_iff_eq_symm_apply,distinct]
  · simp [h,Equiv.apply_eq_iff_eq_symm_apply]
unfold gold WholeReference.model ChargerRing.model submitted
dsimp only
simp only [pair,ChargerRing.siteTotal,ChargerRing.time,ChargerRing.waitTime,
  ChargerRing.flow,ChargerRing.arrival,ChargerRing.gasoline,live,ite_true,
  Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
try rw [← Equiv.sum_comp d.next]
try ring
""",fuel=3500000)

# P0494. Transfer the two levels of location optimality independently
# of route feasibility. Visits are constrained even for empty routes.
_equal(494,"""
constructor
· rintro ⟨⟨a,optimal⟩,fleet,legal,cover⟩
  have cardinal := fun z hz => (optimal z hz).1
  have spread := fun z hz => (optimal z hz).2
  unfold submitted
  dsimp only
  simp only [assignment,sites,scatter,squared] at a optimal cardinal spread
  repeat' first | assumption | constructor | intro
  all_goals try simp_all [oneTask,visitCount]
· intro h
  unfold submitted at h
  dsimp only at h
  refine ⟨⟨?_,fun z hz => ?_⟩,?_,?_,?_⟩
  all_goals try simp_all [assignment,sites,scatter,squared,walk,visitCount]
""","""
unfold gold WholeReference.model submitted
dsimp only
apply Finset.sum_congr rfl
intro k _
cases h : x.routes k with
| none => simp [h]
| some r =>
  have legal := hx.2.2.1 k r h
  simp [h,travel,deviation]
  induction r.visits with
  | nil => simp [travel,deviation]
  | cons a l ih => simp [travel,deviation,ih]; ring
""")

# P0536. The finish-time envelope is a maximum over candidate starts.
# Translate the selector at a job index, and normalize integer overages
# after taking the maximum instead of commuting casts through subtraction.
_equal(536, "exact Iff.rfl","""
unfold gold WholeReference.model submitted
dsimp only
congr 1
apply Finset.sum_congr rfl
intro s _
apply Finset.sum_congr rfl
intro i _
let dur := fun n : ℕ => ∑ k : Fin p.nJob, if k.val = n then (d.duration s k : ℤ) else 0
let ap := fun n : ℕ => ∑ k : Fin p.nJob, if k.val = n then x.nextAppointment k else 0
let run := Nat.rec (motive := fun _ => ℤ) 0 (fun n z => max (ap n) (z+dur n))
let finish := fun n : ℕ => run n + dur n
let score := fun k n : ℕ =>
  (∑ j : Fin p.nJob, if j.val+1 = k then x.nextAppointment j else 0) +
  ∑ j : Fin p.nJob, if k ≤ j.val ∧ j.val ≤ n then (d.duration s j : ℤ) else 0
have nonneg : ∀ n, 0 ≤ dur n := by
  intro n
  refine Finset.sum_nonneg (fun j _ => ?_)
  split <;> simp
have base : score 0 0 = dur 0 := by
  simp [score,dur]
have last : ∀ n, score (n+1) (n+1) = ap n + dur (n+1) := by
  intro n
  simp only [score,ap,dur,Nat.add_right_cancel_iff]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> first | rfl | omega
have advanceScore : ∀ k n, k ≤ n → score k (n+1) = score k n + dur (n+1) := by
  intro k n hk
  simp only [score,dur,add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp only [add_zero,zero_add] <;> omega
have envelope : ∀ n, 0 ≤ finish n ∧ (∀ k ≤ n, score k n ≤ finish n) ∧
    ∃ k ≤ n, score k n = finish n := by
  intro n
  induction n with
  | zero =>
    change 0 ≤ 0+dur 0 ∧ (∀ k ≤ 0,score k 0 ≤ 0+dur 0) ∧ ∃ k ≤ 0, score k 0 = 0+dur 0
    simp [base,nonneg]
  | succ n ih =>
    have recur : finish (n+1) = max (ap n) (finish n) + dur (n+1) := rfl
    rw [recur]
    refine ⟨add_nonneg (ih.1.trans (le_max_right _ _)) (nonneg _),?_,?_⟩
    · intro k hk
      rcases Nat.eq_or_lt_of_le hk with h|h
      · rw [h,last]
        exact add_le_add (le_max_left _ _) le_rfl
      · rw [advanceScore k n (by omega)]
        exact add_le_add ((ih.2.1 k (by omega)).trans (le_max_right _ _)) le_rfl
    · rcases le_total (finish n) (ap n) with h|h
      · exact ⟨n+1,le_rfl,by rw [last,max_eq_left h]⟩
      · obtain ⟨k,hk,e⟩ := ih.2.2
        exact ⟨k,by omega,by rw [advanceScore _ _ hk,e,max_eq_right h]⟩
let value := fun k : Fin p.nJob => if k ≤ i then
   (∑ j : Fin p.nJob, if j.val+1 = k.val then (x.nextAppointment j : ℝ) else 0) +
   (∑ j : Fin p.nJob, if k ≤ j ∧ j ≤ i then (d.duration s j : ℝ) else 0) else 0
have ok : ∀ k : Fin p.nJob, k ≤ i → value k = (score k.val i.val : ℝ) := by
  intro k h
  simp only [value,if_pos h]
  simp only [score,Int.cast_add,Int.cast_sum,Int.cast_ite,Int.cast_zero,
    Int.cast_natCast,Fin.le_def]
have top : ∀ k, value k ≤ (finish i.val : ℝ) := by
  intro k
  by_cases h : k ≤ i
  · rw [ok k h]
    exact_mod_cast (envelope i.val).2.1 _ h
  · simp only [value,if_neg h]
    exact_mod_cast (envelope i.val).1
have supEq : sSup (Set.range value) = (finish i.val : ℝ) := by
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨k,rfl⟩; exact top k)
  · obtain ⟨k,hk,e⟩ := (envelope i.val).2.2
    have kt := lt_of_le_of_lt hk i.isLt
    refine le_csSup ⟨_,by rintro _ ⟨j,rfl⟩; exact top j⟩ ⟨⟨k,kt⟩,?_⟩
    rw [ok _ hk]
    exact congrArg (fun z : ℤ => (z:ℝ)) e
have durAt : dur i.val = (d.duration s i : ℤ) := by
  simp [dur,← Fin.ext_iff]
rw [supEq]
simp only [finish,durAt,Int.cast_max,Int.cast_zero,Int.cast_sub,neg_sub]
rfl
""",fuel=4200000)

# P0538. Choose witnesses separately for each tolerance. Histories in
# the list encoding are folded using the public append operation.
_transfer(538,"(fun _ => x.uniformValue,leftPolicy,rightPolicy,burnIn)",
          "(submitted p).observe d x","Set.mem_setOf_eq",before="""
let Hist := List (Fin p.nActA × Fin p.nActB)
let read := fun h : Hist => h.foldl (fun s a => d.appendPair s a.1 a.2) d.emptyHist
let Eps := {e : ℝ // e > 0}
let sigma := fun e : Eps => Classical.choose (hx.2 e.val e.property)
let tau := fun e : Eps => Classical.choose (Classical.choose_spec (hx.2 e.val e.property))
have spec := fun e : Eps => Classical.choose_spec (Classical.choose_spec (hx.2 e.val e.property))
have cert := fun e : Eps => Classical.choose_spec (spec e)
let Prob := fun (n : ℕ) => {a : Fin n → ℝ // (∀ j, a j ≥ 0 ∧ a j ≤ 1) ∧ (∑ j, a j) = 1}
have prob : ∀ {n : ℕ} (a : Fin n → ℝ), (∀ j,a j ≥ 0) → (∑ j,a j) = 1 →
    (∀ j, a j ≥ 0 ∧ a j ≤ 1) ∧ (∑ j,a j) = 1 := by
  intro n a ha total
  exact ⟨fun j => ⟨ha j,(Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ j)).trans_eq total⟩,total⟩
let leftPolicy := fun (_ : Prob p.nState) (e : Eps) (h : Hist) =>
  (⟨sigma e (read h),prob _ ((cert e).1 (read h)).1 ((cert e).1 (read h)).2⟩ : Prob p.nActA)
let rightPolicy := fun (_ : Prob p.nState) (e : Eps) (h : Hist) =>
  (⟨tau e (read h),prob _ ((cert e).2.1 (read h)).1 ((cert e).2.1 (read h)).2⟩ : Prob p.nActB)
let burnIn := fun (_ : Prob p.nState) (e : Eps) =>
  (⟨Classical.choose (spec e),(cert e).2.2.1⟩ : {n : ℕ // n > 0})
""",finish="""
all_goals try simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,Subtype.coe_mk] at *
all_goals try
  apply le_antisymm
  · apply csSup_le <;> simp_all
  · apply le_csSup <;> simp_all
""")



# P0499. A convex-combination invariant bounds the reference price.
# Discounted nonnegative profits are dominated by a geometric series.
_equal(499,"""
constructor
· intro prices
  obtain ⟨hi,hc,m,m1,_⟩ := hd
  refine ⟨prices,rfl,fun t => ⟨rfl,?_⟩⟩
  let r := Nat.rec (motive := fun _ => ℝ) d.initial
    (fun t y => d.memory*y + (1-d.memory)*x t)
  change 0 ≤ r t ∧ r t ≤ d.ceilingPrice
  induction t with
  | zero => exact ⟨hi,hc⟩
  | succ n ih =>
    change 0 ≤ d.memory*r n + (1-d.memory)*x n ∧
      d.memory*r n + (1-d.memory)*x n ≤ d.ceilingPrice
    have b := sub_nonneg.mpr m1.le
    exact ⟨add_nonneg (mul_nonneg m ih.1) (mul_nonneg b (prices n).1),
      (add_le_add (mul_le_mul_of_nonneg_left ih.2 m)
        (mul_le_mul_of_nonneg_left (prices n).2 b)).trans_eq (by ring)⟩
· exact fun h => h.1
""", """
obtain ⟨hi,hc,m,m1,q,q1,a,b,g,l,_,top,_⟩ := hd
have cap := hi.trans hc
have revenue := (le_div_iff (add_pos_of_pos_of_nonneg b l)).mp top
let r := Nat.rec (motive := fun _ => ℝ) d.initial
  (fun t y => d.memory*y + (1-d.memory)*x t)
have eq : ∀ n, r n = referencePrice d x n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change d.memory*r n + (1-d.memory)*x n = _
    rw [referencePrice,ih]
have range : ∀ t, 0 ≤ r t ∧ r t ≤ d.ceilingPrice := by
  intro t
  induction t with
  | zero => exact ⟨hi,hc⟩
  | succ n ih =>
    change 0 ≤ d.memory*r n + (1-d.memory)*x n ∧
      d.memory*r n + (1-d.memory)*x n ≤ d.ceilingPrice
    have h := sub_nonneg.mpr m1.le
    exact ⟨add_nonneg (mul_nonneg m ih.1) (mul_nonneg h (hx n).1),
      (add_le_add (mul_le_mul_of_nonneg_left ih.2 m)
        (mul_le_mul_of_nonneg_left (hx n).2 h)).trans_eq (by ring)⟩
have interval : ∀ t, 0 ≤ demand d (r t) (x t) ∧
    demand d (r t) (x t) ≤ d.intercept+d.gain*d.ceilingPrice := by
  intro t
  have buy : 0 ≤ x t ∧ x t ≤ d.ceilingPrice := hx t
  obtain ⟨low,high⟩ := range t
  have neg : -d.ceilingPrice ≤ min (r t - x t) 0 := le_min (by linarith) (by linarith)
  have pos : max (r t - x t) 0 ≤ d.ceilingPrice := max_le (by linarith) cap
  unfold demand
  constructor
  · linarith [mul_le_mul_of_nonneg_left neg l,mul_le_mul_of_nonneg_left buy.2 b.le,
      mul_nonneg g (le_max_right (r t - x t) 0)]
  · linarith [mul_le_mul_of_nonneg_left pos g,mul_nonneg b.le buy.1,
      mul_nonpos_of_nonneg_of_nonpos l (min_le_right (r t - x t) 0)]
let f : ℕ → ℝ := fun t => d.discount^t * x t * demand d (r t) (x t)
have lower : ∀ n, 0 ≤ f n := fun n =>
  mul_nonneg (mul_nonneg (pow_nonneg q _) (hx n).1) (interval n).1
have series : Summable f := by
  apply Summable.of_nonneg_of_le lower _
    (((summable_geometric_of_lt_one q q1).mul_right d.ceilingPrice).mul_right
       (d.intercept+d.gain*d.ceilingPrice))
  intro n
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hx n).2 (pow_nonneg q n))
    (interval n).2 (interval n).1 (mul_nonneg (pow_nonneg q n) cap)
have prefixValue : ∀ n, partialProfit d x n = ∑ t ∈ Finset.range n, f t := by
  intro n
  simp only [partialProfit,f,eq]
  exact Fin.sum_univ_eq_sum_range (fun t => d.discount^t * x t *
    demand d (referencePrice d x t) (x t)) n
have upper : ∀ n, partialProfit d x n ≤ ∑' t, f t := by
  intro n
  rw [prefixValue]
  exact sum_le_tsum _ (fun i _ => lower i) series
calc
  _ = ∑' t, f t := by
    change sSup (Set.range (partialProfit d x)) = _
    apply le_antisymm
    · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨n,rfl⟩; exact upper n)
    · apply le_of_tendsto series.hasSum.tendsto_sum_nat
      apply Filter.eventually_of_forall
      intro n
      rw [← prefixValue]
      exact le_csSup ⟨_,by rintro _ ⟨m,rfl⟩; exact upper m⟩ (Set.mem_range_self _)
  _ = _ := by
    unfold submitted
    dsimp only
    apply tsum_congr
    intro n
    have wt : (if n = 0 then 1 else d.discount ^ n) = d.discount ^ n := by
      split <;> simp_all only [pow_zero]
    rw [wt]
    simp only [Real.sqrt_sq_eq_abs]
    change d.discount^n * x n * demand d (r n) (x n) = d.discount ^ n *
      (x n * (d.intercept - d.slope*x n + d.gain*((r n-x n+|r n-x n|)/2) +
        d.loss*((r n-x n-|r n-x n|)/2)))
    unfold demand
    rcases le_total 0 (r n - x n) with h|h
    · rw [max_eq_left h,min_eq_right h,abs_of_nonneg h]
      ring
    · rw [max_eq_right h,min_eq_left h,abs_of_nonpos h]
      ring
""",imports=("Mathlib.Analysis.SpecificLimits.Basic",),fuel=4000000)


# These examples depend on abstract input predicates, extensions outside
# the observed support, or an index convention. A separation on the public
# graph alone does not certify that a transported formulation is invalid.
SCOPE_SENSITIVE = {
    "P0524": "zero-time integral normalization",
    "P0528": "closure of the finite-area predicate",
    "P0529": "single-wrap domain of the coordinate map",
    "P0508": "single agent permitted in the public inputs",
    "P0495": "empty replay encoding",
    "P0515": "pointwise versus almost-sure initial condition",
    "P0516": "off-path price constraints",
    "P0517": "atom at the threshold of the sale event",
    "P0519": "pointwise versus almost-sure stock on zero-mass scenarios",
    "P0522": "epigraph objective under equality of attained values",
    "P0526": "discount oracle at a zero base",
    "P0527": "closure of the event-visibility predicate",
    "P0504": "support of the integration functional",
    "P0506": "abstract stochastic operators",
    "P0507": "abstract stochastic operators",
    "P0511": "abstract terminal operator",
    "P0512": "switch-count predicate",
    "P0513": "payment decomposition",
    "P0525": "voyage indexing convention",
    "P0530": "Brownian and continuity predicates",
    "P0531": "negative-time extension",
    "P0532": "measure and event predicates",
    "P0533": "joint-moment predicate",
    "P0534": "closure of filtration predicates",
    "P0539": "local signal alphabet versus unrestricted histories",
}


def alternatives(pid):
    return _CASES.get(pid, ((), "", ""))
