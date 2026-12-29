import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference Audit56
open scoped BigOperators
noncomputable section

 def nonnegativeRoot (v : ℝ) : ℝ := by
  classical
  exact if h : ∃ r : ℝ, 0 ≤ r ∧ r * r = v then Classical.choose h else 0

 def extend {n : Nat} (f : Fin n → ℝ) (i : Nat) : ℝ :=
  if h : i < n then f ⟨i,h⟩ else 0

 def data {p : Parameter} (d : Input p) : Audit56.Data ℝ p.dim p.channels p.scenarios :=
  ⟨d.drift, d.channel, d.initial, d.target, fun s => extend (d.driftNoise s),
   fun s j => extend (d.noise s j), d.probability, d.dt, d.tail, d.weight, d.penalty, (p.dim : ℝ)⟩


theorem sqEq (v : ℝ) : nonnegativeRoot v = Real.sqrt v := by
  unfold nonnegativeRoot
  split
  · rename_i h
    obtain ⟨hn,hs⟩ := Classical.choose_spec h
    exact (Real.sqrt_mul_self hn).symm.trans (congrArg Real.sqrt hs)
  · rename_i h
    refine (Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ?_)).symm
    intro hg
    exact h ⟨Real.sqrt v,Real.sqrt_nonneg v,Real.mul_self_sqrt hg⟩

theorem sumEq (n : Nat) (f : Fin n → ℝ) : Audit56.sum n f = ∑ i, f i := by
  induction n with
  | zero => simp [Audit56.sum]
  | succ n ih => rw [Audit56.sum,ih,Fin.sum_univ_castSucc]

theorem onFin {n : Nat} (f : Fin n → ℝ) (k : Fin n) : extend f k.val = f k := by
  simp [extend,k.isLt]
theorem inRange {n : Nat} (f : Fin n → ℝ) (k : Nat) (h : k < n) :
    extend f k = f ⟨k,h⟩ := by simp [extend,h]

abbrev R (p : Parameter) := Point ℝ p.dim p.channels p.scenarios
variable {p : Parameter} (d : Input p)
def pack (x : R p) : (submitted p).Raw d :=
  ⟨fun j k => x.u j k.val,x.threshold,x.excess,fun s t => x.x s t.val,x.loss⟩
def liftPoint (z : (submitted p).Raw d) : R p :=
  let u := fun j => extend (z.1 j)
  ⟨u,hamiltonian (data d) u,
    fun s k => if h : k < p.steps+1 then z.2.2.2.1 s ⟨k,h⟩ else d.initial,
    z.2.2.2.2,z.2.1,z.2.2.1,z.2.1+(1/d.tail)*Audit56.sum p.scenarios (fun s => d.probability s*z.2.2.1 s)⟩
theorem back (z : (submitted p).Raw d) : pack d (liftPoint d z) = z := by
  unfold pack liftPoint
  simp only [onFin,Fin.isLt,dif_pos,Fin.eta,Prod.mk.eta]

def aligned (x : R p) := (∀ s k, k<p.steps → x.h s k = hamiltonian (data d) x.u s k) ∧
    x.risk = x.threshold+(1/d.tail)*Audit56.sum p.scenarios (fun s => d.probability s*x.excess s)
theorem compat (z : (submitted p).Raw d) : aligned d (liftPoint d z) :=
    ⟨fun _ _ _ => rfl,rfl⟩

theorem rows (x : R p) (ha : aligned d x) :
    (model p).feasible d x ↔ (submitted p).feasible d (pack d x) := by
  change Audit56.reference p.steps nonnegativeRoot (data d) x ↔ _
  have idx : (∀ s k, k<p.steps →
      x.x s (k+1) = times (kernel d.dt (x.h s k)) (x.x s k)) ↔
      (∀ s (k : Fin p.steps) i j, x.x s k.succ.val i j =
        times (kernel d.dt (hamiltonian (data d) x.u s k.val)) (x.x s k.val) i j) := by
    constructor
    · intro h s k i j
      rw [Fin.val_succ,h s k.val k.isLt,ha.1 s k.val k.isLt]
    · intro h s k hk
      rw [ha.1 s k hk]
      exact funext (fun i => funext (fun j => h s ⟨k,hk⟩ i j))
  have reorder (a b : ℝ) : (1+b)*a = a*(1+b) := mul_comm _ _
  have start : (∀ s, x.x s 0 = d.initial) ↔
      (∀ s (t : Fin (p.steps+1)), t.val = 0 → x.x s t.val = d.initial) :=
    ⟨fun h s t ht => by rw [ht]; exact h s,fun h s => h s 0 rfl⟩
  unfold Audit56.reference
  rw [show (data d).dt = d.dt from rfl,idx,show (data d).init = d.initial from rfl,start]
  unfold pack submitted
  simp only [times,kernel,hamiltonian,cp,sumEq,data,onFin,reorder,
    trMod,dagger,zero_sub,neg_mul,sub_neg_eq_add,← sub_eq_add_neg,sqEq,pow_two,
    Fin.coe_castSucc,Fin.val_last]
  constructor
  · rintro ⟨_,h1,h0,loss,ex,_,ub⟩
    exact ⟨h0,h1,loss,fun i k => ub i k.val k.isLt,fun s => (ex s).2,fun s => (ex s).1⟩
  · rintro ⟨h0,h1,loss,ub,nn,ex⟩
    have al := ha.1
    have risk := ha.2
    simp only [hamiltonian,sumEq,data,reorder] at al risk
    exact ⟨al,h1,h0,loss,fun s => ⟨ex s,nn s⟩,risk,fun i k hk => ub i ⟨k,hk⟩⟩

theorem values (x : R p) (ha : aligned d x) :
    (model p).value d x = (submitted p).value d (pack d x) := by
  change Audit56.refCost p.steps (data d) x = _
  unfold pack submitted
  simp only [refCost,fee,ha.2,sumEq,data,pow_two]

theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers (a := WholeReference.model p)
    (b := submitted p) rfl ?_ ?_
  · intro d _ x h
    have ha : aligned d x := ⟨h.1,h.2.2.2.2.2.1⟩
    exact ⟨pack d x,(rows d x ha).mp h,rfl,(values d x ha).symm⟩
  · intro d _ y h
    let x := liftPoint d y
    have ha : aligned d x := compat d y
    have hb : pack d x = y := back d y
    refine ⟨x,(rows d x ha).mpr ?_,?_,?_⟩
    · rwa [hb]
    · exact congrArg ((submitted p).observe d) hb
    · exact (values d x ha).trans (congrArg ((submitted p).value d) hb)

#print axioms verified
