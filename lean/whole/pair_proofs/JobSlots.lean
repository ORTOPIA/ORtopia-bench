import Submission
import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace JobSlots
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
variable {p : Parameter}

-- A start is an observable decision exactly at one of the supplied times.
def decode (d : Input p) (x : Plan p) : Plan p :=
  ⟨x.assigned,fun i j t w => decide (t ∈ d.times) && x.starts i j t w⟩

theorem retain (d : Input p) (x : Plan p) :
    (decode d x).assigned = x.assigned ∧
    (∀ i j t w, t ∈ d.times → (decode d x).starts i j t w = x.starts i j t w) ∧
    (∀ i j t w, t ∉ d.times → (decode d x).starts i j t w = false) := by
  exact ⟨rfl,fun i j t w h => by simp [decode,h],fun i j t w h => by simp [decode,h]⟩

theorem flag (c : ℝ) (b : Bool) :
    c * (↑(if b = true then 1 else 0 : Nat) : ℝ) = if b then c else 0 := by
  cases b <;> simp

theorem active (c : ℝ) (b : Bool) (a : Prop) [Decidable a] :
    c * (if a then (↑(if b = true then 1 else 0 : Nat) : ℝ) else 0) =
    if b = true ∧ a then c else 0 := by
  by_cases h : a <;> cases b <;> simp [h]

def pack (d : Input p) (x : Decision p) : (submitted p).Raw d :=
  (x.plan,x.finish,x.machineFinish)

theorem constraints (d : Input p) (x : Decision p) :
    (submitted p).feasible d (pack d x) ↔ feasible d x := by
  simp only [pack,submitted,feasible,Finset.mul_sum,active,flag,gt_iff_lt,ge_iff_le]
  constructor
  · rintro ⟨assign,once,link,release,cap,finish,machine,nonneg⟩
    exact ⟨assign,fun i w => (machine i w).2,finish,
      fun i j t ht w => link i j w t ht,once,fun i t ht w => cap i w t ht,
      fun i j t ht hr w => release i j w t ⟨ht,hr⟩,nonneg,fun i w => (machine i w).1⟩
  · rintro ⟨assign,bound,finish,link,once,cap,release,nonneg,machine⟩
    exact ⟨assign,once,fun i j w t ht => link i j t ht w,
      fun i j w t h => release i j t h.1 h.2 w,fun i w t ht => cap i t ht w,finish,
      fun i w => ⟨machine i w,bound i w⟩,nonneg⟩

theorem cost (d : Input p) (x : Decision p) :
    (submitted p).value d (pack d x) = (model p).value d x := rfl
abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {submitted p with observe := fun d x => decode d x.1}
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨pack d x,(constraints d x).mpr hx,rfl,cost d x⟩
  · intro d ok x hx
    let y : Decision p := ⟨x.1,x.2.1,x.2.2⟩
    exact ⟨y,(constraints d y).mp hx,rfl,(cost d y).symm⟩

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  let p : Parameter := ⟨1,1,1⟩
  let d : Input p := ⟨{0},fun _ _ _ => 1,fun _ => 0,fun _ _ => 1,fun _ => 1,fun _ => 1⟩
  let x : Decision p := ⟨⟨fun _ _ => true,fun _ _ _ _ => true⟩,fun _ => 1,fun _ _ => 1⟩
  refine candOnly (a := model p) (b := submitted p) d (pack d x) ?_ ?_ ?_ (h p)
  · norm_num [model,d,p]
  · apply (constraints d x).mpr
    norm_num [feasible,d,p,x,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  · rintro ⟨y,hy,hp,_⟩
    have e := congrArg (fun z : Plan p => z.starts 0 0 1 0) hp
    simp [model,submitted,pack,d,x] at e
end
end JobSlots
#print axioms JobSlots.retain
#print axioms JobSlots.flag
#print axioms JobSlots.active
#print axioms JobSlots.constraints
#print axioms JobSlots.cost
#print axioms JobSlots.operational
#print axioms JobSlots.separation
