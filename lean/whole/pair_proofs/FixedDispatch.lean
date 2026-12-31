import Submission
import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace FixedDispatch
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

-- Exactly the coefficients in the statement delivered to Qwen, lines 3–9.
-- G = {1,2,3}; only generator 1 fails; only generator 3 responds.
abbrev size : Parameter := ⟨3,1⟩
def data : Input size :=
  { demand := 1
    upper := fun i => if i.val = 2 then 1 / 4 else 1
    quadratic := fun _ => 1
    linear := fun i => if i.val = 2 then 2 else 0
    responder := 2
    failed := fun _ => 0
    shortageQuadratic := 10
    shortageLinear := 3 }

theorem admitted : (model size).accepts data := by
  norm_num [model,accepts,data,size,G,K,Fin.forall_fin_succ]
  all_goals decide

-- Eight raw continuous coordinates in the original c1–c10 and obj.
abbrev Raw := (submitted size).Raw data
def manuscript (x : Raw) : Prop :=
  let a := x.1.base 0
  let b := x.1.base 1
  let c := x.1.base 2
  let u := x.2.1
  let v := x.2.2.1
  let w := x.2.2.2
  let s := x.1.shortage 0
  let r := x.1.adjustment 0
  (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ b ∧ b ≤ 1) ∧ (0 ≤ c ∧ c ≤ 1/4) ∧
  a+b+c = 1 ∧ u = 0 ∧ v = b ∧ w = c+r ∧ (0 ≤ w ∧ w ≤ 1/4) ∧ u+v+w+s = 1 ∧ 0 ≤ s

def expense (x : Raw) : ℝ :=
  x.1.base 0 ^ 2 + x.1.base 1 ^ 2 + x.1.base 2 ^ 2 + 2*x.1.base 2 +
    10*x.1.shortage 0 ^ 2 + 3*x.1.shortage 0

theorem transcribed (x : Raw) : (submitted size).feasible data x ↔ manuscript x := by
  dsimp only [submitted,manuscript,size]
  norm_num [Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,← add_assoc]

def expand (x : Plan size) : Raw :=
  (x,0,x.base 1,x.base 2+x.adjustment 0)

theorem decode (x : Raw) (h : manuscript x) : expand x.1 = x := by
  obtain ⟨_,_,_,_,e,f,g,_⟩ := h
  exact Prod.ext rfl (Prod.ext e.symm (Prod.ext f.symm g.symm))

theorem normal (x : Plan size) : (model size).feasible data x ↔ manuscript (expand x) := by
  dsimp only [model,feasible,size,data,expand,manuscript]
  norm_num [Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,G,K,← add_assoc]
  constructor
  · rintro ⟨⟨ha,hb,hc⟩,total,lo,hi,nn,eq⟩
    refine ⟨ha,hb,hc,total,⟨lo,hi⟩,?_,nn⟩
    linarith
  · rintro ⟨ha,hb,hc,total,⟨lo,hi⟩,eq,nn⟩
    exact ⟨⟨ha,hb,hc⟩,total,lo,hi,nn,by linarith⟩

theorem cost (x : Raw) :
    (submitted size).value data x = expense x ∧ (model size).value data x.1 = expense x := by
  constructor
  · dsimp only [submitted,size,expense]
    norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero]
    ring
  · dsimp only [model,WholeReference.cost,size,data,expense]
    norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero,G,K]
    ring

theorem pointwise (plan : Plan size) (value : Value size) :
    Reachable (model size) data plan value ↔ Reachable (submitted size) data plan value := by
  constructor
  · rintro ⟨x,hx,hp,hv⟩
    exact ⟨expand x,(transcribed _).mpr ((normal x).mp hx),hp,
      (cost (expand x)).1.trans ((cost (expand x)).2.symm.trans hv)⟩
  · rintro ⟨x,hx,hp,hv⟩
    have h := (transcribed x).mp hx
    exact ⟨x.1,(normal _).mpr (by rw [decode x h];exact h),hp,
      (cost x).2.trans ((cost x).1.symm.trans hv)⟩

def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with accepts := fun d => (model p).accepts d ∧
    ∃ e : p = size, (e ▸ d : Input size) = data}
abbrev candGraph (p : Parameter) := submitted p

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine ⟨rfl,?_⟩
  rintro d ⟨_,e,h⟩
  subst p
  change d = data at h
  subst d
  exact pointwise

-- Preserve the old strict verdict outside the delivered task, e.g. demand 0.
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  let d := {data with demand := 0}
  let x : Plan size := ⟨fun _ => 0,fun _ => 0,fun _ => 0⟩
  refine refOnly (a := model size) (b := submitted size) d x ?_ ?_ ?_ (h size)
  · exact ⟨admitted.1,le_refl _,admitted.2.2⟩
  · dsimp only [model,feasible,d,x,data,size]
    norm_num [G,K,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · rintro ⟨y,hy,hp,_⟩
    change y.1 = x at hp
    have bad := hy.2.2.2.1
    norm_num [hp,x] at bad
end
end FixedDispatch
#print axioms FixedDispatch.admitted
#print axioms FixedDispatch.transcribed
#print axioms FixedDispatch.decode
#print axioms FixedDispatch.normal
#print axioms FixedDispatch.cost
#print axioms FixedDispatch.pointwise
#print axioms FixedDispatch.operational
#print axioms FixedDispatch.separation
