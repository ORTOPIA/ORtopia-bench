import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace FreightBits
open SelectedFreight Classical
open private SelectedFreight.bit SelectedFreight.cycles SelectedFreight.covers
  SelectedFreight.operatorCargo SelectedFreight.alternative from SelectedModel
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 430000
attribute [local instance] Classical.propDecidable

variable {p : Parameter} (d : Input p) (x : Plan p)

def renameInput : Input p :=
  {d with bigM := fun a h b => d.bigM a h (!b)}
def renamePlan : Plan p :=
  {x with indicator := fun a h b => x.indicator a h (!b)}

theorem input_involution : renameInput (renameInput d) = d := by simp [renameInput]
theorem plan_involution : renamePlan (renamePlan x) = x := by simp [renamePlan]

theorem visited (hd : (model p).accepts d) (s : S p) (n : N p) :
    (∃ l, d.origin (d.leg s l) = n ∨ d.dest (d.leg s l) = n) ↔
    (∃ l, d.origin (d.leg s l) = n) := by
  refine ⟨?_,fun ⟨l,h⟩ => ⟨l,.inl h⟩⟩
  rintro ⟨l,h|h⟩
  · exact ⟨l,h⟩
  · have hs := hd.2.2.2 s
    let j : L p s := ⟨(l.val+1) % p.legs s, Nat.mod_lt _ hs.1⟩
    exact ⟨j,(hs.2.1 l j rfl).symm.trans h⟩

theorem excluded (a b : Bool) :
    SelectedFreight.bit a + SelectedFreight.bit b ≤ 1 ↔ ¬ (a = true ∧ b = true) := by
  cases a <;> cases b <;> norm_num [SelectedFreight.bit]

theorem digits (s : S p) (k : K p) :
    ((x.frequency s k : ℝ) =
        ∑ b : Digit p s k, (2:ℝ)^b.val*SelectedFreight.bit (x.frequencyBit s k b)) ↔
      (∑ b : Digit p s k, if x.frequencyBit s k b = true then (2:Nat)^b.val else 0) =
      x.frequency s k := by
  rw [← Nat.cast_inj (R:=ℝ)]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero,
    SelectedFreight.bit,mul_ite,mul_zero,mul_one]
  exact eq_comm

theorem options {α : Type} (f : Option α → Prop) :
    (∀ h, f h) ↔ f none ∧ ∀ j, f (some j) := by
  exact ⟨fun h => ⟨h none,fun j => h (some j)⟩,
    fun h => fun | none => h.1 | some j => h.2 j⟩

theorem subtract (a : Prop) [Decidable a] :
    (1 : ℝ) - (if a then 1 else 0) = if a then 0 else 1 := by
  split_ifs <;> simp

theorem feasibility (hd : (model p).accepts d) :
    (model p).feasible d (renamePlan x) ↔ (submitted p).feasible (renameInput d) x := by
  simp only [model,submitted,options,SelectedFreight.alternative,SelectedFreight.cycles,SelectedFreight.operatorCargo,SelectedFreight.covers,renameInput,renamePlan,
    Bool.not_false,Bool.not_true,visited d hd,excluded,digits,ge_iff_le,sub_nonneg,
    forall_and]
  simp only [Finset.mul_sum,SelectedFreight.bit,mul_ite,ite_mul,subtract,one_mul,mul_one,zero_mul,mul_zero,
    sub_zero,sub_self]
  simp only [and_assoc]
  constructor
  · rintro ⟨fleet,time,bound,digit,cap,price,dual,comp,qty,oa,ob,oc,od,ha,hb,hc,he,cargo,path,v1,v2,v3⟩
    exact ⟨price,cargo,comp,dual,fleet,time,bound,digit,v1,v2,v3,cap,path,qty,
      oa,oa,ob,ha,ha,hb,oc,od,hc,he⟩
  · rintro ⟨price,cargo,comp,dual,fleet,time,bound,digit,v1,v2,v3,cap,path,qty,
      oa,_,ob,ha,_,hb,oc,od,hc,he⟩
    exact ⟨fleet,time,bound,digit,cap,price,dual,comp,qty,oa,ob,oc,od,ha,hb,hc,he,cargo,path,v1,v2,v3⟩

theorem objective (hd : (model p).accepts d) :
    (model p).value d (renamePlan x) = (submitted p).value (renameInput d) x := by
  simp only [model,submitted,SelectedFreight.operatorCargo,SelectedFreight.covers,renameInput,renamePlan,visited d hd,
    ite_mul,zero_mul,one_mul]
  simp only [Finset.mul_sum]

abbrev refGraph := model
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x => (submitted p).feasible (renameInput d) x
  observe := fun _ x => renamePlan x
  value := fun d x => (submitted p).value (renameInput d) x
  sense := (submitted p).sense

theorem operational (p : Parameter) : PlanGraph.Equivalent (refGraph p) (candGraph p) := by
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d hd a ha
    have e := plan_involution a
    exact ⟨renamePlan a,(feasibility d (renamePlan a) hd).mp (by rwa [e]),e,
      (objective d (renamePlan a) hd).symm.trans (by rw [e])⟩
  · intro d hd a ha
    exact ⟨renamePlan a,(feasibility d a hd).mpr ha,rfl,objective d a hd⟩

/- Archived auto27/P0443 witness for comparison without label conversion. -/
def gold := WholeReference.model
theorem separation : ¬ (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
    intro h
    let p : GParam := ⟨2, 2, 0, 0, 0, fun _ => 0, fun _ _ => 0⟩
    let d : GInput p := ⟨fun i => i, fun i => if i.val = 0 then 1 else 0, fun _ _ => 0, fun _ _ _ => false, 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ => (-1), fun _ _ => 0, 1, 0, fun _ _ _ => 1⟩
    let x : (submitted p).Raw d := ⟨fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ _ _ => 0, fun _ _ => 0, fun _ _ _ => false, fun _ _ _ _ => 0, fun _ => 0, fun _ _ b => b⟩
    refine PlanGraph.candOnly (a := gold p) (b := submitted p) d x
      (by
        dsimp only [gold,WholeReference.model,SelectedFreight.model]
        norm_num [d,p,Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, ExistsUnique, Fin.ext_iff] ) ?_ ?_ (h p)
    · dsimp only [submitted]
      norm_num [d, p, x, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    · rintro ⟨y, hy, hp, hv⟩
      change y = x at hp
      subst y
      dsimp only [gold, WholeReference.model, SelectedFreight.model] at hy
      simp only [SelectedFreight.bit,SelectedFreight.cycles,SelectedFreight.covers,SelectedFreight.operatorCargo,SelectedFreight.alternative,options] at hy
      norm_num [d, p, x, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero] at hy

end
end FreightBits
#print axioms FreightBits.operational
#print axioms FreightBits.separation
