-- counter
-- 基础状态停运的发电机可有非零设定值，若最小出力为正，参考可行但提交不可行。
import Proof
noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
open private WholeReference.cost WholeReference.bit WholeReference.between WholeReference.electrical WholeReference.nodal WholeReference.responseModes from WholeReference
namespace Small
abbrev p : GParam := ⟨1,0,1,1⟩
def tar : Tariff := ⟨(0,0),[]⟩
def d : Input p := ⟨fun _=>0,fun _=>0,fun _=>0,fun _=>false,fun _ _=>false,fun _ _=>false,
  fun _=>0,fun _=>0,fun _=>0,fun _=>0,fun _=>0,fun _=>0,fun _ _=>0,fun _ _ _=>0,fun _ _=>0,
  fun _ _=>1,fun _=>0,fun _=>1,fun _=>0,fun _=>1,fun _=>0,fun _=>1,fun _=>0,fun _=>0,
  fun _=>1,fun _=>1,fun _=>tar,fun _ _ _=>tar,fun _ _=>tar⟩
def x : Plan p := ⟨fun _=>1,fun _=>0,fun _ s=>if s=none then 1 else 0,fun _ _=>0,
  fun _ _=>1,fun _ _=>0,fun _ _ _ _=>0,fun _ _=>0,fun _ _ _ _=>0,fun _ _ _=>false,
  fun _=>0,fun _ _ _=>0,fun _ _=>0,fun _=>0⟩
lemma hd : (model p).accepts d := by norm_num [p,d,model]
end Small
open Small
theorem R14claim : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · exact hd
  · dsimp only [model]
    norm_num [p,d,x,WholeReference.electrical,WholeReference.nodal,WholeReference.responseModes,
      WholeReference.cost,WholeReference.between,tar,E,IsEmpty.forall_iff]
  · rintro ⟨y,h,e,v⟩
    change y = x at e
    subst y
    have k := (((exactGraph d hd x).mp h).2.1 0 (by decide)).1
    norm_num [mask,x] at k
def d₀ : Input p := {d with minP:=fun _=>1}
theorem R14separation : (model p).accepts d₀ ∧
    (∃ a, (model p).feasible d₀ a) ∧ ¬(∃ b, (submitted p).feasible d₀ b) := by
  have g : (model p).accepts d₀ := by norm_num [model,p,d₀,d]
  refine ⟨g,⟨x,?_⟩,?_⟩
  · dsimp only [model]
    norm_num [p,d₀,d,x,WholeReference.electrical,WholeReference.nodal,WholeReference.responseModes,
      WholeReference.cost,WholeReference.between,tar,E,IsEmpty.forall_iff]
  · rintro ⟨y,h⟩
    obtain ⟨a,b⟩ := (exactGraph d₀ g y).mp h
    have z := (b.1 0 (by decide)).1
    have m := ((a.2.2 0).2.2.1).1
    have q := (a.2.2 0).1
    rw [z] at q
    rw [←q] at m
    norm_num [d₀] at m
end
#print axioms R14claim
#check R14claim

#print axioms R14separation
#check R14separation
