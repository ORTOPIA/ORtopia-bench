import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

open scoped BigOperators
open WholeReference
namespace Supplemental
noncomputable section
abbrev p : Parameter := ⟨1,2,1⟩
def output (h : List (Past p)) : Hidden p where
  outlier := false
  law := fun _ i => if h.any (fun e=>e.observed.2.isSome) then -1 else if i.isNone then 1 else 0
def d : Input p := ⟨fun _=>1,fun _=>0,0,0,output⟩
theorem ok {h} (hn : h.any (fun e : Past p=>e.observed.2.isSome)=false) : lawOK (output h).law := by
  intro s
  constructor
  · change (∑ j : Option (Item p), (if h.any _ then (-1:ℝ) else if j.isNone then 1 else 0))=1
    rw [Fintype.sum_option];simp [hn]
  · intro i;cases i <;> simp [output,hn,compatible]
theorem horizon (k : Nat) (h) (hn : h.any (fun e : Past p=>e.observed.2.isSome)=false) : validEnvironment d k h 0 := by
  induction k generalizing h with
  | zero => norm_num [validEnvironment,d,p]
  | succ k ih =>
    refine ⟨ok hn,?_⟩
    intro s i hi pos
    cases i with
    | none =>
      apply ih
      apply Bool.eq_false_iff.mpr
      intro hh
      obtain ⟨a,am,is⟩:=List.any_eq_true.mp hh
      rcases List.mem_append.mp am with past | last
      · have contra : (h.any fun e : Past p => e.observed.2.isSome)=true := List.any_eq_true.mpr ⟨a,past,is⟩;simp [hn] at contra
      · simp only [List.mem_singleton] at last;subst a;contradiction
    | some j => simp [choiceProb,d,output,typical] at pos
def s : Offer p := ⟨{⟨0,by decide⟩},by simp [p]⟩
def history : List (Past p) := [⟨output [],s,some ⟨0,by decide⟩⟩]
theorem certificate : (model p).accepts d ∧ compatible s (some ⟨0,by decide⟩) ∧
    history.length<p.horizon ∧ (d.adversary history).law s none < 0 := by
  refine ⟨⟨by decide,by decide,le_rfl,by norm_num [d],le_rfl,fun _=>by norm_num [d],horizon 2 [] rfl⟩,?_,by decide,?_⟩
  · simp [s,compatible]
  · norm_num [d,output,history]
#print axioms certificate
end
end Supplemental
