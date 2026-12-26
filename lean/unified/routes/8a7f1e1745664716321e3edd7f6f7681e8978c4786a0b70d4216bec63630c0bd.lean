import Proof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace R14
open RenewalMaintenance
abbrev p := EmptyRemainder.p
def d : Input p := { EmptyRemainder.d with crew := 0 }
theorem ok : (gold p).accepts d := EmptyRemainder.accept
theorem stop : (gold p).feasible d [] := by
  change execute d (0+1) d.initial [] 
  rw [execute]
  rintro ⟨h, cap, healthy⟩
  let i : C p := ⟨0,by decide⟩
  have t : h = (fun _ => h i) := funext fun j => congrArg h (Subsingleton.elim j i)
  rw [t] at cap healthy
  cases e : h i with
  | none =>
    rw [e] at healthy
    norm_num [p,d,EmptyRemainder.d,EmptyRemainder.p,C,U,Fin.forall_fin_one,RenewalMaintenance.healthy,RenewalMaintenance.cond,avg,Fin.prod_univ_one] at healthy
  | some z =>
    rw [e] at cap
    have hm := cap z
    simp [p,d,EmptyRemainder.d,EmptyRemainder.p,C] at hm
theorem different : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨x,hx,he,_⟩ := ((h p).2 d ok [] []).mp ⟨[],stop,rfl,rfl⟩
  have hn : x.1.length = 1 := hx.1.1
  change x.1 = [] at he
  rw [he] at hn
  contradiction
theorem separation : (gold p).accepts d ∧ (∃ a,(gold p).feasible d a) ∧
    ¬∃ y,(submitted p).feasible d y := by
  refine ⟨ok,⟨[],stop⟩,?_⟩
  rintro ⟨y,hy⟩
  have len : y.1.length = 1 := hy.1.1
  let j : Fin y.1.length := ⟨0,by omega⟩
  let idx : U p := ⟨0,by decide⟩
  have z : y.2.1 0 idx = 0 := hy.1.2.2.2.2 idx
  have h := (hy.2.1 j).1
  clear hy
  have crew := h.2 ⟨0,by decide⟩
  have req := h.1
  clear h
  let i : C p := ⟨0,by decide⟩
  have b : (y.1.get j).high i = none := by
    cases e : (y.1.get j).high i with
    | none => rfl
    | some t =>
      have t0 : t = 0 := Subsingleton.elim _ _
      rw [t0] at e
      norm_num [Fin.sum_univ_one,d,EmptyRemainder.d,p,EmptyRemainder.p] at crew
      simp [i] at e
      norm_num [e,Finset.filter_singleton] at crew
  norm_num [Fin.sum_univ_one,Fin.forall_fin_one,Option.elim,d,EmptyRemainder.d,EmptyRemainder.p,p] at req
  simp [i] at b
  simp [idx] at z
  norm_num [b,z,j,Option.elim] at req
#print axioms R14.separation
#check R14.separation
end R14
end
#print axioms R14.different
#check R14.different

