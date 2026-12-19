import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
open WholeReference
namespace Supplemental
noncomputable section
open private WholeReference.column WholeReference.current WholeReference.revenue WholeReference.carry WholeReference.primalFeasible WholeReference.dualFeasible from WholeReference
local notation "col" => WholeReference.column
abbrev Sparse {p} (d : Input p) := (t : T p) → {sa : State p × Action p // col d t sa.1 sa.2} → ℝ
def expand {p} {d : Input p} (a : Sparse d) : Allocation p := by
  classical exact ⟨fun t s u => if h:col d t s u then a t ⟨(s,u),h⟩ else 0⟩
def restrict {p} (d : Input p) (x : Allocation p) : Sparse d := fun t sa=>x.mass t sa.val.1 sa.val.2
theorem supported {p} {d : Input p} (x : Allocation p) (h : WholeReference.primalFeasible d x) :
    expand (restrict d x)=x := by
  classical
  cases x with
  | mk f =>
    apply congrArg Allocation.mk;funext t s u
    by_cases hc:col d t s u
    · simp [expand,restrict,hc]
    · simpa [expand,hc] using ((h.1 t s u).2 hc).symm
def sparseRows {p} {d : Input p} (a : Sparse d) :=
  let x:=expand a
  (∀ t sa,0≤a t sa) ∧ (∀ t,(∑ s,∑ u,x.mass t s u)=1) ∧
  (∀ i,WholeReference.current x 0 i=p.capacity i) ∧ ∀ t u : T p,t.val+1=u.val → ∀ i,WholeReference.current x u i=
    ∑ s,∑ act,WholeReference.carry d t s act i*x.mass t s act
theorem sparseIff {p} {d : Input p} (a : Sparse d) : sparseRows a ↔ WholeReference.primalFeasible d (expand a) := by
  classical
  constructor
  · rintro ⟨nonneg,rest⟩
    refine ⟨fun t s u=>?_,rest⟩
    by_cases h:col d t s u
    · simp [expand,h,nonneg]
    · simp [expand,h]
  · rintro ⟨bounds,rest⟩
    refine ⟨?_,rest⟩
    intro t sa
    simpa [expand,sa.property] using (bounds t sa.val.1 sa.val.2).1
def project {p} {d : Input p} : Sum (Sparse d) (Valuation p) → Plan p
  | Sum.inl a => .inl (expand a)
  | Sum.inr v => .inr v
def submitted (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun d=>Sum (Sparse d) (Valuation p)
  accepts := fun d=>0<p.resources ∧ 0<p.classes ∧ (∀ i,0<p.capacity i) ∧
    (∀ j,0<d.fare j) ∧ ∀ t,(∀ j,0≤d.chance t j ∧ d.chance t j≤1) ∧ (∑ j,d.chance t j)≤1
  feasible := fun d a=>match a with
    | Sum.inl x=>p.primal=true ∧ sparseRows x
    | Sum.inr v=>p.primal=false ∧ ∀ t s u,col d t s u →
       WholeReference.revenue d t u ≤ v.offset t+(∑ i,v.bid t i*(s i).val)-
        (∑ n:T p,if t.val+1=n.val then v.offset n+(∑ i,v.bid n i*WholeReference.carry d t s u i) else 0)
  observe := fun _=>project
  value := fun d a=>match a with
    | Sum.inl x=>∑ t,∑ s,∑ u,WholeReference.revenue d t u*(expand x).mass t s u
    | Sum.inr v=>v.offset 0+∑ i,v.bid 0 i*p.capacity i
  sense := if p.primal then .max else .min
theorem certificate (p : Parameter) : ModelJudge.Equivalent (model p) (submitted p) := by
  apply ModelJudge.equivalentOfTransfers (a:=model p) (b:=submitted p) rfl
  · intro d;constructor
    · rintro ⟨a,b,c,f,g⟩
      exact ⟨a,b,c,f,fun t=>⟨fun j=>⟨(g t).1 j,(Finset.single_le_sum (fun i _=>(g t).1 i) (Finset.mem_univ j)).trans (g t).2⟩,(g t).2⟩⟩
    · rintro ⟨a,b,c,f,g⟩;exact ⟨a,b,c,f,fun t=>⟨fun j=>((g t).1 j).1,(g t).2⟩⟩
  · intro d _ x hx
    cases x with
    | inl a =>
      have h:=supported a hx.2
      refine ⟨Sum.inl (restrict d a),⟨hx.1,(sparseIff _).mpr (h.symm ▸ hx.2)⟩,congrArg Sum.inl h,?_⟩
      change (∑ t,∑ s,∑ u,WholeReference.revenue d t u*(expand (restrict d a)).mass t s u)=_
      rw [h];rfl
    | inr v => exact ⟨Sum.inr v,hx,rfl,rfl⟩
  · intro d _ x hx
    cases x with
    | inl a=>exact ⟨Sum.inl (expand a),⟨hx.1,(sparseIff _).mp hx.2⟩,rfl,rfl⟩
    | inr v=>exact ⟨Sum.inr v,hx,rfl,rfl⟩
#print axioms certificate
end
end Supplemental
