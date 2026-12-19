import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

open scoped BigOperators
open WholeReference
namespace Supplemental
noncomputable section
structure Records (p : Parameter) where
  plan : Plan p
  magnitude : Fin p.arcs → ℝ
  signed : Fin p.arcs → ℝ
  delta : Fin p.arcs → ℝ
  absDelta : Fin p.arcs → ℝ
  pressureLaw : Fin p.arcs → ℝ
def lift {p} (d : Input p) (x : Plan p) : Records p :=
  let delta := fun a => x.pressure (d.tail a)-x.pressure (d.head a)
  ⟨x,fun a=>|x.flow a|,fun a=>|x.flow a| *x.flow a,delta,fun a=>|delta a|,fun a=>|delta a| *delta a⟩
def rows {p} (d : Input p) (r : Records p) : Prop :=
  let x := r.plan
  (∀ i, d.pressureLo i ≤ x.pressure i ∧ x.pressure i ≤ d.pressureHi i) ∧
  (∀ i, if d.kind i = .internal then x.nomination i = 0 else
    d.nominationLo i ≤ x.nomination i ∧ x.nomination i ≤ d.nominationHi i) ∧
  (∀ i, (∑ a, if d.tail a = i then x.flow a else 0) -
    (∑ a, if d.head a = i then x.flow a else 0) = x.nomination i) ∧
  (∀ a,d.flowLo a≤x.flow a ∧ x.flow a≤d.flowHi a) ∧
  (∀ a,d.pipe a=true ∨ d.resistor a=true → r.magnitude a=|x.flow a| ∧ r.signed a=r.magnitude a*x.flow a) ∧
  (∀ a,d.resistor a=true → r.delta a=x.pressure (d.tail a)-x.pressure (d.head a) ∧ r.absDelta a=|r.delta a| ∧ r.pressureLaw a=r.absDelta a*r.delta a) ∧
  (∀ a,d.pipe a=true → x.pressure (d.head a)^2=d.pipePressureCoef a*x.pressure (d.tail a)^2-d.pipeFlowCoef a*r.signed a) ∧
  ∀ a,d.resistor a=true → x.pressure (d.tail a)^2-x.pressure (d.head a)^2+r.pressureLaw a=2*d.resistorCoef a*r.signed a
def submitted (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Records p
  accepts := fun _ => True
  feasible := rows
  observe := fun _ x=>x.plan
  value := fun d x=>∑ i,d.component i x.plan
  sense := .min
theorem certificate (p : Parameter) : ModelJudge.Equivalent (model p) (submitted p) := by
  apply ModelJudge.equivalentOfTransfers (a:=model p) (b:=submitted p) rfl (fun _=>Iff.rfl)
  · intro d _ x hx
    obtain ⟨a,b,c,e,f,g⟩:=hx
    exact ⟨lift d x,⟨a,b,c,e,fun _ _=>⟨rfl,rfl⟩,fun _ _=>⟨rfl,rfl,rfl⟩,f,g⟩,rfl,rfl⟩
  · intro d _ x hx
    obtain ⟨a,b,c,e,f,g,pipe,res⟩:=hx
    refine ⟨x.plan,⟨a,b,c,e,?_,?_⟩,rfl,rfl⟩
    · intro j hj
      obtain ⟨m,s⟩:=f j (Or.inl hj)
      simpa [s,m,signedSquare] using pipe j hj
    · intro j hj
      obtain ⟨m,s⟩:=f j (Or.inr hj)
      obtain ⟨dd,ad,pr⟩:=g j hj
      simpa [s,m,pr,ad,dd,signedSquare] using res j hj
#print axioms certificate
end
end Supplemental
